import Algorithm

namespace Online
open Budget List Families

theorem runOK {n : Nat} (hn : 2 ≤ n) (stream : List Item) :
    OK n (run n hn stream) ∧ (run n hn stream).s = stream.length := by
  rw [← List.reverse_reverse stream]
  generalize stream.reverse = ys
  induction ys with
  | nil => exact ⟨initOK hn,rfl⟩
  | cons v ys ih =>
    rw [List.reverse_cons]
    let xs := ys.reverse
    have eq : run n hn (xs++[v]) = (play n hn (run n hn xs) v).2 := by
      simp [run]
    rw [eq]
    exact ⟨(moveOK hn ih.1 v (least hn _)).2, by
      change (run n hn xs).s+1 = _
      simp [xs,ih.2]⟩

theorem validWinner {n : Nat} (hn : 2 ≤ n) (stream : List Item) (v : Item) :
    (play n hn (run n hn stream) v).1 < n :=
  (moveOK hn (runOK hn stream).1 v (least hn _)).1

theorem singleton {n : Nat} {z : State} (ok : OK n z) (i : Nat) (hi : i < n) :
    score (R n z.d) z.D (z.a i) ≤ z.D*R n z.d*n := by
  have sub : [i] <+ range n := by simpa using hi
  have e := nonpositive ok.pos ok.base ok.room length_range ok.safe sub
  simpa [mass,tax,scores] using e

/-- The paper's finite PROP1 guarantee on any nonempty prefix,
including schedule changes. V, B and U share the positive divisor q. -/
theorem guarantee {n : Nat} (hn : 2 ≤ n) (stream : List Item) (hs : 1 ≤ stream.length) :
    let z := run n hn stream
    Schedule.First n stream.length z.d ∧
    ∀ i, i < n → 0 < (z.a i).q ∧
      (z.a i).V ≤ ((n+1)*Schedule.radius n z.d + 1)*((z.a i).B+(z.a i).U) := by
  obtain ⟨ok,len⟩ := runOK hn stream
  constructor
  · rcases ok.first with e|e
    · omega
    · rw [← len]; exact e.2
  intro i hi
  have h := mem_range.mpr hi
  refine ⟨(ok.good i h).1,?_⟩
  rw [← radiusEq]
  exact result ok.pos (ok.divides i h) (ok.good i h) (singleton ok i hi)

/-- A single bound for both the initial d and the later schedule. -/
def K (n : Nat) := Schedule.radius n 3 + 2^(3*n+1)*(n+1)*2*(3*n+1)

theorem finiteRate {n : Nat} (hn : 2 ≤ n) (stream : List Item) (hs : 1 ≤ stream.length)
    (i : Nat) (hi : i < n) :
    let a := Schedule.need n stream.length
    let b := (run n hn stream).a i
    a.log2*b.V ≤ ((n+1)*K n+1)*a*(b.B+b.U) := by
  let a := Schedule.need n stream.length
  let z := run n hn stream
  let b := z.a i
  obtain ⟨first,g⟩ := guarantee hn stream hs
  have ha : a.log2 ≤ a := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.log2_self_le (show a ≠ 0 by unfold a Schedule.need;omega))
  have le : Schedule.radius n z.d * a.log2 ≤ K n * a := by
    unfold K
    rw [Nat.add_mul]
    by_cases h : 3 < z.d
    · exact Nat.le_trans (Schedule.rate n _ _ hn h first) (Nat.le_add_left _ _)
    · have e : z.d = 3 := Nat.le_antisymm (Nat.le_of_not_gt h) first.1.1
      rw [e];exact Nat.le_trans (Nat.mul_le_mul_left _ ha) (Nat.le_add_right _ _)
  apply Nat.le_trans (Nat.mul_le_mul_left a.log2 (g i hi).2)
  rw [← Nat.mul_assoc a.log2]
  apply Nat.mul_le_mul_right
  rw [Nat.mul_comm a.log2, Nat.succ_mul ((n+1)*_), Nat.succ_mul ((n+1)*K n), Nat.mul_assoc (n+1),Nat.mul_assoc (n+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ le) ha

/-- A two-agent example with distinct denominators and positive values. -/
def sample : Item := fun i => if i = 0 then ⟨3,7,by decide⟩ else ⟨1,2,by decide⟩

theorem exampleStream :
    let z := run 2 (by decide) [sample]
    z.d = 3 ∧ (z.a 0).V = 3 ∧ (z.a 0).q = 7 ∧
    ∀ i, i < 2 → (z.a i).V ≤ 786433*((z.a i).B+(z.a i).U) := by
  let z := run 2 (by decide) [sample]
  obtain ⟨f,g⟩ := guarantee (n:=2) (by decide) [sample] (by decide)
  have e : z.d = 3 := Nat.le_antisymm (f.2 3 Schedule.exampleStart.1.1) f.1.1
  refine ⟨e,rfl,rfl,?_⟩
  intro i hi
  have h : (z.a i).V ≤ ((2+1)*Schedule.radius 2 z.d + 1)*((z.a i).B+(z.a i).U) :=
    (g i hi).2
  rw [e,Schedule.exampleStart.2] at h
  exact h

#print axioms validWinner
#print axioms guarantee
#print axioms finiteRate
#print axioms exampleStream
end Online
