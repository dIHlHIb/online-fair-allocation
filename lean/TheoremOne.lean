import AnyRule

namespace Exact
open Scalar List
variable {F : Type} [Scalar F] {n m : Nat} {S : Type}

theorem recordValid (A : Rule F n S) (s : S) (l : List (Item F)) (i : Fin n) :
    Valid ((record A s l).val i) := by
  suffices h : ∀ z : History F n S, Valid (z.val i) → Valid (((l.foldl (feed A) z).val i)) from
    h _ ⟨self _,self _,self _,fun _ => rfl,eqLe (add0 _).symm⟩
  induction l with
  | nil => exact fun _ a => a
  | cons v l ih =>
    intro z a
    exact ih _ (validNext a (v i.val).property ((A z.memory v).1 = i))

theorem upper (A : Rule F n S) (s : S) (hn : 2 ≤ n)
    (hm : 4 ≤ m) (h : Converse.N n ≤ m) :
    ∃ l : List (Item F), l.length = m ∧ ∃ i : Fin n,
      let b := (record A s l).val i
      sm m.log2 (b.B+b.U) < sm (5*m.log2.log2) b.V := by
  obtain ⟨q,hq,a,e⟩ := lastBlock n m h
  obtain ⟨l,len,i,bad⟩ := failure A s hn hq a
  refine ⟨l,len,i,?_⟩
  let b := (record A s l).val i
  have v := recordValid A s l i
  have nn : 0 ≤ b.B+b.U := plusNN v.1 v.2.1
  have pos : 1 ≤ m.log2.log2 := by
    have le := (logScale n m hm).1
    have := logMono (by decide : 0 < 2^1) le
    rwa [Nat.log2_two_pow] at this
  have mul := smLt (show 0 < 5*m.log2.log2 by omega) bad
  rw [← smTimes] at mul
  exact lelt (smMono nn (upperScale (by omega) a e)) mul

variable [Arch F]

/-- The lower bound is achieved by one state machine, independently
of the stopping time and without restricting the possible memory
or advance knowledge of other machines in the converse. -/
noncomputable def algorithm (n : Nat) (hn : 2 ≤ n) : Rule F n (State F) :=
  fun z v => (⟨(play n hn z v).1,by
    let a := input n (Online.digit n hn (z.s+1)) z v
    exact a.inside hn (sorted n a.x).1⟩,(play n hn z v).2)

theorem synchronize (hn : 2 ≤ n) (stream : List (Item F)) :
    let z := run n hn stream
    let h := record (algorithm n hn) (start n) stream
    h.memory = z ∧ ∀ i, h.val i = z.a i.val := by
  rw [← reverse_reverse stream]
  generalize stream.reverse = ys
  induction ys with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons v ys ih =>
    let z := run n hn ys.reverse
    let h := record (algorithm (F:=F) n hn) (start n) ys.reverse
    rw [reverse_cons]
    have e1 : run n hn (ys.reverse++[v]) = (play n hn z v).2 := by simp [z,run]
    have e2 : record (algorithm n hn) (start n) (ys.reverse++[v]) = feed (algorithm n hn) h v := by
      simp [h,record]
    dsimp only
    rw [e1,e2]
    have mem : h.memory = z := ih.1
    constructor
    · simp only [feed,mem,algorithm]
    intro i
    have val : h.val i = z.a i.val := ih.2 i
    simp only [feed,mem,val,algorithm,Fin.ext_iff]
    change _ = next (z.a i.val) (v i.val).val (i.val = (play n hn z v).1)
    simp only [next,eq_comm (a:=(play n hn z v).1)]

theorem lower (hn : 2 ≤ n) (hm : 4 ≤ m) (l : List (Item F)) (len : l.length = m)
    (i : Fin n) :
    let b := (record (algorithm n hn) (start n) l).val i
    sm m.log2.log2 b.V ≤ sm (rateConstant n*m.log2) (b.B+b.U) := by
  subst m
  dsimp only
  rw [(synchronize hn l).2 i]
  obtain ⟨first,g⟩ := guarantee hn l (by omega)
  have u := (runOK hn l).1.good i.val
  have h := smLe l.length.log2.log2 (g i.val i.isLt)
  rw [← smTimes] at h
  exact chain h (smMono (plusNN u.1 u.2.1) (denominator hn hm first))

/-- Theorem 1 in finite binary-logarithm form. Each prefix guarantee
gives a lower bound n loglog / (rateConstant n log) on the factor.
For every other rule (including a copy of this one) some stream gives
an upper bound 5 n loglog / log. Both logs are rounded down. -/
theorem theorem1 (hn : 2 ≤ n) (hm : 4 ≤ m) (h : Converse.N n ≤ m) :
    (∀ l : List (Item F), l.length = m → ∀ i : Fin n,
      let b := (record (algorithm n hn) (start n) l).val i
      sm m.log2.log2 b.V ≤ sm (rateConstant n*m.log2) (b.B+b.U)) ∧
    (∀ (A : Rule F n S) (s : S), ∃ l : List (Item F), l.length = m ∧ ∃ i : Fin n,
      let b := (record A s l).val i
      sm m.log2 (b.B+b.U) < sm (5*m.log2.log2) b.V) :=
  ⟨lower hn hm,fun A s => upper A s hn hm h⟩

def testItem : Item Int := fun i =>
  if i = 0 then ⟨3,by decide⟩ else ⟨5,by decide⟩

theorem examplePrefix :
    let z := run 2 (by decide) [testItem]
    z.d = 3 ∧ (z.a 0).V = 3 ∧ (z.a 1).V = 5 ∧
    ∀ i, i < 2 → (z.a i).V ≤ (786433 : Int)*((z.a i).B+(z.a i).U) := by
  let z := run 2 (by decide) [testItem]
  obtain ⟨first,g⟩ := guarantee (n:=2) (by decide) [testItem] (by decide)
  have e : z.d = 3 := Nat.le_antisymm (first.2 3 Schedule.exampleStart.1.1) first.1.1
  refine ⟨e,rfl,rfl,?_⟩
  intro i hi
  have b : (z.a i).V ≤ sm ((2+1)*Schedule.radius 2 z.d + 1) ((z.a i).B+(z.a i).U) := g i hi
  rw [e,Schedule.exampleStart.2,integerSm] at b
  exact b

/-- The interval of lengths for the joint theorem is nonempty. -/
theorem exampleLength : 2 ≤ 2 ∧ 4 ≤ 27 ∧ Converse.N 2 ≤ 27 := by decide

#print axioms upper
#print axioms synchronize
#print axioms lower
#print axioms theorem1
#print axioms examplePrefix
#print axioms exampleLength
end Exact
