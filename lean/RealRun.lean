import RealPlay

namespace Exact
open Scalar List Budget
variable {F : Type} [Scalar F] {n d : Nat}

structure OK (n : Nat) (z : State F) : Prop where
  room : Online.reserve n z.d ≤ z.C
  base : 3 ≤ z.d
  first : z.s = 0 ∧ z.d = 3 ∨ 1 ≤ z.s ∧ Schedule.First n z.s z.d
  good : ∀ i, Valid (z.a i)
  nn : ∀ i, 0 ≤ z.x i
  actual : ∀ i ∈ range n, den (z.a i).H*z.x i = z.D*raw (R n z.d) (z.a i)
  safe : Safe n z.d z.D z.C z.s z.x

theorem initOK (hn : 2 ≤ n) : OK n (start n : State F) := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,.inl ⟨rfl,rfl⟩,?_,fun _ => self _,?_,initial hn⟩
  · intro _
    change Valid (⟨0,0,0,0⟩ : Totals F)
    exact ⟨self _,self _,self _,fun _ => rfl,eqLe (add0 _).symm⟩
  · intro i _
    change den (0 : F) * 0 = 1 * diff 0 (sm (R n 3 + 1) 0)
    rw [mulZero,smZero,dZero (self _),mulZero]

variable [Arch F] {z : State F}
theorem moveOK (hn : 2 ≤ n) (h : OK n z) (v : Item F)
    (fs : Schedule.First n (z.s+1) d) :
    (move n d z v).1 < n ∧ OK n (move n d z v).2 := by
  let a := input n d z v
  let nextRow := fun i => next (z.a i) (v i).val (i = a.winner)
  let y := fun i => unitAt n z v i * raw (R n d) (nextRow i)
  have de : z.d ≤ d := by
    rcases h.first with e|e
    · rw [e.2];exact fs.1.1
    · exact Schedule.monotone _ _ _ _ _ e.1 (by omega) e.2 fs
  have inc : R n z.d ≤ R n d := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ de))
  have eq (i) (hi : i ∈ range n) (t : F) :
      divisor z v i * (unitAt n z v i * t) = factor n z v * z.D * t := by
    rw [← times,common n z v hi]
  have smaller (i) (hi : i ∈ range n) : a.x i ≤ factor n z v * z.x i :=
    preScore (v:=(v i).val) (h.good i) z.pos (factorPos n z v) inc
      (h.actual i hi) (eq i hi _) (h.nn i) (a.scores i)
  have beforeStep : Safe n d a.D a.C z.s a.x :=
    Exact.change h.safe z.pos h.base h.room (factorPos n z v) de a.scores smaller
  have py (i) : 0 ≤ y i := mulNonneg (weak (unitPos n z v i)) (diffNN _ _)
  have scores (i) := scoreStep (R n d) (z.a i) (v i).property (i = a.winner) (unitPos n z v i)
  have ord := sorted n a.x
  have per : a.l.Perm (range n) := ord.1
  have valid : a.winner < n := a.inside hn per
  have hc : Online.reserve n d ≤ a.C := Nat.le_add_left _ _
  have safe : Safe n d a.D a.C (z.s+1) y :=
    advance a hn fs hc per (ord.2.imp (fun h => h.1)) beforeStep py
      (fun i => (scores i).1) (fun _ hi => bidBound n z v (per.subset hi))
      ((scores a.winner).2 rfl)
  refine ⟨valid,hc,fs.1.1,.inr ⟨Nat.succ_pos _,fs⟩,?_,py,?_,safe⟩
  · intro i; exact validNext (h.good i) (v i).property (i = a.winner)
  · intro i hi; exact eq i hi (raw (R n d) (nextRow i))

theorem runOK (hn : 2 ≤ n) (stream : List (Item F)) :
    OK n (run n hn stream) ∧ (run n hn stream).s = stream.length := by
  rw [← reverse_reverse stream]
  generalize stream.reverse = ys
  induction ys with
  | nil => exact ⟨initOK hn,rfl⟩
  | cons v ys ih =>
    rw [reverse_cons]
    have eq : run n hn (ys.reverse++[v]) = (play n hn (run n hn ys.reverse) v).2 := by
      simp [run]
    rw [eq]
    exact ⟨(moveOK hn ih.1 v (Online.least hn _)).2, by
      change (run n hn ys.reverse).s+1 = _
      simp [ih.2]⟩

theorem validWinner (hn : 2 ≤ n) (stream : List (Item F)) (v : Item F) :
    (play n hn (run n hn stream) v).1 < n :=
  (moveOK hn (runOK hn stream).1 v (Online.least hn _)).1

/-- The algorithm's guarantee at every positive length. F can be any
Archimedean linearly ordered commutative ring, in particular the reals.
V, B, U are totals in the original units of the valuations. -/
theorem guarantee (hn : 2 ≤ n) (stream : List (Item F)) (hs : 1 ≤ stream.length) :
    let z := run n hn stream
    Schedule.First n stream.length z.d ∧
    ∀ i, i < n →
      (z.a i).V ≤ sm ((n+1)*Schedule.radius n z.d + 1) ((z.a i).B+(z.a i).U) := by
  obtain ⟨ok,len⟩ := runOK hn stream
  constructor
  · rcases ok.first with e|e
    · omega
    · rw [← len]; exact e.2
  intro i hi
  rw [← Online.radiusEq]
  exact finalBound n _ (ok.good i) (run n hn stream).pos (ok.actual i (mem_range.mpr hi))
    (scoreBound (run n hn stream).pos ok.base ok.room ok.nn ok.safe hi)

#print axioms runOK
#print axioms validWinner
#print axioms guarantee
end Exact
