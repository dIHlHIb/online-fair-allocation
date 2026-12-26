import RealRule

namespace Exact
open Scalar List Budget
variable {F : Type} [Scalar F] {n d s C : Nat} {D : F} {x y : Nat → F}

/-- The finite rational invariant, tested in every sufficiently
accurate projection of this state. -/
def Safe (n d : Nat) (D : F) (C s : Nat) (x : Nat → F) :=
  E (fun f => Online.Safe n d (f D) C s (fun i => f (x i)) (range n))

theorem initial (hn : 2 ≤ n) :
    Safe n 3 (1 : F) (Online.reserve n 3) 0 (fun _ => 0) := by
  apply ((eZero (F:=F)).both (ePos pos1)).imp
  intro f h
  have b := Online.changeUnit (n:=n) (d:=3) (C:=Online.reserve n 3)
    (y:=fun _ => f 0) Nat.zero_lt_one (by decide) (Nat.le_refl _)
    length_range (Online.initial _ hn) 0 h.2 (Nat.le_refl _) (Nat.le_refl _)
    (by intros;rw [h.1];exact Nat.zero_le _)
  simpa only [Nat.mul_one,Nat.add_zero] using b

theorem change {k : F} {e : Nat} (h : Safe n d D C s x)
    (p : 0 < D) (hd : 3 ≤ d) (hc : Online.reserve n d ≤ C) (pk : 0 < k) (de : d ≤ e)
    (py : ∀ i, 0 ≤ y i) (smaller : ∀ i ∈ range n, y i ≤ k*x i) :
    Safe n e (k*D) (C+Online.reserve n e) s y := by
  unfold Safe at h
  have le := throughout (range n) (R:=fun i f => f (y i) ≤ f (k*x i))
    (fun i hi => eLe (py _) (smaller i hi))
  apply ((h.expand pk).both ((ePos (positive pk p)).both le)).imp
  intro f u
  have g := Online.changeUnit (y:=fun i => f (y i)) u.2.1 hd hc length_range u.1
    (Online.reserve n e) Nat.zero_lt_one de (Nat.le_add_left _ _)
    (by intro i hi;rw [Nat.one_mul];exact u.2.2 i hi)
  simpa only [Nat.one_mul] using g

theorem eOrder {l : List Nat} (px : ∀ i, 0 ≤ x i)
    (ord : l.Pairwise (fun i j => x j ≤ x i)) :
    E (fun f => l.Pairwise (fun i j => f (x j) ≤ f (x i))) := by
  induction l with
  | nil => exact fixed (by simp)
  | cons i l ih =>
    obtain ⟨a,b⟩ := pairwise_cons.mp ord
    have u := throughout l (R:=fun j f => f (x j) ≤ f (x i)) (fun j hj => eLe (px j) (a j hj))
    exact (u.both (ih b)).imp (fun _ e => pairwise_cons.mpr e)

variable [Arch F]

theorem Input.inside (v : Input F) (hn : 2 ≤ v.n) (per : v.l.Perm (range v.n)) :
    v.winner < v.n := by
  obtain ⟨f,h⟩ := v.eWin.use
  have le : v.index < v.n := by rw [← h];exact Ledger.valid _ hn
  have lt : v.index < v.l.length := by rw [per.length_eq,length_range];exact le
  unfold Input.winner
  simp only [getElem?_eq_getElem lt,Option.getD_some]
  exact mem_range.mp (per.subset (getElem_mem _))

theorem advance (v : Input F) (hn : 2 ≤ v.n)
    (fs : Schedule.First v.n (s+1) v.d) (hc : Online.reserve v.n v.d ≤ v.C)
    (per : v.l.Perm (range v.n)) (ord : v.l.Pairwise (fun i j => v.x j ≤ v.x i))
    (h : Safe v.n v.d v.D v.C s v.x)
    (py : ∀ i, 0 ≤ y i) (step : ∀ i, y i ≤ v.x i + v.t i) (bt : ∀ i ∈ v.l, v.t i ≤ v.D)
    (won : y v.winner ≤ diff (v.x v.winner) (sm (R v.n v.d) (v.t v.winner))) :
    Safe v.n v.d v.D v.C (s+1) y := by
  have all := throughout v.l (R:=fun i f =>
      f (y i) ≤ f (v.x i)+f (v.t i) ∧ f (v.t i) ≤ f v.D) (by
    intro i hi
    apply ((eLe (py i) (step i)).both
      ((eAdd (v.scores i) (v.bids i)).both (eLe (v.bids i) (bt i hi)))).imp
    intro f z; dsimp only;rw [← z.2.1];exact ⟨z.1,z.2.2⟩)
  let i := v.winner
  let r := R v.n v.d
  have cut : E (fun f => f (y i) ≤ f (v.x i) - r*f (v.t i)) := by
    apply ((eLe (py i) won).both
      ((eDiff (v.scores i) (smNN r (v.bids i))).both (eSm r (v.bids i)))).imp
    intro f z
    rw [← z.2.2,← z.2.1];exact z.1
  unfold Safe at h
  apply (h.both ((ePos v.pos).both ((eOrder v.scores ord).both
    (all.both (cut.both v.eWin))))).imp
  intro f u
  obtain ⟨old,p,sorted,atAll,saving,winner⟩ := u
  have win : Online.winner v.n v.d (f v.D) v.C (fun j => f (v.x j))
      (fun j => f (v.t j)) v.l = i := by
    change v.l[Ledger.win (v.projected f)]?.getD 0 = _
    rw [winner];rfl
  apply Online.stepSafe old
  rw [← Online.symmetric _ _ _ _ _ per,← Online.symmetric _ _ _ _ (fun j => f (v.x j)) per]
  apply Online.scheduled hn (by omega) fs p hc
    (per.length_eq.trans length_range) sorted (t:=fun j => f (v.t j))
    (fun j hj => (atAll _ hj).1) (fun j hj => (atAll _ hj).2)
  rw [win];exact saving

theorem scoreBound (p : 0 < D) (hd : 3 ≤ d) (hc : Online.reserve n d ≤ C)
    (px : ∀ i, 0 ≤ x i) (h : Safe n d D C s x) {i} (hi : i < n) :
    x i ≤ sm (n*R n d) D := by
  unfold Safe at h
  obtain ⟨f,old,pf,eq,cmp⟩ := (h.both ((ePos p).both ((eSm (n*R n d) (weak p)).both
    (eCmp (px i) (smNN (n*R n d) (weak p)))))).use
  apply cmp.mp
  rw [eq,show n*R n d*f D = f D*R n d*n by ac_rfl]
  have sub : [i] <+ range n := by simpa using hi
  have e := Online.nonpositive pf hd hc length_range old sub
  simpa [Families.mass,Online.tax] using e

#print axioms advance
#print axioms scoreBound
end Exact
