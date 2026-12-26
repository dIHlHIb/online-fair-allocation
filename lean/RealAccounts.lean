import Transport

namespace Exact
open Scalar List
open scoped Classical

variable {F : Type} [Scalar F] {x y z : F}

noncomputable def larger (x y : F) := if x ≤ y then y else x
theorem highLeft (x y : F) : x ≤ larger x y := by
  unfold larger;split
  · assumption
  · exact self _
theorem highRight (x y : F) : y ≤ larger x y := by
  unfold larger;split
  · exact self _
  · rename_i h;exact weak (flip h)
theorem highLe (a : x ≤ z) (b : y ≤ z) : larger x y ≤ z := by
  unfold larger;split <;> assumption

structure Totals (F : Type) where
  V : F
  B : F
  U : F
  H : F

def Valid (a : Totals F) :=
  0 ≤ a.B ∧ 0 ≤ a.U ∧ 0 ≤ a.H ∧ (a.H = 0 → a.V = 0) ∧ a.H ≤ a.B+a.U

/-- The denominator is H, with a harmless unit when H vanishes. -/
noncomputable def den (x : F) := if 0 < x then x else 1

theorem denPos (x : F) : 0 < den x := by
  unfold den;split
  · assumption
  · exact pos1

theorem denGe (x : F) : x ≤ den x := by
  unfold den;split
  · exact self _
  · rename_i h;exact chain (rev h) (weak pos1)

noncomputable def raw (R : Nat) (a : Totals F) := diff a.V (sm (R+1) a.B)

noncomputable def next (a : Totals F) (v : F) (won : Prop) [Decidable won] : Totals F :=
  ⟨a.V+v,if won then a.B+v else a.B,if won then a.U else larger a.U v,larger a.H v⟩

variable {a : Totals F} {v D k : F} {R S : Nat}

theorem validNext (h : Valid a) (p : 0 ≤ v) (won : Prop) [Decidable won] :
    Valid (next a v won) := by
  obtain ⟨b,u,t,zero,out⟩ := h
  have left := highLeft a.H v
  have right := highRight a.H v
  have old := chain t left
  have eq : larger a.H v = 0 → a.V + v = 0 := by
    intro e
    rw [e] at left right
    rw [zero (anti left t),anti right p,add0]
  simp only [Valid,next]
  split
  · refine ⟨plusNN b p,u,old,eq,highLe ?_ ?_⟩
    · exact chain out (addR _ (growWeak _ p))
    · exact chain (by simpa only [zeroAdd] using addR v b : v ≤ a.B+v) (growWeak _ u)
  · have le := highLeft a.U v
    exact ⟨b,chain u le,old,eq,highLe (chain out (addL _ le))
      (chain (highRight _ _) (by simpa only [zeroAdd] using addR (larger a.U v) b))⟩

theorem rawZero (R : Nat) (h : Valid a) (e : a.H = 0) : raw R a = 0 :=
  dZero (by rw [h.2.2.2.1 e]; exact smNN _ h.1)

theorem rawMono (h : Valid a) (le : R ≤ S) : raw S a ≤ raw R a :=
  (dLe (diffNN _ _)).mpr (chain (selfDiff _ _) (addL _ (smMono h.1 (Nat.add_le_add_right le 1))))

theorem preScore (h : Valid a) (p : 0 < D) (pk : 0 < k) (le : R ≤ S)
    (old : den a.H*x = D*raw R a)
    (new : den (larger a.H v)*y = k*D*raw S a)
    (px : 0 ≤ x) (py : 0 ≤ y) : y ≤ k*x := by
  by_cases e : a.H = 0
  · rw [rawZero S h e,mulZero] at new
    apply unmul (denPos (larger a.H v))
    rw [new]
    exact mulNonneg (weak (denPos _)) (mulNonneg (weak pk) px)
  have pos := less.mpr ⟨h.2.2.1,Ne.symm e⟩
  have cmp : den a.H ≤ den (larger a.H v) := by
    rw [den,if_pos pos];exact chain (highLeft _ _) (denGe _)
  apply unmul (denPos a.H)
  apply chain (show den a.H*y ≤ den (larger a.H v)*y by
    rw [swapMul,swapMul _ y]; exact mulNN py cmp)
  rw [new,show den a.H*(k*x) = k*(den a.H*x) by ac_rfl,old,← times]
  exact mulL (positive pk p) (rawMono h le)

theorem rawStep (R : Nat) (a : Totals F) (p : 0 ≤ v) (won : Prop) [Decidable won] :
    raw R (next a v won) ≤ raw R a + v ∧
    (won → raw R (next a v won) ≤ diff (raw R a) (sm R v)) := by
  have q : 0 ≤ raw R a := diffNN _ _
  have u : a.V ≤ raw R a + sm (R+1) a.B := selfDiff _ _
  by_cases g : won
  · have e : raw R (next a v won) ≤ diff (raw R a) (sm R v) := by
      simp only [raw,next,if_pos g]
      apply (dLe (diffNN _ _)).mpr
      rw [smPlus, show sm (R+1) v = sm R v + v from rfl]
      apply chain (addR _ (chain u (addR _ (selfDiff _ (sm R v)))))
      exact eqLe (by unfold raw;ac_rfl)
    have lower : diff (raw R a) (sm R v) ≤ raw R a := (dLe q).mpr (growWeak _ (smNN _ p))
    exact ⟨chain (chain e lower) (growWeak _ p),fun _ => e⟩
  · refine ⟨?_,fun t => False.elim (g t)⟩
    simp only [raw,next,if_neg g]
    apply (dLe (plusNN q p)).mpr
    exact chain (addR v u) (eqLe (by unfold raw;ac_rfl))

theorem scoreStep (R : Nat) (a : Totals F) (p : 0 ≤ v) (won : Prop) [Decidable won]
    (pk : 0 < k) :
    k*raw R (next a v won) ≤ k*raw R a + k*v ∧
    (won → k*raw R (next a v won) ≤ diff (k*raw R a) (sm R (k*v))) := by
  obtain ⟨h,u⟩ := rawStep R a p won
  rw [← distribute,← mulSm,← scaleDiff pk]
  exact ⟨mulL pk h,fun e => mulL pk (u e)⟩

theorem finalBound (n R : Nat) (h : Valid a) (p : 0 < D)
    (eq : den a.H*x = D*raw R a) (cap : x ≤ sm (n*R) D) :
    a.V ≤ sm ((n+1)*R+1) (a.B+a.U) := by
  by_cases e : a.H = 0
  · rw [h.2.2.2.1 e];exact smNN _ (plusNN h.1 h.2.1)
  have pos := less.mpr ⟨h.2.2.1,Ne.symm e⟩
  have u := mulL (denPos a.H) cap
  rw [eq,mulSm,swapMul (den a.H),← mulSm,den,if_pos pos] at u
  have b := chain (unmul p u) (smLe _ h.2.2.2.2)
  rw [show (n+1)*R+1 = n*R+(R+1) by rw [Nat.succ_mul,Nat.add_assoc],smAdd]
  exact chain (selfDiff _ _) (addBoth b (smLe _ (growWeak _ h.2.1)))

#print axioms preScore
#print axioms finalBound
end Exact
