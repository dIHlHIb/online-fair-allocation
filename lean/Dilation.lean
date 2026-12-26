import Ordered
namespace Exact
open Scalar
variable {F : Type} [Scalar F] {x y z : F}

/-- Natural multiples, including when the multiplier is an exponent shift. -/
def sm : Nat → F → F
  | 0, _ => 0
  | n+1, a => sm n a + a

theorem smOne (x : F) : sm 1 x = x := zeroAdd _
theorem smZero (n : Nat) : sm n (0 : F) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sm,ih,add0]

theorem smAdd (a b : Nat) (x : F) : sm (a+b) x = sm a x + sm b x := by
  induction b with
  | zero => simp only [Nat.add_zero,sm,add0]
  | succ b ih => rw [← Nat.add_assoc,sm,ih,sm,plus]

theorem smPlus (a : Nat) (x y : F) : sm a (x+y) = sm a x + sm a y := by
  induction a with
  | zero => exact (add0 _).symm
  | succ a ih => rw [sm,ih,sm,sm]; ac_rfl

theorem smTimes (a b : Nat) (x : F) : sm (a*b) x = sm a (sm b x) := by
  induction a with
  | zero => rw [Nat.zero_mul];rfl
  | succ a ih => rw [Nat.succ_mul,smAdd,ih,sm]

theorem smSwap (a b : Nat) (x : F) : sm a (sm b x) = sm b (sm a x) := by
  rw [← smTimes,← smTimes,Nat.mul_comm]

theorem mulSm (n : Nat) (x y : F) : x*sm n y = sm n (x*y) := by
  induction n with
  | zero => exact mulZero _
  | succ n ih => rw [sm,distribute,ih];rfl

theorem smRight (n : Nat) (x y : F) : sm n x*y = sm n (x*y) := by
  rw [swapMul,mulSm,swapMul y x]

theorem smLe (a : Nat) (h : x ≤ y) : sm a x ≤ sm a y := by
  induction a with
  | zero => exact self _
  | succ a ih => exact addBoth ih h

theorem smLt {a : Nat} (p : 0 < a) (h : x < y) : sm a x < sm a y := by
  cases a with
  | zero => contradiction
  | succ n => exact lelt (addR x (smLe n (weak h))) (addLtL _ h)

theorem smNN (n : Nat) (h : 0 ≤ x) : 0 ≤ sm n x := by
  simpa only [smZero] using smLe n h

theorem plusNN (p : 0 ≤ x) (q : 0 ≤ y) : 0 ≤ x+y := chain p (growWeak _ q)
theorem mulNonneg (p : 0 ≤ x) (q : 0 ≤ y) : 0 ≤ x*y := by
  simpa only [mulZero] using mulNN p q

theorem smMono {a b : Nat} (p : 0 ≤ x) (h : a ≤ b) : sm a x ≤ sm b x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [smAdd];exact growWeak _ (smNN _ p)

/-- The Archimedean law. For any positive unit there is an integer
multiple above the supplied value. -/
class Arch (F : Type) [Scalar F] : Prop where
  above (x y : F) : 0 < x → ∃ n, y < sm n x

theorem integerSm (n : Nat) (x : Int) : sm n x = (n : Int)*x := by
  induction n with
  | zero => simp [sm]
  | succ n ih => simp [sm,ih,Int.add_mul]

instance : Arch Int where
  above x y p := by
    refine ⟨y.toNat+1,?_⟩
    rw [integerSm]
    have e := Int.mul_le_mul_of_nonneg_left (show 1 ≤ x by omega)
      (show 0 ≤ ((y.toNat+1 : Nat) : Int) by omega)
    omega

variable [Arch F]

theorem bracket (p : 0 < x) (q : 0 ≤ y) :
    ∃ n, sm n x ≤ y ∧ y < sm (n+1) x := by
  obtain ⟨n,h⟩ := Arch.above x y p
  induction n with
  | zero => exact False.elim (clash h q)
  | succ n ih =>
    rcases total (sm n x) y with e|e
    · exact ⟨n,e,h⟩
    · by_cases eq : y = sm n x
      · exact ⟨n,eqLe eq.symm,h⟩
      · exact ih (less.mpr ⟨e,eq⟩)

/-- floor(y/x). The sentinel zero outside the domain is unused. -/
noncomputable def fl (x y : F) : Nat := by
  classical
  exact if h : 0 < x ∧ 0 ≤ y then Classical.choose (bracket h.1 h.2) else 0

theorem spec (p : 0 < x) (q : 0 ≤ y) :
    sm (fl x y) x ≤ y ∧ y < sm (fl x y+1) x := by
  unfold fl
  rw [dif_pos (And.intro p q)]
  exact Classical.choose_spec (bracket p q)

omit [Arch F] in
theorem byOrder {i j : Nat} (p : 0 ≤ x) (lt : sm i x < sm j x) : i < j :=
  Nat.lt_of_not_ge (fun e => clash lt (smMono p e))

theorem carry (p : 0 ≤ x) (q : 0 ≤ y) :
    fl 1 x + fl 1 y ≤ fl 1 (x+y) ∧ fl 1 (x+y) ≤ fl 1 x + fl 1 y + 1 := by
  obtain ⟨a,b⟩ := spec pos1 p
  obtain ⟨c,d⟩ := spec pos1 q
  obtain ⟨l,h⟩ := spec pos1 (plusNN p q)
  have u := lelt (addBoth a c) h
  have v := lelt l (ltlt (addLtR _ b) (addLtL _ d))
  rw [← smAdd] at u v
  have := byOrder (weak pos1) u
  have := byOrder (weak pos1) v
  omega

theorem quarters (p : 0 ≤ x) : fl 1 (sm 4 x) / 4 = fl 1 x := by
  obtain ⟨a,b⟩ := spec pos1 p
  obtain ⟨c,d⟩ := spec pos1 (smNN 4 p)
  have e := lelt (smLe 4 a) d
  have f := lelt c (smLt (by decide : 0 < 4) b)
  rw [← smTimes] at e f
  have := byOrder (weak pos1) e
  have := byOrder (weak pos1) f
  omega

#print axioms quarters
end Exact
