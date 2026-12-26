import Std

namespace Dyadic

/-- D times the linear interpolant of 2^x at x = a/D.
A common integer shift of all logarithms keeps a nonnegative. -/
def w (D a : Nat) := (D + a%D)*2^(a/D)

theorem shift (D a k : Nat) (p : 0 < D) :
    w D (a + D*k) = w D a * 2^k := by
  simp [w, Nat.add_mul_div_left _ _ p, Nat.pow_add, Nat.mul_assoc]

theorem step (D a : Nat) (p : 0 < D) :
    w D (a+1) = w D a + 2^(a/D) := by
  have eq := Nat.mod_add_div a D
  have sm := Nat.mod_lt a p
  by_cases h : a%D+1 < D
  · rw [show a+1 = a%D+1+D*(a/D) by omega, shift _ _ _ p]
    simp [w, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, ← Nat.add_assoc, Nat.add_mul]
  · rw [show a+1 = 0+D*(a/D+1) by rw [Nat.mul_succ]; omega, shift _ _ _ p,
        Nat.pow_succ]
    simp only [w,Nat.zero_mod,Nat.zero_div,Nat.pow_zero,Nat.mul_one,Nat.add_zero]
    rw [← Nat.mul_assoc, ← Nat.succ_mul, show (D + a%D).succ = D+D by omega, Nat.add_mul]
    omega

theorem mono {D a b : Nat} (p : 0 < D) (e : a ≤ b) : w D a ≤ w D b := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [step _ _ p]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem strict {D a b : Nat} (p : 0 < D) (e : a < b) : w D a < w D b := by
  have q := mono p e
  rw [step _ _ p] at q
  have : 0 < 2^(a/D) := Nat.pow_pos (by decide)
  omega

/-- Bound a chord by separating the first u slopes from the remaining ones. -/
theorem chord (D a u : Nat) (p : 0 < D) (hu : u ≤ D) :
    D*w D (a+u) ≤ D*w D a + u*w D a := by
  let m := 2^((a+u)/D)
  have left (k : Nat) (hk : k ≤ u) : w D (a+k) ≤ w D a + k*m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have le : 2^((a+k)/D) ≤ m := Nat.pow_le_pow_right (by decide)
        ((Nat.le_div_iff_mul_le p).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)))
      rw [← Nat.add_assoc, step _ _ p, Nat.succ_mul]
      omega
  have right (k : Nat) : w D (a+u)+k*m ≤ w D (a+u+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have le : m ≤ 2^((a+u+k)/D) := Nat.pow_le_pow_right (by decide)
        ((Nat.le_div_iff_mul_le p).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)))
      rw [← Nat.add_assoc, step _ _ p, Nat.succ_mul]
      omega
  have r := right (D-u)
  rw [show a+u+(D-u) = a+D*1 by omega, shift _ _ _ p, Nat.pow_one] at r
  have x := Nat.mul_le_mul_left (D-u) (left u (Nat.le_refl _))
  have y := Nat.mul_le_mul_left u r
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at y
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (D-u) u] at x
  have e (z : Nat) : (D-u)*z + u*z = D*z := by rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  have := e (w D (a+u))
  have := e (w D a)
  omega

theorem saving (D a u : Nat) (p : 0 < D) (hu : u ≤ D) :
    2*D*w D a + u*w D (a+u) ≤ 2*D*w D (a+u) := by
  have h := chord D (a+u) (D-u) p (by omega)
  rw [show a+u+(D-u) = a+D*1 by omega, shift _ _ _ p, Nat.pow_one,
    ← Nat.mul_assoc] at h
  have e : (D-u)*w D (a+u) + u*w D (a+u) = D*w D (a+u) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  simp only [Nat.mul_assoc]
  omega

#print axioms chord
#print axioms saving
end Dyadic
