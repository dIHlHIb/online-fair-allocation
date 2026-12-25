import Std

namespace Schedule

/-- s starts at 1, so s(s+1)−1 is positive. -/
def bits (s : Nat) := (s*(s+1)-1).log2 + 1
def need (n s : Nat) := n+6+bits s
def radius (n d : Nat) := 2^(3*n*d)
def half (n d : Nat) := 2^(3*n*d-1)
def Accept (n s d : Nat) := 3 ≤ d ∧ need n s ≤ d*(half n d-n)
def First (n s d : Nat) := Accept n s d ∧ ∀ e, Accept n s e → d ≤ e

theorem bitsExact (s k : Nat) (hs : 1 ≤ s) : bits s ≤ k ↔ s*(s+1) ≤ 2^k := by
  have h := Nat.mul_le_mul (show 1 ≤ s by omega) (show 2 ≤ s+1 by omega)
  unfold bits
  rw [Nat.add_one_le_iff,Nat.log2_lt (by omega)]
  omega

theorem halfExact (n d : Nat) (hn : 2 ≤ n) (hd : 3 ≤ d) :
    2 * half n d = radius n d ∧ n ≤ half n d := by
  have g := Nat.mul_le_mul_left (3*n) hd
  have pos : 1 ≤ 3*n*d := by omega
  unfold half radius
  constructor
  · rw [Nat.mul_comm,← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
  · have e : n < 2^n := Nat.lt_two_pow_self
    exact Nat.le_trans (Nat.le_of_lt e) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The bit test agrees exactly with (3), including equality. -/
theorem test (n s d : Nat) (hn : 2 ≤ n) (hs : 1 ≤ s) (hd : 3 ≤ d) :
    Accept n s d ↔ 8*s*(s+1)*2^(n+3)*2^(d*n) ≤ 2^(d * half n d) := by
  have h := (halfExact n d hn hd).2
  have le := Nat.mul_le_mul_left d h
  have e : 8*s*(s+1)*2^(n+3)*2^(d*n) = s*(s+1)*2^(n+6+d*n) := by
    rw [Nat.pow_add 2 (n+6),show n+6 = n+3+3 by omega,Nat.pow_add 2 (n+3)]
    change 2^3*s*(s+1)*2^(n+3)*2^(d*n) = _
    ac_rfl
  rw [e]
  unfold Accept need
  rw [Nat.mul_sub]
  constructor
  · intro ha
    have pow := (bitsExact s (bits s) hs).mp (Nat.le_refl _)
    apply Nat.le_trans (Nat.mul_le_mul_right _ pow)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro hb
    have sv : 1 ≤ s*(s+1) := Nat.mul_pos hs (by omega)
    have ew : 2^(n+6+d*n) ≤ 2^(d*half n d) := by
      exact Nat.le_trans (by simpa using Nat.mul_le_mul_right (2^(n+6+d*n)) sv) hb
    have bound : n+6+d*n ≤ d*half n d := by
      apply Classical.byContradiction
      intro he
      have := Nat.pow_lt_pow_of_lt (by decide : 1 < 2)
        (show d*half n d < n+6+d*n by omega)
      omega
    have add : d*half n d = (d*half n d-(n+6+d*n))+(n+6+d*n) := by omega
    rw [add,Nat.pow_add 2 (d*half n d-(n+6+d*n))] at hb
    have b := (bitsExact s (d*half n d-(n+6+d*n)) hs).mpr
      (Nat.le_of_mul_le_mul_right hb (Nat.pow_pos (by decide)))
    omega

theorem existsFirst (n s : Nat) (hn : 2 ≤ n) : ∃ d, First n s d := by
  have least : ∀ d, Accept n s d → ∃ e, First n s e := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro h
      by_cases r : ∃ e, e < d ∧ Accept n s e
      · obtain ⟨e,lt,he⟩ := r
        exact ih e lt he
      · exact ⟨d,h,fun e he => Nat.le_of_not_lt (fun lt => r ⟨e,lt,he⟩)⟩
  let d := need n s
  have hd : 3 ≤ d := by unfold d need; omega
  have g := Nat.mul_le_mul_left (3*n) hd
  have h : n < half n d := by
    have p : n < 2^n := Nat.lt_two_pow_self
    exact Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega))
  exact least d ⟨hd, by simpa [d] using Nat.mul_le_mul_left d (show 1 ≤ half n d - n by omega)⟩

theorem monotone (n s r d e : Nat) (hs : 1 ≤ s) (h : s ≤ r)
    (f : First n s d) (g : First n r e) : d ≤ e := by
  have hb := (bitsExact r (bits r) (by omega)).mp (Nat.le_refl _)
  have hw := (bitsExact s (bits r) hs).mpr
    (Nat.le_trans (Nat.mul_le_mul h (Nat.add_le_add_right h 1)) hb)
  exact f.2 e ⟨g.1.1, Nat.le_trans (Nat.add_le_add_left hw _) g.1.2⟩

theorem previous (n s d : Nat) (hn : 2 ≤ n) (hd : 3 < d) (f : First n s d) :
    (d-1)*radius n d < 2^(3*n+1)*((d-1)*n + need n s) := by
  let k := d-1
  have hk : 3 ≤ k := by unfold k; omega
  have bad : k*(half n k-n) < need n s := by
    apply Nat.lt_of_not_ge
    intro h
    have := f.2 k ⟨hk,h⟩
    unfold k at this
    omega
  rw [Nat.mul_sub] at bad
  have le : k*half n k < k*n + need n s := by
    have := Nat.mul_le_mul_left k (halfExact n k hn hk).2
    omega
  have grow : radius n d = 2^(3*n+1)*half n k := by
    rw [Nat.pow_succ,Nat.mul_assoc,(halfExact n k hn hk).1]
    unfold radius
    rw [← Nat.pow_add,Nat.add_comm (3*n),← Nat.mul_succ]
    rw [show k.succ=d by unfold k; omega]
  rw [grow,Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left le (Nat.pow_pos (by decide))

/-- A finite version of the rate calculation for d above its initial
value. Only the integer binary logarithm is used. -/
theorem rate (n s d : Nat) (hn : 2 ≤ n) (hd : 3 < d) (f : First n s d) :
    radius n d * (need n s).log2 ≤
      2^(3*n+1)*(n+1)*2*(3*n+1)*need n s := by
  let a := need n s
  have ha : 3 ≤ a := by unfold a need; omega
  have da : d ≤ a := by
    have g := Nat.mul_le_mul_left (3*n) ha
    have h : n < half n a := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    apply f.2 a
    exact ⟨ha,by simpa [a] using Nat.mul_le_mul_left a (show 1 ≤ half n a-n by omega)⟩
  have small : a ≤ 2^(d+3*n*d) := by
    rw [Nat.pow_add]
    apply Nat.le_trans f.1.2
    apply Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have logBound : a.log2 ≤ (d-1)*2*(3*n+1) := by
    have e := Nat.le_trans (Nat.log2_self_le (show a ≠ 0 by omega)) small
    have h : a.log2 ≤ d+3*n*d := by
      apply Nat.le_of_not_gt
      intro r
      exact Nat.not_lt_of_ge e (Nat.pow_lt_pow_of_lt (by decide) r)
    have t := Nat.mul_le_mul_right (3*n+1) (show d ≤ (d-1)*2 by omega)
    rw [Nat.mul_add d, Nat.mul_one, Nat.mul_comm d] at t
    omega
  have prev := previous n s d hn hd f
  have x : (d-1)*n + a ≤ (n+1)*a := by
    rw [Nat.succ_mul,Nat.mul_comm n a]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _
  have y := Nat.le_trans (Nat.le_of_lt prev) (Nat.mul_le_mul_left _ x)
  apply Nat.le_trans (Nat.mul_le_mul_left (radius n d) logBound)
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right (2*(3*n+1)) y)
    (Nat.le_of_eq (show 2^(3*n+1)*((n+1)*a)*(2*(3*n+1)) =
      2^(3*n+1)*(n+1)*2*(3*n+1)*a by ac_rfl)))
  exact Nat.le_of_eq (by ac_rfl)

theorem exampleStart : First 2 1 3 ∧ (2+1)*radius 2 3 + 1 = 786433 :=
  ⟨⟨by unfold Accept need bits; rw [show 1*(1+1)-1 = 2^0 by decide, Nat.log2_two_pow]; decide,fun _ h => h.1⟩,by decide⟩

#print axioms bitsExact
#print axioms test
#print axioms existsFirst
#print axioms monotone
#print axioms previous
#print axioms rate
#print axioms exampleStart
end Schedule
