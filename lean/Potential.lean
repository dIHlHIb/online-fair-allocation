import Std

namespace Potential

/-- §3, nonprefix mass. The two neighbors are obtained by adding the
earlier omitted position and dropping the later included one. J is the
factor b^(L/2). This is the squared form, with no square root operation. -/
theorem nonprefixMass (p add drop total J : Nat)
    (neighbors : p*p*(J*J) ≤ add*drop) (ha : add ≤ total) (hd : drop ≤ total) :
    p*J ≤ total := by
  have e := Nat.le_trans neighbors (Nat.mul_le_mul ha hd)
  rw [show p*p*(J*J) = p*J*(p*J) by ac_rfl] at e
  apply Classical.byContradiction
  intro h
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h)
    (show 0 < p*J by omega)
  have le := Nat.mul_le_mul_right total (Nat.le_of_not_ge h)
  omega

/-- Any number of charged terms at one common scale. Entries are pairs
of old and new masses. Includes the zero-clipping charges. -/
theorem extra (B J P : Nat) (l : List (Nat × Nat))
    (small : ∀ z ∈ l, z.1 * J ≤ P) (growth : ∀ z ∈ l, z.2 ≤ B*z.1) :
    J * (l.map Prod.snd).sum ≤ l.length * (B*P) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have tail := ih (fun y h => small y (by simp [h])) (fun y h => growth y (by simp [h]))
    have he := Nat.mul_le_mul_right J (growth z (by simp))
    rw [Nat.mul_comm z.2,Nat.mul_assoc] at he
    have := Nat.le_trans he (Nat.mul_le_mul_left B (small z (by simp)))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul]
    omega

/-- (1) and (3) in the form needed by the induction. P includes the
empty set. The paid prefixes fit in P, with at most two families of
2^n exceptions. B = b^n and J = b^(L/2). -/
theorem roundBound (n B J P paid s : Nat) (l : List (Nat × Nat))
    (length : l.length ≤ 2^(n+1)) (prefixes : paid ≤ P)
    (small : ∀ z ∈ l, z.1 * J ≤ P) (growth : ∀ z ∈ l, z.2 ≤ B*z.1)
    (schedule : 8*s*(s+1)*2^(n+3)*B ≤ J) (hJ : 0 < J) :
    8*s*(s+1)*(paid + (l.map Prod.snd).sum) ≤ (8*s*(s+1)+1)*P := by
  let K := 8*s*(s+1)
  have count : l.length ≤ 2^(n+3) :=
    Nat.le_trans length (Nat.pow_le_pow_right (by decide) (by omega))
  have cap := Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_left K count)) schedule
  have he := Nat.mul_le_mul_left K (extra B J P l small growth)
  have hc := Nat.mul_le_mul_right P cap
  simp only [Nat.mul_assoc] at hc he
  rw [Nat.mul_left_comm K J] at he
  have le := Nat.le_of_mul_le_mul_left (Nat.le_trans he hc) hJ
  have := Nat.mul_le_mul_left K prefixes
  change K * _ ≤ (K+1)*P
  rw [Nat.mul_add,Nat.succ_mul]
  omega

/-- §4. Potentials P(s) use common positive units Q.
The invariant is 4P(s) + Q/(s+1) ≤ 6Q after clearing denominators.
It replaces the infinite product and exponential estimate. -/
theorem allRounds (P : Nat → Nat) (Q : Nat) (start : 4*P 0 ≤ 5*Q)
    (step : ∀ s, 1 ≤ s → P (s-1) ≤ 2*Q →
      8*s*(s+1)*P s ≤ (8*s*(s+1)+1)*P (s-1)) (m : Nat) :
    4*(m+1)*P m + Q ≤ 6*(m+1)*Q ∧ P m ≤ 2*Q := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    let s := m+1
    have h := step s (by unfold s; omega) (by simpa [s] using ih.2)
    have sh : s-1 = m := by unfold s; omega
    rw [sh,Nat.succ_mul (8*s*(s+1))] at h
    have inv : 4*s*P m + Q ≤ 6*s*Q := ih.1
    have prev := Nat.mul_le_mul_left (2*(s+1)) inv
    have pre : 8*s*(s+1)*P m + 2*s*Q + 2*Q ≤ 2*s*(6*(s+1)*Q) := by
      rw [Nat.mul_add,show 2*(s+1)*(4*s*P m) = 8*s*(s+1)*P m by
            change _ = 2*4*s*(s+1)*P m; ac_rfl,
          show 2*(s+1)*(6*s*Q) = 2*s*(6*(s+1)*Q) by ac_rfl,
          Nat.mul_succ 2,Nat.add_mul] at prev
      omega
    have main : 4*(s+1)*P s + Q ≤ 6*(s+1)*Q := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*s by unfold s; omega)
      rw [Nat.mul_add,show 2*s*(4*(s+1)*P s) = 8*s*(s+1)*P s by
            change _ = 2*4*s*(s+1)*P s; ac_rfl]
      have : P m ≤ 2*Q := ih.2
      omega
    refine ⟨main,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(s+1) by omega)
    change 4*(s+1)*P s ≤ _
    rw [show 4*(s+1)*(2*Q) = 8*((s+1)*Q) by
         change _ = 4*2*((s+1)*Q); ac_rfl]
    simp only [Nat.mul_assoc] at main ⊢
    omega

/-- V, B and U have their meanings from §1. Input scoreCap is the
singleton exponent bound with the denominator cleared. -/
theorem factor (n R V B H U : Nat)
    (scoreCap : V - (R+1)*B ≤ n*R*H) (outside : H ≤ B+U) :
    V ≤ ((n+1)*R+1)*(B+U) := by
  have := Nat.mul_le_mul_left (n*R) outside
  have := Nat.mul_le_mul_left (R+1) (show B ≤ B+U by omega)
  rw [Nat.succ_mul n R, Nat.add_assoc, Nat.add_mul]
  omega

theorem exampleRounds : ∀ m, 4*(m+1)*5 + 4 ≤ 6*(m+1)*4 ∧ 5 ≤ 2*4 :=
  allRounds (fun _ => 5) 4 (by decide) (by intro s _ _; simp [Nat.succ_mul])

#print axioms nonprefixMass
#print axioms extra
#print axioms roundBound
#print axioms allRounds
#print axioms factor
#print axioms exampleRounds
end Potential
