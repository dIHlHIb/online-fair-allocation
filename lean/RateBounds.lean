import RealRun
import Converse
namespace Exact

theorem logMono {i j : Nat} (p : 0 < i) (h : i ≤ j) : i.log2 ≤ j.log2 := by
  have e := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt p)) h)
    (Nat.lt_log2_self (n:=j))
  apply Nat.le_of_not_gt
  intro u
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) u) e

theorem logScale (n m : Nat) (h : 4 ≤ m) :
    2 ≤ m.log2 ∧ m.log2 ≤ Schedule.need n m ∧
    Schedule.need n m ≤ (n+10)*m.log2 := by
  have l : 2 ≤ m.log2 := by
    have := logMono (by decide : 0 < 2^2) h
    rwa [Nat.log2_two_pow] at this
  have le := (Schedule.bitsExact m (Schedule.bits m) (by omega)).mp (Nat.le_refl _)
  have lo : m.log2 ≤ Schedule.bits m := by
    have e : m ≤ 2^Schedule.bits m := Nat.le_trans
      (by simpa using Nat.mul_le_mul_left m (show 1 ≤ m+1 by omega)) le
    have x := logMono (by omega : 0 < m) e
    rwa [Nat.log2_two_pow] at x
  have lim : m+1 ≤ 2^(m.log2+1) := Nat.lt_log2_self
  have high : Schedule.bits m ≤ m.log2+1+(m.log2+1) := by
    apply (Schedule.bitsExact m _ (by omega)).mpr
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (by omega) lim
  have e := Nat.mul_le_mul_left (n+8) (show 1 ≤ m.log2 by omega)
  rw [Nat.mul_one,Nat.add_mul] at e
  unfold Schedule.need
  rw [Nat.add_mul]
  omega

def rateConstant (n : Nat) := ((n+1)*Online.K n+1)*(n+10)

theorem denominator {n m d : Nat} (hn : 2 ≤ n) (hm : 4 ≤ m)
    (first : Schedule.First n m d) :
    m.log2.log2 * ((n+1)*Schedule.radius n d+1) ≤ rateConstant n*m.log2 := by
  let a := Schedule.need n m
  obtain ⟨two,lo,hi⟩ := logScale n m hm
  have ha : a.log2 ≤ a := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.log2_self_le (show a ≠ 0 by unfold a;omega))
  have log : m.log2.log2 ≤ a.log2 := logMono (by omega) lo
  have le : Schedule.radius n d * a.log2 ≤ Online.K n * a := by
    unfold Online.K
    rw [Nat.add_mul]
    by_cases h : 3 < d
    · exact Nat.le_trans (Schedule.rate n _ _ hn h first) (Nat.le_add_left _ _)
    · have e : d = 3 := Nat.le_antisymm (Nat.le_of_not_gt h) first.1.1
      rw [e];exact Nat.le_trans (Nat.mul_le_mul_left _ ha) (Nat.le_add_right _ _)
  unfold rateConstant
  rw [Nat.mul_assoc _ (n+10)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ log)
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hi)
  change a.log2 * _ ≤ ((n+1)*Online.K n+1)*a
  rw [Nat.mul_comm a.log2,Nat.succ_mul ((n+1)*_),Nat.succ_mul ((n+1)*Online.K n),
    Nat.mul_assoc (n+1),Nat.mul_assoc (n+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ le) ha

/-- Take the last feasible block parameter. -/
theorem lastBlock (n m : Nat) (hm : Converse.N n ≤ m) :
    ∃ q, n ≤ q ∧ Converse.N q ≤ m ∧ m < Converse.N (q+1) := by
  have lower (q : Nat) : q+1 ≤ Converse.N q := by
    unfold Converse.N
    simpa using Nat.mul_le_mul_left (q+1) (show 1 ≤ q^(q+1)+1 by omega)
  have aux (k : Nat) : ∀ j, j+k = m → n ≤ j → Converse.N j ≤ m →
      ∃ q, n ≤ q ∧ Converse.N q ≤ m ∧ m < Converse.N (q+1) := by
    induction k with
    | zero =>
      intro j a _ h
      have := lower j;omega
    | succ k ih =>
      intro j a b h
      by_cases e : Converse.N (j+1) ≤ m
      · exact ih (j+1) (by omega) (by omega) e
      · exact ⟨j,b,h,by omega⟩
  exact aux (m-n) n (by have := lower n;omega) (Nat.le_refl _) hm

theorem upperScale {q m : Nat} (hq : 2 ≤ q)
    (a : Converse.N q ≤ m) (b : m < Converse.N (q+1)) :
    m.log2 ≤ 5*m.log2.log2*q := by
  have lo : 2^(q+1) ≤ m := by
    apply Nat.le_trans (Nat.pow_le_pow_left hq _)
    apply Nat.le_trans _ a
    unfold Converse.N
    have u := Nat.mul_le_mul_right (q^(q+1)+1) (show 1 ≤ q+1 by omega)
    rw [Nat.one_mul] at u
    omega
  have le : q+1 ≤ m.log2 := by
    have := logMono (Nat.pow_pos (by decide)) lo
    rwa [Nat.log2_two_pow] at this
  let l := m.log2.log2
  have pos : 1 ≤ l := by
    have := logMono (by decide : 0 < 2^1) (show 2 ≤ m.log2 by omega)
    rw [Nat.log2_two_pow] at this
    exact this
  have lim : q+2 ≤ 2^(l+1) := Nat.le_trans (Nat.succ_le_succ le) Nat.lt_log2_self
  have top : Converse.N (q+1) ≤ 2^((l+1)+((l+1)*(q+2)+1)) := by
    rw [Nat.pow_add,Nat.pow_succ _ ((l+1)*(q+2)),Nat.pow_mul]
    apply Nat.mul_le_mul lim
    change (q+1)^(q+2)+1 ≤ _
    have p := Nat.pow_le_pow_left (show q+1 ≤ 2^(l+1) by omega) (q+2)
    have u : 0 < (2^(l+1))^(q+2) := Nat.pow_pos (Nat.pow_pos (by decide))
    omega
  have small := Nat.lt_of_lt_of_le b top
  have size : m.log2 < (l+1)+((l+1)*(q+2)+1) :=
    (Nat.log2_lt (show m ≠ 0 by have := Nat.pow_pos (n:=q+1) (by decide : 0 < 2);omega)).mpr small
  have u : (l+1)*(q+3) ≤ 5*l*q := by
    rw [show 5*l*q = l*(5*q) by ac_rfl]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show l+1 ≤ 2*l by omega))
    rw [show 2*l*(q+3) = l*(2*(q+3)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ (l+1) (q+2)] at u
  change m.log2 ≤ 5*l*q
  omega

#print axioms denominator
#print axioms upperScale
end Exact
