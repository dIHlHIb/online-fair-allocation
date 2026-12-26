import Round
namespace Online
open Families List Dyadic Budget

def Safe (n d D C s : Nat) (x : Nat → Nat) (l : List Nat) :=
  4*(s+1)*pot n d D C x l + unitW D C ≤ 6*(s+1)*unitW D C

variable {n d D C s : Nat} {l a : List Nat} {x y : Nat → Nat}

theorem cap (h : Safe n d D C s x l) : pot n d D C x l ≤ 2*unitW D C := by
  unfold Safe at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*(s+1) by omega)
  rw [show 4*(s+1)*(2*unitW D C) = 8*((s+1)*unitW D C) by change _ = 4*2*_; ac_rfl]
  simp only [Nat.mul_assoc] at h ⊢
  omega

theorem stepSafe (h : Safe n d D C s x l)
    (step : 8*(s+1)*(s+2)*pot n d D C y l ≤
      (8*(s+1)*(s+2)+1)*pot n d D C x l) :
    Safe n d D C (s+1) y l := by
  let k := s+1
  let U := unitW D C
  let P := pot n d D C x l
  let T := pot n d D C y l
  have prev := Nat.mul_le_mul_left (2*(k+1)) (show 4*k*P + U ≤ 6*k*U from h)
  have bound : P ≤ 2*U := cap h
  have st : 8*k*(k+1)*T ≤ (8*k*(k+1)+1)*P := step
  rw [Nat.succ_mul (8*k*(k+1))] at st
  rw [Nat.mul_add,show 2*(k+1)*(4*k*P) = 8*k*(k+1)*P by change _ = 2*4*k*(k+1)*P; ac_rfl,
      show 2*(k+1)*(6*k*U) = 2*k*(6*(k+1)*U) by ac_rfl,Nat.mul_succ 2,Nat.add_mul] at prev
  change 4*(k+1)*T + U ≤ 6*(k+1)*U
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by unfold k;omega)
  rw [Nat.mul_add,show 2*k*(4*(k+1)*T) = 8*k*(k+1)*T by change _ = 2*4*k*(k+1)*T;ac_rfl]
  omega

theorem nonpositive (p : 0 < D) (hd : 3 ≤ d) (hc : reserve n d ≤ C)
    (len : l.length = n) (h : Safe n d D C s x l) (ha : a <+ l) :
    mass x a ≤ D*R n d*tax n a.length := by
  have hs : a.length ≤ n := by rw [← len];exact ha.length_le
  by_cases e : a = []
  · simp [e,mass]
  have b := cap h
  unfold pot family at b
  rw [mass,constant] at b
  have le := one ((allSub l a).mpr ⟨e,ha⟩) (weight n d D C x)
  have u : weight n d D C x a ≤ unitW D C := by omega
  have log : logW n d D C x a ≤ D*C := by
    exact Nat.le_of_not_lt (fun z => Nat.not_lt_of_ge u (strict p z))
  have g := exactLog hc D x hs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
  unfold fee at g
  omega

theorem scaled (D a c k : Nat) (p : 0 < D) (pk : 0 < k) :
    w (k*D) (k*a + k*D*c) = k*2^c*w D a := by
  rw [shift _ _ _ (Nat.mul_pos pk p)]
  unfold w
  rw [Nat.mul_mod_mul_left,Nat.mul_div_mul_left _ _ pk,← Nat.mul_add]
  ac_rfl

theorem changeUnit (p : 0 < D) (hd : 3 ≤ d) (hc : reserve n d ≤ C)
    (len : l.length = n) (h : Safe n d D C s x l)
    {k e : Nat} (c : Nat) (pk : 0 < k) (de : d ≤ e)
    (hc' : reserve n e ≤ C+c)
    (sm : ∀ i ∈ l, y i ≤ k*x i) : Safe n e (k*D) (C+c) s y l := by
  have cost : R n d ≤ R n e := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ de))
  have localW (a) (ha : a <+ l) :
      weight n e (k*D) (C+c) y a ≤ k*2^c * weight n d D C x a := by
    have size : a.length ≤ n := by rw [← len];exact ha.length_le
    have sm' (b) (sub : b <+ l) : mass y b ≤ k*mass x b := by
      induction b with
      | nil => simp [mass]
      | cons i b ih =>
        rw [mass,mass,Nat.mul_add]
        exact Nat.add_le_add (sm i (sub.subset (by simp))) (ih (sublist_of_cons_sublist sub))
    let t := D*R n d*tax n a.length
    let u := k*D*R n e*tax n a.length
    have neg : mass x a ≤ t := nonpositive p hd hc len h ha
    have co : k*t ≤ u := by
      unfold t u
      simp only [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
    have cmp : k*(t - mass x a) ≤ u - mass y a := by
      rw [Nat.mul_sub]
      have := sm' a ha
      omega
    have h1 := Nat.mul_le_mul de cmp
    rw [Nat.mul_left_comm d k,Nat.mul_sub d,Nat.mul_sub e,Nat.mul_sub k] at h1
    have h2 := exactLog hc' (k*D) y size
    have h3 := congrArg (k*·) (exactLog hc D x size)
    unfold fee at h2 h3
    simp only [Nat.mul_add, ← Nat.mul_assoc k D C] at h2 h3
    unfold t u at h1
    have := Nat.mul_le_mul_left k (Nat.mul_le_mul_left d neg)
    have uy := Nat.mul_le_mul_left e (Nat.le_trans (sm' a ha) (Nat.le_trans (Nat.mul_le_mul_left k neg) co))
    unfold u at uy
    unfold t at this
    unfold weight
    rw [← scaled _ _ _ _ p pk]
    apply mono (Nat.mul_pos pk p)
    omega
  let z := k*2^c
  have boundP (b : List (List Nat)) (hb : ∀ a ∈ b, a <+ l) :
      mass (weight n e (k*D) (C+c) y) b ≤ z * mass (weight n d D C x) b := by
    induction b with
    | nil => simp [mass]
    | cons a b ih =>
      rw [mass,mass,Nat.mul_add]
      exact Nat.add_le_add (localW a (hb a (by simp))) (ih (fun i hi => hb i (by simp [hi])))
  have b : pot n e (k*D) (C+c) y l ≤ z * pot n d D C x l := by
    apply boundP
    intro a ha
    rcases mem_cons.mp ha with rfl|h'
    · exact nil_sublist _
    · exact ((allSub _ _).mp h').2
  have eu : unitW (k*D) (C+c) = z * unitW D C := by
    unfold unitW
    rw [Nat.mul_add,Nat.mul_assoc k D C,scaled _ _ _ _ p pk]
  unfold Safe at h ⊢
  rw [eu,Nat.mul_left_comm _ z]
  apply Nat.le_trans _ (Nat.mul_le_mul_left z h)
  rw [Nat.mul_add z,Nat.mul_left_comm z]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _

#print axioms changeUnit
#print axioms stepSafe
end Online
