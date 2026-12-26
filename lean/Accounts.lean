import Start

namespace Online
open Budget

/-- A nonnegative rational, with no restriction on precision. -/
structure Value where
  num : Nat
  den : Nat
  pos : 0 < den

abbrev Item := Nat → Value

/-- Row totals V, B, U, H in units of 1/q. -/
structure Account where
  q : Nat
  V : Nat
  B : Nat
  U : Nat
  H : Nat

def sound (a : Account) := 0 < a.q ∧ (a.H = 0 → a.V = 0) ∧ a.H ≤ a.B + a.U

def incoming (a : Account) (v : Value) := a.q*v.num

/-- Change to common units and include the new item in H only. -/
def prepare (a : Account) (v : Value) : Account :=
  ⟨a.q*v.den,v.den*a.V,v.den*a.B,v.den*a.U,max (v.den*a.H) (incoming a v)⟩

def award (a : Account) (v : Nat) (won : Prop) [Decidable won] : Account :=
  ⟨a.q,a.V+v,if won then a.B+v else a.B,if won then a.U else max a.U v,a.H⟩

def divisor (a : Account) := max a.H 1
def score (R D : Nat) (a : Account) := D / divisor a * (a.V - (R+1)*a.B)
def bid (D : Nat) (a : Account) (v : Nat) := D / divisor a * v

theorem soundNext (a : Account) (v : Value) (won : Prop) [Decidable won] (h : sound a) :
    sound (award (prepare a v) (incoming a v) won) := by
  have q := Nat.mul_pos h.1 v.pos
  have e := Nat.mul_le_mul_left v.den h.2.2
  rw [Nat.mul_add] at e
  have z : v.den*a.H = 0 → v.den*a.V = 0 := by
    intro hz
    have h0 := h.2.1 (by
      by_cases pos : 0 < a.H
      · have := Nat.mul_pos v.pos pos;omega
      · omega)
    rw [h0,Nat.mul_zero]
  unfold sound
  simp only [award,prepare]
  split <;> omega

theorem bidBound (D : Nat) (a : Account) (v : Nat) (h : v ≤ a.H) : bid D a v ≤ D :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.le_max_left _ _)))
    (Nat.div_mul_le_self _ _)

theorem nextScore (R D : Nat) (a : Account) (v : Nat) (won : Prop) [Decidable won] :
    score R D (award a v won) ≤ score R D a + bid D a v ∧
    (won → score R D (award a v won) ≤ score R D a - R*bid D a v) := by
  unfold score bid divisor
  simp only [award]
  by_cases w : won
  · simp only [if_pos w]
    have eq : a.V+v-(R+1)*(a.B+v) = a.V-(R+1)*a.B - R*v := by
      rw [Nat.mul_add,Nat.succ_mul R v];omega
    rw [eq,Nat.mul_sub _ _ (R*v),Nat.mul_left_comm _ R v]
    omega
  · simp only [if_neg w]
    have e := Nat.mul_le_mul_left (D/max a.H 1)
      (show a.V+v-(R+1)*a.B ≤ a.V-(R+1)*a.B + v by omega)
    rw [Nat.mul_add] at e
    exact ⟨e, fun h => False.elim (w h)⟩

theorem exactScore {a : Account} {D : Nat} (R : Nat) (ex : divisor a ∣ D) :
    divisor a * score R D a = D*(a.V - (R+1)*a.B) := by
  rw [score,← Nat.mul_assoc,Nat.mul_div_cancel' ex]

theorem rescore {a : Account} (v : Value) (h : sound a) {D k R S : Nat}
    (rs : R ≤ S) (ex : divisor a ∣ D) (ex' : divisor (prepare a v) ∣ k*D) :
    score S (k*D) (prepare a v) ≤ k*score R D a := by
  by_cases z : a.H = 0
  · simp [score,prepare,h.2.1 z]
  have ge : v.den*divisor a ≤ divisor (prepare a v) := by
    simp only [divisor,prepare,Nat.max_eq_left (show 1 ≤ a.H by omega)]
    omega
  have sub : (prepare a v).V - (S+1)*(prepare a v).B ≤ v.den*(a.V-(R+1)*a.B) := by
    simp only [prepare,Nat.mul_sub,Nat.mul_left_comm (S+1) v.den]
    have := Nat.mul_le_mul_left v.den (Nat.mul_le_mul_right a.B (Nat.add_le_add_right rs 1))
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < divisor (prepare a v) by unfold divisor;omega)
  rw [exactScore S ex']
  apply Nat.le_trans (Nat.mul_le_mul_left _ sub)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ ge)
  rw [show v.den*divisor a*(k*score R D a) = k*v.den*(divisor a*score R D a) by ac_rfl,
      exactScore R ex]
  exact Nat.le_of_eq (by ac_rfl)

theorem result {a : Account} {D n R : Nat} (p : 0 < D) (ex : divisor a ∣ D)
    (h : sound a) (cap : score R D a ≤ D*R*n) :
    a.V ≤ ((n+1)*R+1)*(a.B+a.U) := by
  apply Potential.factor n R a.V a.B a.H a.U _ h.2.2
  by_cases z : a.H = 0
  · simp [h.2.1 z]
  apply Nat.le_of_mul_le_mul_left _ p
  rw [← exactScore R ex]
  apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
  rw [show divisor a = a.H from Nat.max_eq_left (by omega)]
  exact Nat.le_of_eq (by ac_rfl)

/-- Any common multiple suffices. Multiplying avoids a reduction step. -/
def scale (a : Nat → Account) : List Nat → Nat
  | [] => 1
  | i::l => divisor (a i) * scale a l

theorem scaleSpec (a : Nat → Account) (l : List Nat) :
    0 < scale a l ∧ ∀ i ∈ l, divisor (a i) ∣ scale a l := by
  induction l with
  | nil => simp [scale]
  | cons i l ih =>
    rw [scale]
    refine ⟨Nat.mul_pos (by unfold divisor;omega) ih.1,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih.2 j h) (Nat.dvd_mul_left _ _)

#print axioms rescore
#print axioms result
end Online
