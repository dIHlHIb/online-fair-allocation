import FiniteTests
import Guarantee

namespace Exact
open Scalar List Budget
variable {F : Type} [Scalar F]

def totalV (x : Nat → F) : List Nat → F
  | [] => 0
  | i::l => x i + totalV x l

theorem totalNN {x : Nat → F} (h : ∀ i, 0 ≤ x i) (l : List Nat) :
    0 ≤ totalV x l := by
  induction l with
  | nil => exact self _
  | cons i l ih => exact plusNN (h i) ih

theorem eTotal {x : Nat → F} (h : ∀ i, 0 ≤ x i) (l : List Nat) :
    E (fun f => f (totalV x l) = Families.mass (fun i => f (x i)) l) := by
  induction l with
  | nil => exact eZero
  | cons i l ih =>
    apply (ih.both (eAdd (h i) (totalNN h l))).imp
    intro f u
    rw [totalV,u.2,u.1,Families.mass]

/-- x and t are numerators in a common positive unit D, with sorted
agent list l. C shifts binary exponents into the nonnegative range. -/
structure Input (F : Type) [Scalar F] where
  n : Nat
  d : Nat
  C : Nat
  D : F
  x : Nat → F
  t : Nat → F
  l : List Nat
  pos : 0 < D
  scores : ∀ i, 0 ≤ x i
  bids : ∀ i, 0 ≤ t i

namespace Input
variable (v : Input F)

def atPos (j : Nat) := v.t (v.l[j]?.getD 0)
def projected (f : F → Nat) :=
  Online.pack v.n v.d (f v.D) v.C (fun i => f (v.x i)) (fun i => f (v.t i)) v.l

noncomputable def exponent (j : Nat) :=
  let s := v.l.take (j+1)
  diff (sm v.C v.D + sm v.d (totalV v.x s))
    (sm v.d (sm (Online.tax v.n s.length) (sm (R v.n v.d) v.D)))

theorem eExponent (j : Nat) : E (fun f => f (v.exponent j) = (v.projected f).a j) := by
  let s := v.l.take (j+1)
  let b := Online.tax v.n s.length
  let r := R v.n v.d
  have p := weak v.pos
  have a := totalNN v.scores s
  have left := eAdd (smNN v.C p) (smNN v.d a)
  have right := smNN b (smNN r p)
  have u := eDiff (plusNN (smNN v.C p) (smNN v.d a)) (smNN v.d right)
  apply (u.both (left.both ((eSm v.C p).both ((eSm v.d a).both
    ((eTotal v.scores s).both ((eSm v.d right).both
      ((eSm b (smNN r p)).both (eSm r p)))))))).imp
  intro f h
  obtain ⟨hd,hl,hC,hx,ht,hf,hb,hr⟩ := h
  change f (diff (sm v.C v.D + sm v.d (totalV v.x s)) (sm v.d (sm b (sm r v.D)))) =
    f v.D*v.C + v.d*Families.mass (fun i => f (v.x i)) s - v.d*(f v.D*r*b)
  rw [hd,hl,hC,hx,ht,hf,hb,hr,Nat.mul_comm v.C,Nat.mul_comm b,Nat.mul_comm r]

variable [Arch F]

noncomputable def power (j : Nat) := 2^(fl v.D (v.exponent j))

noncomputable def top : List Nat → Nat
  | [] => 0
  | j::l => max (v.power j) (top l)

noncomputable def proxy (j : Nat) := v.top ((range v.n).drop j)
noncomputable def product (j : Nat) := sm (v.proxy j) (v.atPos j)

theorem ePower (j : Nat) :
    E (fun f => (v.projected f).base j = f v.D * v.power j) := by
  have h : 0 ≤ v.exponent j := diffNN _ _
  apply ((v.eExponent j).both (eFloor v.pos h)).imp
  intro f u
  unfold power Ledger.Data.base
  rw [← u.2,u.1];rfl

theorem eTop (l : List Nat) :
    E (fun f => (v.projected f).top l = f v.D * v.top l) := by
  induction l with
  | nil => exact fixed (by simp [top,Ledger.Data.top])
  | cons j l ih =>
    apply ((v.ePower j).both ih).imp
    intro f h
    rw [top,Ledger.Data.top,h.1,h.2]
    rcases Nat.le_total (v.power j) (v.top l) with e|e
    · rw [Nat.max_eq_right e,Nat.max_eq_right (Nat.mul_le_mul_left _ e)]
    · rw [Nat.max_eq_left e,Nat.max_eq_left (Nat.mul_le_mul_left _ e)]

theorem eProduct (j : Nat) :
    E (fun f => Budget.product (Ledger.row (v.projected f) 0 j) = f v.D * f (v.product j)) := by
  apply ((v.eTop ((range v.n).drop j)).both (eSm (v.proxy j)
    (show 0 ≤ v.atPos j from v.bids _))).imp
  intro f h
  change f (v.atPos j)*(v.projected f).top ((range v.n).drop j) =
    f v.D * f (sm (v.proxy j) (v.atPos j))
  rw [h.1,h.2];unfold proxy;ac_rfl

theorem productNN (j : Nat) : 0 ≤ v.product j := smNN _ (v.bids _)

#print axioms eProduct
end Input
end Exact
