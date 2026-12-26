import RealBids

namespace Exact.Input
open Scalar List
open scoped Classical
variable {F : Type} [Scalar F] (v : Input F)

/-- Strictly below the first large bid. -/
noncomputable def small (j : Nat) :=
  decide (¬ sm (v.n+1) v.D ≤ sm (Budget.R v.n v.d) (v.atPos j))

def rows (f : F → Nat) (a : List Nat) := a.map (Ledger.row (v.projected f) 0)

theorem eSmall (j : Nat) :
    E (fun f => Budget.smallBid v.n v.d (f v.D) (Ledger.row (v.projected f) 0 j) = v.small j) := by
  have p := weak v.pos
  have q : 0 ≤ v.atPos j := v.bids _
  let r := Budget.R v.n v.d
  apply ((eCmp (smNN (v.n+1) p) (smNN r q)).both
    ((eSm (v.n+1) p).both (eSm r q))).imp
  intro f h
  obtain ⟨a,b,c⟩ := h
  rw [b,c] at a
  change decide (r*f (v.atPos j) < (v.n+1)*f v.D) =
    decide (¬ sm (v.n+1) v.D ≤ sm r (v.atPos j))
  simp only [← a,Nat.not_le]

theorem eParts (l : List Nat) :
    E (fun f =>
      (v.rows f l).takeWhile (Budget.smallBid v.n v.d (f v.D)) = v.rows f (l.takeWhile v.small) ∧
      (v.rows f l).dropWhile (Budget.smallBid v.n v.d (f v.D)) = v.rows f (l.dropWhile v.small)) := by
  induction l with
  | nil => exact fixed (by simp [rows])
  | cons j l ih =>
    apply ((v.eSmall j).both ih).imp
    intro f h
    simp only [rows,map_cons,takeWhile,dropWhile,h.1]
    cases e : v.small j <;> simp [rows] at h ⊢ <;> exact h.2

variable [Arch F]

noncomputable def best : List Nat → F
  | [] => 0
  | j::l => if best l ≤ v.product j then v.product j else best l

noncomputable def first : List Nat → Nat
  | [] => 0
  | j::l => if v.best l ≤ v.product j then 0 else 1 + first l

theorem bestNN (l : List Nat) : 0 ≤ v.best l := by
  induction l with
  | nil => exact self _
  | cons j l ih => rw [best];split;exact v.productNN j;exact ih

theorem eBest (l : List Nat) :
    E (fun f => Budget.peak Budget.product (v.rows f l) = f v.D*f (v.best l) ∧
      Budget.firstMax (v.rows f l) = v.first l) := by
  induction l with
  | nil =>
    apply (eZero (F:=F)).imp
    intro f h; simp [best,first,rows,Budget.peak,Budget.firstMax,h]
  | cons j l ih =>
    apply (ih.both ((v.eProduct j).both ((eCmp (v.bestNN l) (v.productNN j)).both
      (ePos v.pos)))).imp
    intro f h
    obtain ⟨⟨a,b⟩,e,k,p⟩ := h
    change Budget.peak Budget.product (Ledger.row (v.projected f) 0 j :: v.rows f l) = _ ∧
      Budget.firstMax (Ledger.row (v.projected f) 0 j :: v.rows f l) = _
    rw [Budget.peak,Budget.firstMax,a,b,e,best,first]
    by_cases h : v.best l ≤ v.product j
    · have le := Nat.mul_le_mul_left (f v.D) (k.mpr h)
      rw [if_pos h,if_pos le,Nat.max_eq_left le]
      simp [h]
    · have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge (fun u => h (k.mp u))) p
      rw [if_neg h,if_neg (Nat.not_le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
      simp [h]

/-- The cutoff uses a weak comparison. When it fails the earliest
maximum wins, even when the early products are all zero. -/
noncomputable def select (a : List Nat) : List Nat → Nat
  | [] => v.first a
  | j::_ => if sm (4*v.n*v.n*v.d) (v.best a) ≤ sm (v.proxy j) v.D
            then a.length else v.first a

theorem eSelect (a b : List Nat) :
    E (fun f => Budget.select v.n v.d (f v.D) (v.rows f a) (v.rows f b) = v.select a b) := by
  cases b with
  | nil => exact (v.eBest a).imp (fun _ u => u.2)
  | cons j l =>
    let k := 4*v.n*v.n*v.d
    have p := v.bestNN a
    have q := weak v.pos
    apply ((v.eBest a).both ((v.eTop ((range v.n).drop j)).both
      ((eSm k p).both ((eSm (v.proxy j) q).both
        ((eCmp (smNN k p) (smNN (v.proxy j) q)).both (ePos v.pos)))))).imp
    intro f h
    obtain ⟨⟨peak,first⟩,top,left,right,cmp,pos⟩ := h
    rw [left,right,Nat.mul_comm (v.proxy j)] at cmp
    have same : k*(f v.D*f (v.best a)) ≤ f v.D*((v.projected f).top ((range v.n).drop j)) ↔
        sm k (v.best a) ≤ sm (v.proxy j) v.D := by
      rw [top,Nat.mul_left_comm k,← cmp]
      exact ⟨fun a => Nat.le_of_mul_le_mul_left a pos, Nat.mul_le_mul_left _⟩
    have len : (v.rows f a).length = a.length := by simp [rows]
    change Budget.select _ _ _ _ (Ledger.row (v.projected f) 0 j :: v.rows f l) = _
    rw [Budget.select,select,peak,first,len]
    by_cases e : sm k (v.best a) ≤ sm (v.proxy j) v.D
    · rw [if_pos e];exact if_pos (same.mpr e)
    · rw [if_neg e];exact if_neg (mt same.mp e)

noncomputable def index := v.select ((range v.n).takeWhile v.small) ((range v.n).dropWhile v.small)
noncomputable def winner := v.l[v.index]?.getD 0

theorem eWin : E (fun f => Ledger.win (v.projected f) = v.index) := by
  apply ((v.eParts (range v.n)).both (v.eSelect ((range v.n).takeWhile v.small)
    ((range v.n).dropWhile v.small))).imp
  intro f h
  change Budget.choose v.n v.d (f v.D) (v.rows f (range v.n)) = _
  rw [Budget.choose,h.1.1,h.1.2]
  exact h.2

#print axioms eWin
end Exact.Input
