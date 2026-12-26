import Budget
import Dyadic

namespace Ledger
open Budget Dyadic

/-- Positions start at zero. a j is D times the shifted binary
logarithm on the prefix ending at j. t j is D times the bid. -/
structure Data where
  n : Nat
  d : Nat
  D : Nat
  a : Nat → Nat
  t : Nat → Nat

def acc (t : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => acc t k + t k

variable (v : Data)

def Data.base (j : Nat) := v.D * 2^(v.a j / v.D)
def Data.top : List Nat → Nat
  | [] => 0
  | j::l => max (v.base j) (Data.top l)

def Data.raw (j : Nat) := v.a j + v.d * acc v.t (j+1)
/-- Stop charging after n+1 units. This also pays for clipping
when a high winner's old score is at least n+1. -/
def Data.chargeAt (r : Nat) := min (R v.n v.d * v.t r) ((v.n+1)*v.D)
def Data.cut (r : Nat) := v.d * v.chargeAt r
def Data.net (r j : Nat) :=
  if j < r then v.raw j else v.raw j - v.cut r

def row (r j : Nat) : Line :=
  ⟨v.t j, w v.D (v.a j), v.top ((List.range v.n).drop j),
    w v.D (v.raw j), w v.D (v.net r j)⟩

def book (r : Nat) := (List.range v.n).map (row v r)
def win := choose v.n v.d v.D (book v 0)

theorem independent (r : Nat) : choose v.n v.d v.D (book v r) = win v := by
  have prod (l : List Nat) :
      peak product (l.map (row v r)) = peak product (l.map (row v 0)) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.map_cons,peak,ih]; rfl
  have fst (l : List Nat) :
      firstMax (l.map (row v r)) = firstMax (l.map (row v 0)) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.map_cons, firstMax, prod, ih]; rfl
  have sel (a b : List Nat) :
      select v.n v.d v.D (a.map (row v r)) (b.map (row v r)) =
      select v.n v.d v.D (a.map (row v 0)) (b.map (row v 0)) := by
    cases b <;> simp only [List.map_nil,List.map_cons,select,prod,fst,List.length_map]
    rfl
  unfold win choose book
  rw [List.takeWhile_map,List.dropWhile_map,List.takeWhile_map,List.dropWhile_map]
  exact sel _ _

theorem valid (hn : 2 ≤ v.n) : win v < v.n := by
  have h : (book v 0).length = v.n := by simp [book]
  have e := validChoice v.n v.d v.D (book v 0) (by intro e; rw [e] at h; simp at h; omega)
  rwa [h] at e

theorem atRow {r : Nat} {a b : List Line} {i : Line} (eq : book v r = a ++ i::b) :
    a.length < v.n ∧ i = row v r a.length := by
  have h := congrArg List.length eq
  simp [book] at h
  have lt : a.length < v.n := by omega
  have get := congrArg (fun l => l[a.length]?) eq
  simp [book,List.getElem?_append_right,lt,List.getElem?_range] at get
  exact ⟨lt,get.symm⟩

theorem suffix (p : 0 < v.D) {r : Nat} {a b : List Line} {i : Line}
    (eq : book v r = a ++ i::b) :
    i.z ≤ sum Line.p (i::b) ∧ sum Line.p (i::b) ≤ 2*v.n*i.z := by
  have bound (l : List Nat) :
      v.top l ≤ sum Line.p (l.map (row v r)) ∧
      sum Line.p (l.map (row v r)) ≤ 2*l.length*v.top l := by
    induction l with
    | nil => simp [Data.top,sum]
    | cons j l ih =>
      have sm := Nat.mod_lt (v.a j) p
      have x := Nat.mul_le_mul_right (2^(v.a j / v.D)) (Nat.le_add_right v.D (v.a j%v.D))
      have y := Nat.mul_le_mul_right (2^(v.a j / v.D)) (show v.D + v.a j%v.D ≤ 2*v.D by omega)
      rw [Nat.mul_assoc] at y
      have u : v.base j ≤ v.top (j::l) := Nat.le_max_left _ _
      have g : v.top l ≤ v.top (j::l) := Nat.le_max_right _ _
      have z := Nat.mul_le_mul_left (2*l.length) g
      change v.base j ≤ w v.D (v.a j) at x
      change w v.D (v.a j) ≤ 2*v.base j at y
      simp only [List.map_cons,sum,List.length_cons,Nat.mul_succ,Nat.add_mul]
      change v.top (j::l) ≤ w v.D (v.a j) + _ ∧ w v.D (v.a j) + _ ≤ _
      constructor
      · rw [Data.top]; omega
      · omega
  let l := (List.range v.n).drop a.length
  have drop : l.map (row v r) = i::b := by
    change (List.drop a.length (List.range v.n)).map _ = _
    rw [List.map_drop,show (List.range v.n).map (row v r) = _ from eq]
    simp
  have z : i.z = v.top l := by rw [(atRow v eq).2]; rfl
  rw [z,← drop]
  have len : l.length ≤ v.n := by simp [l]
  exact ⟨(bound l).1,Nat.le_trans (bound l).2
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ len))⟩

theorem accBound {k c q : Nat} (h : ∀ j, j < k → c*v.t j ≤ q) :
    c*acc v.t k ≤ k*q := by
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [acc,Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj => h j (by omega))) (h k (by omega))

theorem total (t : ∀ j, j < v.n → v.t j ≤ v.D) {j} (hj : j < v.n) :
    acc v.t (j+1) ≤ v.n*v.D := by
  have e := accBound v (k:=j+1) (c:=1) (q:=v.D) (fun i hi => by simpa using t i (by omega))
  rw [Nat.one_mul] at e
  exact Nat.le_trans e (Nat.mul_le_mul_right _ hj)

#print axioms independent
#print axioms suffix
end Ledger
