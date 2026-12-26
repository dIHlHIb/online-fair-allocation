import Invariant
namespace Online
open Families List Dyadic Budget

theorem initial (n : Nat) (hn : 2 ≤ n) :
    Safe n 3 1 (reserve n 3) 0 (fun _ => 0) (range n) := by
  let C := reserve n 3
  let z : Nat → Nat := fun _ => 0
  let f := weight n 3 1 C z
  let U := unitW 1 C
  have light (a) (ha : a ∈ sets (range n)) : 2^(n+2)*f a ≤ U := by
    obtain ⟨ne,sub⟩ := (allSub _ _).mp ha
    have size : a.length ≤ n := by simpa using sub.length_le
    have h1 : 1 ≤ a.length := by cases a <;> simp at *
    have h2 : 1 ≤ tax n a.length := Nat.le_trans
      (by simp [tax];omega : 1 ≤ tax n 1) (taxMono n h1)
    have hh := (twice hn (by decide : 3 ≤ 3))
    have low := Nat.mul_le_mul_left (1*R n 3) h2
    have hi := exactLog (Nat.le_refl C : reserve n 3 ≤ C) 1 z size
    have zero : mass z a = 0 := Nat.eq_zero_of_le_zero (by simpa using bound (x:=z) (l:=a) (k:=0) (by intros;exact Nat.le_refl _))
    rw [zero,Nat.mul_zero,Nat.add_zero,Nat.one_mul,fee] at hi
    change 2^(n+2)*w 1 (logW n 3 1 C z a) ≤ w 1 (1*C)
    rw [Nat.mul_comm,← shift _ _ _ (by decide)]
    apply mono (by decide)
    rw [Nat.mul_one,Nat.one_mul] at low
    simp only [Nat.one_mul] at hi ⊢
    omega
  have small (b : List (List Nat)) (h : ∀ a ∈ b, a ∈ sets (range n)) :
      2^(n+2)*mass f b ≤ b.length*U := by
    induction b with
    | nil => simp [mass]
    | cons a b ih =>
      rw [mass,Nat.mul_add,length_cons,Nat.succ_mul,Nat.add_comm _ U]
      exact Nat.add_le_add (light a (h a (by simp))) (ih (fun i hi => h i (by simp [hi])))
  let b := sets (range n)
  have cnt : b.length + 1 = 2^n := by simpa [b] using Families.count (range n)
  have bnd := Nat.le_trans (small b (by simp [b])) (Nat.mul_le_mul_right U (show b.length ≤ 2^n by omega))
  rw [Nat.pow_add,Nat.mul_assoc] at bnd
  have := Nat.le_of_mul_le_mul_left bnd (Nat.pow_pos (by decide : 0 < 2))
  change 4*(0+1)*(weight n 3 1 C z [] + mass f b) + U ≤ 6*(0+1)*U
  rw [constant]
  change 4*(0+1)*(U + mass f b) + U ≤ 6*(0+1)*U
  omega

/-- Exact comparison used by sorting, with the original index second. -/
def precedes (x : Nat → Nat) (i j : Nat) : Bool :=
  decide (x j < x i ∨ (x j = x i ∧ i ≤ j))

def order (n : Nat) (x : Nat → Nat) := (range n).mergeSort (precedes x)

theorem sorting (n : Nat) (x : Nat → Nat) :
    (order n x).Perm (range n) ∧
    (order n x).Pairwise (fun i j => x j ≤ x i ∧ (x i = x j → i ≤ j)) := by
  refine ⟨mergeSort_perm _ _,?_⟩
  have h : (order n x).Pairwise (fun i j => precedes x i j = true) :=
    sorted_mergeSort (le:=precedes x)
      (by intro i j k; simp [precedes];omega)
      (by intro i j; simp [precedes];omega) _
  exact h.imp (by intro i j e; simp [precedes] at e;omega)

#print axioms initial
#print axioms sorting
end Online
