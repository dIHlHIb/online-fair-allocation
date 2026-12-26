import RealAccounts

namespace Exact
open Scalar List Budget
open scoped Classical
variable {F : Type} [Scalar F]

/-- Descending scores, ascending original index within each tie. -/
noncomputable def before (x : Nat → F) (i j : Nat) :=
  decide (x j < x i ∨ (x j = x i ∧ i ≤ j))

noncomputable def order (n : Nat) (x : Nat → F) := (range n).mergeSort (before x)

theorem sorted (n : Nat) (x : Nat → F) :
    (order n x).Perm (range n) ∧
    (order n x).Pairwise (fun i j => x j ≤ x i ∧ (x j = x i → i ≤ j)) := by
  have eq (i j) : before x i j = true ↔ x j ≤ x i ∧ (x j = x i → i ≤ j) := by
    simp only [before,decide_eq_true_eq,less]
    constructor
    · rintro (⟨h,k⟩|⟨h,k⟩)
      · exact ⟨h,fun t => False.elim (k t)⟩
      · exact ⟨eqLe h,fun _ => k⟩
    · rintro ⟨h,k⟩
      by_cases e : x j = x i
      · exact .inr ⟨e,k e⟩
      · exact .inl ⟨h,e⟩
  refine ⟨mergeSort_perm _ _,?_⟩
  have tr (i j k) (a : before x i j) (b : before x j k) : before x i k := by
    rw [eq] at a b ⊢
    refine ⟨chain b.1 a.1,?_⟩
    intro e
    have p : x j = x i := anti a.1 (by rw [← e];exact b.1)
    exact Nat.le_trans (a.2 p) (b.2 (e.trans p.symm))
  have all (i j) : before x i j || before x j i := by
    rw [Bool.or_eq_true,eq,eq]
    by_cases h : x j = x i
    · rcases Nat.le_total i j with l|l
      · exact .inl ⟨eqLe h,fun _ => l⟩
      · exact .inr ⟨eqLe h.symm,fun _ => l⟩
    · rcases total (x j) (x i) with l|l
      · exact .inl ⟨l,fun e => False.elim (h e)⟩
      · exact .inr ⟨l,fun e => False.elim (h e.symm)⟩
  exact (sorted_mergeSort (le:=before x) tr all (range n)).imp (fun h => (eq _ _).mp h)

def prod (g : Nat → F) : List Nat → F
  | [] => 1
  | i::l => g i*prod g l

theorem prodPos {g : Nat → F} (p : ∀ i, 0 < g i) (l : List Nat) : 0 < prod g l := by
  induction l with
  | nil => exact pos1
  | cons i l ih => exact positive (p i) ih

theorem prodErase (g : Nat → F) {i : Nat} {l : List Nat} (h : i ∈ l) :
    g i*prod g (l.erase i) = prod g l := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases e : j = i
    · subst j; simp only [erase_cons_head,prod]
    have u := ih ((mem_cons.mp h).resolve_left (Ne.symm e))
    rw [erase_cons_tail (by simpa using e),prod,prod,← u]
    ac_rfl

abbrev Item (F : Type) [Scalar F] := Nat → {x : F // 0 ≤ x}

/-- x stores post-round score numerators. D is their common unit. -/
structure State (F : Type) [Scalar F] where
  s : Nat
  d : Nat
  C : Nat
  D : F
  a : Nat → Totals F
  x : Nat → F
  pos : 0 < D

def start (n : Nat) : State F :=
  ⟨0,3,Online.reserve n 3,1,fun _ => ⟨0,0,0,0⟩,fun _ => 0,pos1⟩

variable (n d : Nat) (z : State F) (v : Item F)

noncomputable def divisor (i : Nat) := den (larger (z.a i).H (v i).val)
noncomputable def factor := prod (divisor z v) (range n)
noncomputable def unitAt (i : Nat) := prod (divisor z v) ((range n).erase i) * z.D

theorem factorPos : 0 < factor n z v := prodPos (fun _ => denPos _) _
theorem unitPos (i : Nat) : 0 < unitAt n z v i :=
  positive (prodPos (fun _ => denPos _) _) z.pos

theorem common {i : Nat} (hi : i ∈ range n) :
    divisor z v i * unitAt n z v i = factor n z v * z.D := by
  rw [unitAt,← times,prodErase _ hi];rfl

noncomputable def current (i : Nat) := unitAt n z v i * raw (R n d) (z.a i)
noncomputable def offer (i : Nat) := unitAt n z v i * (v i).val

noncomputable def input : Input F where
  n := n
  d := d
  C := z.C + Online.reserve n d
  D := factor n z v * z.D
  x := current n d z v
  t := offer n z v
  l := order n (current n d z v)
  pos := positive (factorPos _ _ _) z.pos
  scores i := mulNonneg (weak (unitPos _ _ _ i)) (diffNN _ _)
  bids i := mulNonneg (weak (unitPos _ _ _ i)) (v i).property

theorem bidBound {i} (hi : i ∈ range n) :
    offer n z v i ≤ factor n z v * z.D := by
  rw [← common n z v hi,swapMul (divisor _ _ _)]
  exact mulL (unitPos _ _ _ _) (chain (highRight _ _) (denGe _))

variable [Arch F]
noncomputable def move : Nat × State F :=
  let r := input n d z v
  let w := r.winner
  let a := fun i => next (z.a i) (v i).val (i = w)
  (w,⟨z.s+1,d,r.C,r.D,a,fun i => unitAt n z v i * raw (R n d) (a i),r.pos⟩)

noncomputable def play (n : Nat) (hn : 2 ≤ n) (z : State F) (v : Item F) :=
  move n (Online.digit n hn (z.s+1)) z v

noncomputable def run (n : Nat) (hn : 2 ≤ n) (stream : List (Item F)) :=
  stream.foldl (fun s v => (play n hn s v).2) (start n)

#print axioms sorted
#print axioms common
end Exact
