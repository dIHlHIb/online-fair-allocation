import RateBounds

namespace Exact
open Scalar List
variable {F : Type} [Scalar F] {n : Nat} {S : Type}

/-- A deterministic state machine. Initial memory may depend on m. -/
abbrev Rule (F : Type) [Scalar F] (n : Nat) (S : Type) :=
  S → Item F → Fin n × S

structure History (F : Type) (n : Nat) (S : Type) where
  memory : S
  val : Fin n → Totals F

noncomputable def feed (A : Rule F n S) (z : History F n S) (v : Item F) : History F n S :=
  let o := A z.memory v
  ⟨o.2,fun i => next (z.val i) (v i.val).val (o.1 = i)⟩

noncomputable def record (A : Rule F n S) (s : S) (l : List (Item F)) :=
  l.foldl (feed A) ⟨s,fun _ => ⟨0,0,0,0⟩⟩

def embed (r : Converse.Row n) : Item F := fun i =>
  if h : i < n then ⟨sm (r ⟨i,h⟩) 1,smNN _ (weak pos1)⟩ else ⟨0,self _⟩

def restrict (A : Rule F n S) : Converse.Rule n S := fun s r => A s (embed r)

def agrees (z : History F n S) (y : Converse.State n S) :=
  z.memory = y.memory ∧ ∀ i,
    (z.val i).V = sm (y.val i).V 1 ∧
    (z.val i).B = sm (y.val i).B 1 ∧
    (z.val i).U = sm (y.val i).U 1

theorem highSm (a b : Nat) :
    larger (sm a (1 : F)) (sm b 1) = sm (max a b) 1 := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.max_eq_right h]
    exact anti (highLe (smMono (weak pos1) h) (self _)) (highRight _ _)
  · rw [Nat.max_eq_left h]
    exact anti (highLe (self _) (smMono (weak pos1) h)) (highLeft _ _)

theorem feedAgrees (A : Rule F n S) (z : History F n S) (y : Converse.State n S)
    (h : agrees z y) (r : Converse.Row n) :
    agrees (feed A z (embed r)) (Converse.step (restrict A) y r) := by
  obtain ⟨mem,eq⟩ := h
  constructor
  · simp only [feed,Converse.step,restrict,mem]
  intro i
  have e : ((embed r : Item F) i.val).val = sm (r i) 1 := by simp [embed,i.isLt]
  obtain ⟨a,b,c⟩ := eq i
  simp only [feed,Converse.step,restrict,mem,next,e,Converse.award,a,b,c]
  split <;> simp only [smAdd,highSm,and_self]

theorem simulate (A : Rule F n S) (s : S) (l : List (Converse.Row n)) :
    agrees (record A s (l.map embed))
      (Converse.run (restrict A) (Converse.initial n s) l) := by
  suffices h : ∀ z y, agrees z y →
      agrees ((l.map embed).foldl (feed A) z) (Converse.run (restrict A) y l) by
    exact h _ _ ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  induction l with
  | nil => exact fun _ _ a => a
  | cons x xs ih =>
    intro z y h
    exact ih _ _ (feedAgrees A z y h x)

theorem smStrict {a b : Nat} (h : a < b) : sm a (1 : F) < sm b 1 :=
  ltle (grow (sm a 1) pos1) (smMono (weak pos1) (show a+1 ≤ b from h))

/-- Proposition 3 with the same scalar domain as the lower bound. -/
theorem failure (A : Rule F n S) (s : S) {m q : Nat}
    (hn : 2 ≤ n) (hq : n ≤ q) (hm : Converse.N q ≤ m) :
    ∃ l : List (Item F), l.length = m ∧ ∃ i : Fin n,
      let b := (record A s l).val i
      sm q (b.B+b.U) < b.V := by
  obtain ⟨l,len,i,bad⟩ := Converse.converse (restrict A) q hn hq m hm s
  refine ⟨l.map embed,by simp [len],i,?_⟩
  obtain ⟨v,b,u⟩ := (simulate A s l).2 i
  dsimp only
  rw [v,b,u,← smAdd,← smTimes]
  exact smStrict bad

#print axioms simulate
#print axioms failure
end Exact
