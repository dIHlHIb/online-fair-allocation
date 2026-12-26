import Projection

namespace Exact
open Scalar List
variable {F : Type} [Scalar F] {x y z : F}

/-- Truncated difference on the nonnegative cone. -/
noncomputable def diff (x y : F) : F := by
  classical
  exact if y ≤ x then x + -y else 0

theorem dZero (h : x ≤ y) : diff x y = 0 := by
  unfold diff
  split
  · rename_i p
    rw [anti h p,cancel]
  · rfl

theorem diffAdd (h : y ≤ x) : diff x y + y = x := by
  unfold diff;rw [if_pos h,addCancel]

theorem diffNN (x y : F) : 0 ≤ diff x y := by
  rcases total x y with h|h
  · rw [dZero h];exact self _
  · apply dropR (z:=y)
    rw [zeroAdd,diffAdd h];exact h

theorem dLe (p : 0 ≤ z) : diff x y ≤ z ↔ x ≤ z + y := by
  rcases total x y with h|h
  · rw [dZero h]
    exact ⟨fun _ => chain h (by simpa only [zeroAdd] using addR y p),fun _ => p⟩
  · exact ⟨fun a => by simpa only [diffAdd h] using addR y a,
      fun a => dropR (z:=y) (by rw [diffAdd h];exact a)⟩

theorem selfDiff (x y : F) : x ≤ diff x y + y := (dLe (diffNN _ _)).mp (self _)

theorem scaleDiff (p : 0 < z) (x y : F) : z*diff x y = diff (z*x) (z*y) := by
  rcases total x y with h|h
  · rw [dZero h,dZero (mulL p h),mulZero]
  · unfold diff;rw [if_pos h,if_pos (mulL p h),distribute,mulNeg]

/-- E P means P holds for every map preserving some finite list
of positivity and addition tests. -/
def E (P : (F → Nat) → Prop) := ∃ l, ∀ f, Accurate l f → P f

variable {P Q : (F → Nat) → Prop}
theorem E.use [Arch F] (h : E P) : ∃ f, P f := by
  obtain ⟨l,a⟩ := h
  obtain ⟨f,e⟩ := projection l
  exact ⟨f,a _ e⟩

theorem E.imp (h : E P) (a : ∀ f, P f → Q f) : E Q := by
  obtain ⟨l,b⟩ := h
  exact ⟨l,fun f e => a f (b f e)⟩

theorem Accurate.sub {a b : List F} {f} (h : Accurate b f) (sub : a ⊆ b) :
    Accurate a f :=
  ⟨h.zero,fun _ k => h.pos _ (sub k),fun _ k _ l => h.add _ (sub k) _ (sub l)⟩

theorem E.both (h : E P) (g : E Q) : E (fun f => P f ∧ Q f) := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,q⟩ := g
  exact ⟨a++b,fun f e => ⟨p f (e.sub (fun _ u => mem_append.mpr (.inl u))),
    q f (e.sub (fun _ u => mem_append.mpr (.inr u)))⟩⟩

theorem fixed (h : ∀ f, P f) : E P := ⟨[],fun f _ => h f⟩

theorem throughout {X : Type} (l : List X) {R : X → (F → Nat) → Prop}
    (h : ∀ x ∈ l, E (R x)) : E (fun f => ∀ x ∈ l, R x f) := by
  induction l with
  | nil => exact fixed (by simp)
  | cons x l ih =>
    have t := ih (fun y hy => h _ (by simp [hy]))
    exact ((h x (by simp)).both t).imp (by
      intro f u y hy
      rcases mem_cons.mp hy with rfl|hy
      · exact u.1
      · exact u.2 y hy)

theorem E.expand (h : E P) (p : 0 < z) : E (fun f => P (fun x => f (z*x))) := by
  obtain ⟨l,a⟩ := h
  refine ⟨l.map (z*·),?_⟩
  intro f hf
  apply a
  constructor
  · rw [mulZero,hf.zero]
  · intro x hx q
    exact hf.pos _ (mem_map.mpr ⟨_,hx,rfl⟩) (positive p q)
  · intro x hx y hy u v
    rw [distribute]
    exact hf.add _ (mem_map.mpr ⟨_,hx,rfl⟩) _ (mem_map.mpr ⟨_,hy,rfl⟩)
      (mulNonneg (weak p) u) (mulNonneg (weak p) v)

theorem eZero : E (fun f : F → Nat => f 0 = 0) := ⟨[],fun _ h => h.zero⟩
theorem ePos (p : 0 < x) : E (fun f => 0 < f x) :=
  ⟨[x],fun _ h => h.pos x (by simp) p⟩
theorem eAdd (p : 0 ≤ x) (q : 0 ≤ y) : E (fun f => f (x+y) = f x + f y) :=
  ⟨[x,y],fun _ h => h.add _ (by simp) _ (by simp) p q⟩

theorem eSm (n : Nat) (p : 0 ≤ x) : E (fun f => f (sm n x) = n * f x) := by
  induction n with
  | zero => simpa only [sm,Nat.zero_mul] using (eZero (F:=F))
  | succ n ih =>
    apply (ih.both (eAdd (smNN n p) p)).imp
    intro f h
    rw [sm,h.2,h.1,Nat.succ_mul]

theorem eLt (p : 0 ≤ x) (h : x < y) : E (fun f => f x < f y) := by
  have a := diffPos h
  apply ((ePos a).both (eAdd (weak a) p)).imp
  intro f u
  rw [addCancel] at u
  omega

theorem eLe (p : 0 ≤ x) (h : x ≤ y) : E (fun f => f x ≤ f y) := by
  by_cases eq : x = y
  · subst x;exact fixed (fun _ => Nat.le_refl _)
  exact (eLt p (less.mpr ⟨h,eq⟩)).imp (fun _ a => Nat.le_of_lt a)

theorem eCmp (p : 0 ≤ x) (q : 0 ≤ y) : E (fun f => (f x ≤ f y ↔ x ≤ y)) := by
  by_cases h : x ≤ y
  · exact (eLe p h).imp (fun _ a => iff_of_true a h)
  · exact (eLt q (flip h)).imp (fun _ a => iff_of_false (Nat.not_le_of_lt a) h)

theorem eDiff (p : 0 ≤ x) (q : 0 ≤ y) : E (fun f => f (diff x y) = f x - f y) := by
  rcases total x y with h|h
  · apply ((eLe p h).both eZero).imp
    intro f u;rw [dZero h,u.2,Nat.sub_eq_zero_of_le u.1]
  · apply (eAdd (diffNN x y) q).imp
    intro f u
    rw [diffAdd h] at u;omega

theorem eFloor [Arch F] (p : 0 < x) (q : 0 ≤ y) :
    E (fun f => f y / f x = fl x y) := by
  let k := fl x y
  have b := spec p q
  apply (((eSm k (weak p)).both (eSm (k+1) (weak p))).both
    (((eLe (smNN _ (weak p)) b.1).both (eLt q b.2)).both (ePos p))).imp
  intro f h
  obtain ⟨⟨a,c⟩,⟨d,e⟩,u⟩ := h
  unfold k at a c
  rw [a] at d
  rw [c] at e
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul u).mpr e))
    ((Nat.le_div_iff_mul_le u).mpr d)

#print axioms eFloor
end Exact
