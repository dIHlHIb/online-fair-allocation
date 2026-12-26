import Dilation
namespace Exact
open Scalar List

def Unbounded (P : Nat → Prop) := ∀ k, ∃ i, k ≤ i ∧ P i

theorem thin {P : Nat → Prop} (h : Unbounded P) (f : Nat → Nat) (d : Nat)
    (b : ∀ i, P i → f i < d) :
    ∃ c, Unbounded (fun i => P i ∧ f i = c) := by
  induction d generalizing P with
  | zero =>
    obtain ⟨i,_,hi⟩ := h 0
    have := b i hi;omega
  | succ d ih =>
    by_cases e : Unbounded (fun i => P i ∧ f i = d)
    · exact ⟨_,e⟩
    obtain ⟨k,off⟩ := Classical.not_forall.mp e
    have tail : Unbounded (fun i => k ≤ i ∧ P i) := by
      intro j
      obtain ⟨i,hk,p⟩ := h (k+j)
      exact ⟨i,by omega,by omega,p⟩
    obtain ⟨c,rep⟩ := ih tail (by
      intro i hi
      have := b i hi.2
      have u : f i ≠ d := fun eq => off ⟨i,hi.1,hi.2,eq⟩
      omega)
    refine ⟨c,?_⟩
    intro j
    obtain ⟨i,hk,⟨_,p⟩,eq⟩ := rep j
    exact ⟨i,hk,p,eq⟩

variable {F : Type} [Scalar F] [Arch F] {x y : F}

noncomputable def tick (n : Nat) (x : F) := fl 1 (sm n x)
noncomputable def color (n : Nat) (x : F) := tick n (sm 4 x) % 4
noncomputable def project (a b : Nat) (x : F) := tick b x - tick a x

theorem repeated (l : List F) :
    ∃ P, Unbounded P ∧ ∀ a b, P a → P b → ∀ x ∈ l, color a x = color b x := by
  induction l with
  | nil => exact ⟨fun _ => True,fun i => ⟨i,Nat.le_refl _,trivial⟩,by simp⟩
  | cons x l ih =>
    obtain ⟨P,h,same⟩ := ih
    obtain ⟨c,rep⟩ := thin h (fun i => color i x) 4 (fun _ _ => Nat.mod_lt _ (by decide))
    refine ⟨_,rep,?_⟩
    intro i j u v y hy
    rcases mem_cons.mp hy with rfl|hy
    · exact u.2.trans v.2.symm
    · exact same i j u.1 v.1 _ hy

theorem tickMono {i j : Nat} (e : i ≤ j) (p : 0 ≤ x) : tick i x ≤ tick j x := by
  have a := lelt (chain (spec pos1 (smNN i p)).1 (smMono p e)) (spec pos1 (smNN j p)).2
  exact Nat.le_of_lt_succ (byOrder (weak pos1) a)

theorem ticks (n : Nat) (p : 0 ≤ x) : tick n (sm 4 x) = 4*tick n x + color n x := by
  have eq : tick n (sm 4 x) / 4 = tick n x := by
    unfold tick
    rw [smSwap];exact quarters (smNN _ p)
  unfold color
  omega

theorem aggregate (n : Nat) (p : 0 ≤ x) (q : 0 ≤ y) :
    tick n (sm 4 x) + tick n (sm 4 y) ≤ tick n (sm 4 (x+y)) ∧
    tick n (sm 4 (x+y)) ≤ tick n (sm 4 x) + tick n (sm 4 y) + 1 := by
  unfold tick
  rw [smPlus,smPlus]
  exact carry (smNN _ (smNN _ p)) (smNN _ (smNN _ q))

theorem additive {i j : Nat} (e : i ≤ j) (p : 0 ≤ x) (q : 0 ≤ y)
    (a : color i x = color j x) (b : color i y = color j y)
    (c : color i (x+y) = color j (x+y)) :
    project i j (x+y) = project i j x + project i j y := by
  have l := aggregate i p q
  have r := aggregate j p q
  rw [ticks _ p,ticks _ q,ticks _ (plusNN p q)] at l r
  have := tickMono e p
  have := tickMono e q
  unfold project
  omega

theorem separation (l : List F) :
    ∃ k, ∀ x ∈ l, 0 < x → (1 : F) < sm k x := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨k,h⟩ := ih
    by_cases p : 0 < x
    · obtain ⟨n,e⟩ := Arch.above x 1 p
      refine ⟨k+n,?_⟩
      intro y hy q
      rcases mem_cons.mp hy with rfl|h'
      · exact ltle e (smMono (weak q) (by omega))
      · exact ltle (h y h' q) (smMono (weak q) (by omega))
    · exact ⟨k,fun y hy q => h _ ((mem_cons.mp hy).resolve_left (by intro g;subst y;contradiction)) q⟩

theorem spaced {i j k : Nat} (e : i+k ≤ j) (p : 0 < x) (h : (1 : F) < sm k x) :
    0 < project i j x := by
  have a := (spec pos1 (smNN i (weak p))).1
  have b := (spec pos1 (smNN j (weak p))).2
  have u := ltle (lelt (addR _ a) (addLtL _ h))
    (show sm i x+sm k x ≤ sm j x by rw [← smAdd];exact smMono (weak p) e)
  have v : sm (tick i x + 1) (1 : F) < sm (tick j x + 1) 1 := by
    rw [sm]; exact ltlt u b
  have := byOrder (weak pos1) v
  unfold project; omega

/-- Finite requests for positive signs and exact sums. -/
structure Accurate (l : List F) (f : F → Nat) : Prop where
  zero : f 0 = 0
  pos : ∀ x ∈ l, 0 < x → 0 < f x
  add : ∀ x ∈ l, ∀ y ∈ l, 0 ≤ x → 0 ≤ y → f (x+y) = f x + f y

theorem projection (l : List F) : ∃ f, Accurate l f := by
  obtain ⟨P,ub,colors⟩ := repeated (l ++ l.flatMap (fun x => l.map (fun y => x+y)))
  obtain ⟨k,h⟩ := separation l
  obtain ⟨i,_,hi⟩ := ub 0
  obtain ⟨j,le,hj⟩ := ub (i+k)
  have eq := colors i j hi hj
  refine ⟨project i j,?_,fun x hx p => spaced le p (h x hx p),?_⟩
  · simp [project,tick,smZero]
  · intro x hx y hy p q
    exact additive (by omega) p q (eq _ (mem_append.mpr (.inl hx))) (eq _ (mem_append.mpr (.inl hy)))
      (eq _ (mem_append.mpr (.inr (mem_flatMap.mpr ⟨x,hx,mem_map.mpr ⟨y,hy,rfl⟩⟩))))

#print axioms projection
end Exact
