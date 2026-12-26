import Std
namespace Families
open List

variable {I : Type}

def mass (x : I → Nat) : List I → Nat
  | [] => 0
  | i::l => x i + mass x l

theorem join (x : I → Nat) (a b : List I) :
    mass x (a++b) = mass x a + mass x b := by
  induction a with
  | nil => simp [mass]
  | cons _ _ ih => simp [mass,ih,Nat.add_assoc]

theorem mapped {J : Type} (x : I → Nat) (f : J → I) (l : List J) :
    mass x (l.map f) = mass (fun j => x (f j)) l := by
  induction l <;> simp_all [mass]

theorem ordered {x y : I → Nat} {l : List I} (h : ∀ i ∈ l, x i ≤ y i) :
    mass x l ≤ mass y l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih => exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h _ (by simp [hj])))

theorem bound {x : I → Nat} {l : List I} {k} (h : ∀ i ∈ l, x i ≤ k) :
    mass x l ≤ l.length*k := by
  induction l with
  | nil => simp [mass]
  | cons i l ih =>
    rw [mass,length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun j hj => h _ (by simp [hj]))) (h i (by simp))

theorem one {i : I} {l : List I} (h : i ∈ l) (x : I → Nat) : x i ≤ mass x l := by
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp h
  rw [join,mass]; omega

theorem perm (x : I → Nat) {a b : List I} (h : a.Perm b) : mass x a = mass x b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [mass,mass,ih]
  | swap => simp only [mass]; omega
  | trans _ _ ih ig => exact ih.trans ig

/-- Nonempty subsets in the current order. -/
def sets : List I → List (List I)
  | [] => []
  | i::l => [i] :: ((sets l).map (i::·) ++ sets l)

def family (l : List I) := [] :: sets l

theorem count (l : List I) : (sets l).length+1 = 2^l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [sets,length_cons,length_append,length_map,Nat.pow_succ]
    omega

theorem allSub (l : List I) :
    ∀ s, s ∈ sets l ↔ s ≠ [] ∧ s <+ l := by
  induction l with
  | nil => simp [sets]
  | cons i l ih =>
    intro s
    cases s with
    | nil => simp [sets,ih]
    | cons j k =>
      cases k with
      | nil =>
               simp [sets,ih,sublist_cons_iff,or_comm]
               constructor
               · rintro (h|h)
                 · exact .inr ⟨[],⟨h,rfl⟩,nil_sublist l⟩
                 · exact .inl h
               · rintro (h|⟨r,⟨h,_⟩,_⟩)
                 · exact .inr h
                 · exact .inl h
      | cons u t =>
        simp [sets,ih,sublist_cons_iff,or_comm,eq_comm,and_comm]
        constructor
        · rintro (h|⟨a,⟨e,rfl⟩,h,_⟩)
          · exact .inr h
          · exact .inl ⟨e,h⟩
        · rintro (⟨e,h⟩|h)
          · exact .inr ⟨_,⟨e,rfl⟩,h,by simp⟩
          · exact .inl h

theorem member {s l : List I} (h : s <+ l) : s ∈ family l := by
  by_cases e : s = []
  · simp [family,e]
  · exact mem_cons_of_mem _ ((allSub l s).mpr ⟨e,h⟩)

theorem totalPerm {a b : List I} (h : a.Perm b) (f : List I → Nat)
    (e : ∀ s t, Perm s t → f s = f t) :
    mass f (family a) = mass f (family b) := by
  have split (i : I) (l : List I) (g : List I → Nat) :
      mass g (family (i::l)) =
      mass (fun s => g (i::s)) (family l) + mass g (family l) := by
    simp only [family,sets,mass,join,mapped]; omega
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [split,split,ih f e,ih _ (fun s t p => e _ _ (p.cons i))]
  | swap i j l =>
    have eq : (fun s => f (j::i::s)) = (fun s => f (i::j::s)) := by
      funext s; exact e _ _ (.swap i j s)
    simp only [split,eq]; omega
  | trans _ _ ih ig => exact (ih f e).trans (ig f e)

def paths (l : List I) := (range l.length).map (fun j => l.take (j+1))

/-- Either omit the head and take something later, or include it and
make a nonprefix choice in the tail. -/
def rest : List I → List (List I)
  | [] => []
  | i::l => (rest l).map (i::·) ++ sets l

theorem splitSets (l : List I) (f : List I → Nat) :
    mass f (sets l) = mass f (paths l) + mass f (rest l) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have eq : paths (i::l) = [i] :: (paths l).map (i::·) := by
      simp [paths,range_succ_eq_map,Function.comp_def]
    rw [eq,sets,rest,mass,join,mapped,mass,mapped,join,mapped,ih]; omega

theorem size (l : List I) : (paths l).length + (rest l).length + 1 = 2^l.length := by
  have units (k : List (List I)) : mass (fun _ => 1) k = k.length := by
    induction k <;> simp_all [mass,Nat.add_comm]
  have e := splitSets l (fun _ => 1)
  simp only [units] at e
  rw [← e,count]

theorem skipped (x : I → Nat) {l : List I}
    (sorted : l.Pairwise (fun i j => x j ≤ x i)) {s} (h : s ∈ rest l) :
    s <+ l ∧ ∃ i ∈ s, ∃ a, a <+ l ∧ a.length = s.length+1 ∧
      mass x s + x i ≤ mass x a := by
  induction l generalizing s with
  | nil => contradiction
  | cons j l ih =>
    rw [rest,mem_append] at h
    rcases h with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_map.mp h
      obtain ⟨sub,i,hi,a,ha,len,le⟩ := ih sorted.of_cons hk
      refine ⟨sub.cons₂ _,i,by simp [hi],j::a,ha.cons₂ _,by simp [len],?_⟩
      rw [mass,mass];omega
    · obtain ⟨ne,sub⟩ := (allSub l s).mp h
      cases s with
      | nil => contradiction
      | cons i k =>
        have le := rel_of_pairwise_cons sorted (sub.subset (show i ∈ i::k by simp))
        refine ⟨sub.cons _,i,by simp,j::i::k,sub.cons₂ _,rfl,?_⟩
        simp only [mass];omega

theorem remove {s : List I} {i : I} (h : i ∈ s) (x : I → Nat) :
    ∃ a, a <+ s ∧ s.length = a.length+1 ∧ mass x s = mass x a + x i := by
  obtain ⟨l,k,rfl⟩ := mem_iff_append.mp h
  refine ⟨l++k, (sublist_cons_self i k).append_left _,by simp;omega,?_⟩
  rw [join,join,mass];omega

#print axioms skipped
#print axioms totalPerm
end Families
