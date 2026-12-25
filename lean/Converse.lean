import Std

/- §5. Every input used by the adversary has integer entries.
An algorithm may keep arbitrary state, including the specified horizon. -/
namespace Converse

abbrev Row (n : Nat) := Fin n → Nat
abbrev Rule (n : Nat) (S : Type) := S → Row n → Fin n × S

structure Totals where
  V : Nat
  B : Nat
  U : Nat

variable {n : Nat} {S : Type}

def award (x : Totals) (v : Nat) (w i : Fin n) : Totals :=
  if w = i then ⟨x.V+v, x.B+v, x.U⟩ else ⟨x.V+v, x.B, max x.U v⟩

structure State (n : Nat) (S : Type) where
  memory : S
  val : Fin n → Totals

def initial (n : Nat) (s : S) : State n S := ⟨s,fun _ => ⟨0,0,0⟩⟩

def step (A : Rule n S) (x : State n S) (v : Row n) : State n S :=
  let out := A x.memory v
  ⟨out.2,fun i => award (x.val i) (v i) out.1 i⟩

def run (A : Rule n S) (x : State n S) (stream : List (Row n)) :=
  stream.foldl (step A) x

def fails (q : Nat) (x : State n S) (i : Fin n) :=
  q * ((x.val i).B + (x.val i).U) < (x.val i).V

def sound (x : State n S) (i : Fin n) :=
  (x.val i).B ≤ (x.val i).V ∧ (x.val i).U ≤ (x.val i).V

theorem soundStep (A : Rule n S) (x : State n S) (v : Row n) (i : Fin n)
    (h : sound x i) : sound (step A x v) i := by
  unfold sound at *
  simp only [step,award]
  split <;> simp <;> omega

def ready (q k : Nat) (a b : Fin n) (x : State n S) :=
  q * (x.val a).B + k ≤ (x.val a).V ∧ (x.val a).U ≤ q^q ∧ sound x b

def row (a b : Fin n) (p M : Nat) : Row n :=
  fun i => if i = a then p else if i = b then M else 0

variable (A : Rule n S) (q : Nat) (a b : Fin n)

/-- After j awards to a, the current power compensates for all
previous awards. A miss realizes one full unit of surplus. -/
theorem block (hq : 1 ≤ q) (ne : a ≠ b) (k V M : Nat) (hm : M = 1 + q*V)
    (r j : Nat) (len : j+r = q+1) (x : State n S)
    (ha : q * (x.val a).B + (k+1) ≤ (x.val a).V + q^j)
    (hu : (x.val a).U ≤ q^q)
    (hv : (x.val b).V = V+j*M) (hb : (x.val b).B ≤ V)
    (ho : (x.val b).U ≤ M) (hs : sound x b) :
    ∃ l : List (Row n), l.length ≤ r ∧
      (fails q (run A x l) b ∨ ready q (k+1) a b (run A x l)) := by
  induction r generalizing x j with
  | zero =>
    refine ⟨[],Nat.le_refl _,.inl ?_⟩
    change q * ((x.val b).B + (x.val b).U) < (x.val b).V
    have e := Nat.mul_le_mul_left q (Nat.add_le_add hb ho)
    have hj : j = q+1 := by omega
    rw [hj,Nat.add_mul,Nat.one_mul] at hv
    rw [Nat.mul_add q V M] at e
    omega
  | succ r ih =>
    let v := row a b (q^j) M
    let y := step A x v
    have sy : sound y b := soundStep A x v b hs
    have va : v a = q^j := by simp [v,row]
    have vb : v b = M := by simp [v,row,Ne.symm ne]
    by_cases w : (A x.memory v).1 = a
    · have ya : y.val a = ⟨(x.val a).V + q^j, (x.val a).B + q^j, (x.val a).U⟩ := by
        simp [y,step,award,w,va]
      have yb : y.val b = ⟨(x.val b).V + M, (x.val b).B, M⟩ := by
        simp [y,step,award,w,ne,vb,Nat.max_eq_right ho]
      obtain ⟨l,hl,h⟩ := ih (j+1) (by omega) y
        (by rw [ya]; simp only [Nat.mul_add,Nat.pow_succ,Nat.mul_comm (q^j) q]; omega)
        (by rw [ya]; exact hu)
        (by rw [yb,hv]; simp only [Nat.add_mul,Nat.one_mul]; omega)
        (by rw [yb]; exact hb) (by rw [yb]; exact Nat.le_refl _) sy
      exact ⟨v::l,by simp; omega,h⟩
    · have ya : y.val a = ⟨(x.val a).V + q^j, (x.val a).B, max (x.val a).U (q^j)⟩ := by
        simp [y,step,award,w,va]
      refine ⟨[v],by simp,.inr ?_⟩
      change ready q (k+1) a b y
      unfold ready
      rw [ya]
      exact ⟨ha, Nat.max_le.mpr ⟨hu,Nat.pow_le_pow_right hq (by omega)⟩, sy⟩

theorem many (hq : 1 ≤ q) (ne : a ≠ b) (r k : Nat) (enough : q^(q+1) < k+r)
    (x : State n S) (hx : ready q k a b x) :
    ∃ l : List (Row n), l.length ≤ (q+1)*r ∧ ∃ i, fails q (run A x l) i := by
  induction r generalizing x k with
  | zero =>
    refine ⟨[],by simp,a,?_⟩
    change q * ((x.val a).B + (x.val a).U) < (x.val a).V
    have := Nat.mul_le_mul_left q hx.2.1
    have := hx.1
    rw [Nat.pow_succ,Nat.mul_comm (q^q) q] at enough
    rw [Nat.mul_add]
    omega
  | succ r ih =>
    let V := (x.val b).V
    have bound : V ≤ q*V := by simpa using Nat.mul_le_mul_right V hq
    have e := hx.1
    obtain ⟨l,hl,h⟩ := block A q a b hq ne k V (1+q*V) rfl (q+1) 0 (by omega) x
      (by simp; omega) hx.2.1 (by simp [V]) hx.2.2.1
      (by have : (x.val b).U ≤ V := hx.2.2.2; omega) hx.2.2
    rw [Nat.mul_succ]
    rcases h with h|h
    · exact ⟨l,by omega,b,h⟩
    · obtain ⟨l',hl',i,hi⟩ := ih (k+1) (by omega) _ h
      exact ⟨l++l',by rw [List.length_append]; omega,i,
        by simpa only [run,List.foldl_append] using hi⟩

theorem pad (x : State n S) (r : Nat) :
    (run A x (List.replicate r (fun _ => 0))).val = x.val := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ]
    change (run A (step A x (fun _ => 0)) _).val = _
    rw [ih]
    funext i
    simp [step,award]

def N (q : Nat) := (q+1)*(q^(q+1)+1)

/-- Proposition 3. One fixed input at exactly the requested length. -/
theorem converse (hn : 2 ≤ n) (hq : n ≤ q) (m : Nat) (hm : N q ≤ m) (s : S) :
    ∃ l : List (Row n), l.length = m ∧ ∃ i, fails q (run A (initial n s) l) i := by
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  obtain ⟨l,hl,i,h⟩ := many A q u v (by omega) (by simp [u,v]) (q^(q+1)+1) 0
    (by omega) (initial n s) (by simp [ready,sound,initial])
  unfold N at hm
  refine ⟨l ++ List.replicate (m-l.length) (fun _ => 0), ?_, i, ?_⟩
  · rw [List.length_append,List.length_replicate]; omega
  · have e : run A (initial n s) (l ++ List.replicate (m-l.length) (fun _ => 0)) =
        run A (run A (initial n s) l) (List.replicate (m-l.length) (fun _ => 0)) :=
      List.foldl_append
    rw [e]
    unfold fails
    rw [pad]
    exact h

theorem exampleTwo :
    ∃ l : List (Row 2), l.length = 27 ∧ ∃ i,
      fails 2 (run (fun (_ : Unit) _ => (0,())) (initial 2 ()) l) i :=
  converse _ 2 (by decide) (by decide) 27 (by decide) ()

#print axioms block
#print axioms many
#print axioms pad
#print axioms converse
#print axioms exampleTwo
end Converse
