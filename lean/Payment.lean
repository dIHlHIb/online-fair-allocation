import Ledger
namespace Ledger
open Budget Dyadic
variable (v : Data)

/-- Bounds for a single prefix in the high and low cases. -/
theorem growth (p : 0 < v.D) (t : ∀ j, j < v.n → v.t j ≤ v.D) (j : Nat) (hj : j < v.n) :
    w v.D (v.raw j) ≤ B v.n v.d*w v.D (v.a j) := by
  have le := Nat.mul_le_mul_left v.d (total v t hj)
  rw [show v.d*(v.n*v.D) = v.D*(v.d*v.n) by ac_rfl] at le
  have h := mono p (Nat.add_le_add_left le (v.a j))
  rw [shift _ _ _ p,Nat.mul_comm (w _ _)] at h
  exact h

theorem halfPay (p : 0 < v.D) (hd : 3 ≤ v.d)
    (t : ∀ j, j < v.n → v.t j ≤ v.D) (r j : Nat) (hr : r ≤ j) (hj : j < v.n)
    (high : (v.n+1)*v.D ≤ R v.n v.d*v.t r)
    (room : v.cut r ≤ v.raw j) :
    2*w v.D (v.net r j) ≤ w v.D (v.a j) := by
  have h := total v t hj
  rw [Nat.succ_mul] at high
  have e := Nat.mul_le_mul_left v.d (show acc v.t (j+1) + v.D ≤
    v.chargeAt r by unfold Data.chargeAt; rw [Nat.succ_mul]; omega)
  rw [Nat.mul_add] at e
  have := Nat.mul_le_mul_right v.D hd
  have le : v.net r j + v.D*1 ≤ v.a j := by
    simp only [Data.net,if_neg (Nat.not_lt_of_ge hr),Data.cut,Data.raw,Nat.mul_one] at room ⊢
    omega
  have x := mono p le
  rw [shift _ _ _ p,Nat.pow_one,Nat.mul_comm] at x
  exact x

theorem lowPay (p : 0 < v.D) (hd : 3 ≤ v.d)
    (r j : Nat) (hr : r ≤ j) (low : R v.n v.d*v.t r ≤ (v.n+1)*v.D)
    (room : v.cut r ≤ v.raw j) :
    2*(v.n+1)*v.D*w v.D (v.net r j) + R v.n v.d*v.t r*w v.D (v.a j) ≤
    2*(v.n+1)*v.D*w v.D (v.raw j) := by
  let u := min v.D (v.cut r)
  have cmp : R v.n v.d*v.t r ≤ (v.n+1)*u := by
    by_cases big : v.D ≤ v.cut r
    · simpa [u,Nat.min_eq_left big] using low
    rw [show u = v.cut r by simp [u,Nat.min_eq_right (Nat.le_of_not_ge big)]]
    have mul (a b : Nat) (h : 1 ≤ b) : a ≤ b*a := by simpa using Nat.mul_le_mul_right a h
    unfold Data.cut Data.chargeAt
    rw [Nat.min_eq_left low]
    exact Nat.le_trans (mul _ v.d (by omega)) (mul _ (v.n+1) (by omega))
  have hu : u ≤ v.cut r := Nat.min_le_right _ _
  have eq : v.raw j - u + u = v.raw j := Nat.sub_add_cancel (by omega)
  have sav := saving v.D (v.raw j-u) u p (Nat.min_le_left _ _)
  rw [eq] at sav
  have lim := Nat.mul_le_mul_left (v.n+1) sav
  rw [Nat.mul_add, ← Nat.mul_assoc (v.n+1) u,
      ← Nat.mul_assoc (v.n+1) _ (w _ _), ← Nat.mul_assoc (v.n+1) _ (w _ _),
      show (v.n+1)*(2*v.D) = 2*(v.n+1)*v.D by ac_rfl] at lim
  apply Nat.le_trans _ lim
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply mono p
    rw [Data.net,if_neg (Nat.not_lt_of_ge hr)]
    omega
  · exact Nat.mul_le_mul cmp (mono p (Nat.le_add_right _ _))

theorem smallLog (hn : 2 ≤ v.n) (hd : 3 ≤ v.d)
    {k : Nat} (hk : k ≤ v.n) (small : ∀ j, j < k → R v.n v.d*v.t j < (v.n+1)*v.D) :
    v.d*acc v.t k ≤ v.D := by
  have e := accBound v (k:=k) (c:=R v.n v.d) (q:=(v.n+1)*v.D)
    (fun j h => Nat.le_of_lt (small j h))
  have u : v.d*v.n*(v.n+1) ≤ R v.n v.d := by
    have a : v.n ≤ 20*v.n*v.n*v.n := by
      have b := Nat.mul_le_mul (Nat.le_refl (20*v.n)) (show 1 ≤ v.n by omega)
      have c := Nat.mul_le_mul_left (20*v.n*v.n) (show 1 ≤ v.n by omega)
      omega
    rw [show v.d*v.n*(v.n+1) = v.n*(v.n+1)*v.d by ac_rfl]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a))
    apply Nat.le_trans (powerBudget _ _ hn hd)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R v.n v.d from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans e (Nat.mul_le_mul_right _ hk)))
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ u

theorem earlyRows (hn : 2 ≤ v.n) (hd : 3 ≤ v.d) (p : 0 < v.D)
    {r : Nat} {a b : List Line} (eq : book v r = a++b)
    (earlyB : ∀ i ∈ a, R v.n v.d*i.t < (v.n+1)*v.D) :
    Small v.n v.d v.D (peak product a) 0 a := by
  have sm (j) (hj : j < a.length) : R v.n v.d*v.t j < (v.n+1)*v.D := by
    have h := congrArg List.length eq
    simp [book] at h
    have l : j < v.n := by omega
    have e := congrArg (fun k => k[j]?) eq
    simp [book,List.getElem?_append_left hj,hj,l,List.getElem?_range] at e
    exact earlyB (row v r j) (by rw [e]; exact List.getElem_mem _)
  have maxP (l : List Line) : ∀ i ∈ l, product i ≤ peak product l := by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl|mem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih _ mem) (Nat.le_max_right _ _)
  suffices aux : ∀ l pre, a = pre ++ l →
      Small v.n v.d v.D (peak product a) (acc v.t pre.length) l by
    exact aux a [] rfl
  intro l
  induction l with
  | nil => intros; trivial
  | cons i l ih =>
    intro pre hp
    have e : book v r = pre ++ i::(l++b) := by rw [eq,hp,List.append_assoc]; rfl
    obtain ⟨len,ex⟩ := atRow v e
    have log := smallLog v hn hd len (fun j hj => sm j (by rw [hp]; simp; omega))
    refine ⟨maxP a i (by rw [hp];simp),?_,?_,?_⟩
    · have h := (suffix v p e).2
      rw [show i::(l++b) = (i::l)++b from rfl,sumAppend] at h
      omega
    · rw [ex]
      exact chord _ _ _ p log
    · have recu := ih (pre++[i]) (by simp [hp])
      simp only [List.length_append,List.length_singleton,acc] at recu
      rw [ex]; exact recu

theorem same (r : Nat) (a b : List Line) (eq : book v r = a++b) (he : r = a.length) :
    sum Line.y a = sum Line.u a := by
  have h (i) (hi : i ∈ a) : i.y = i.u := by
    obtain ⟨l,k,rfl⟩ := List.mem_iff_append.mp hi
    rw [List.append_assoc] at eq
    have e := (atRow v (a:=l) (b:=k++b) (i:=i) eq).2
    have lt : l.length < r := by rw [he];simp
    simp [e,row,Data.net,lt]
  clear eq he
  induction a with
  | nil => rfl
  | cons i a ih => rw [sum,sum,h i (by simp),ih (fun j hj => h _ (by simp [hj]))]

theorem later {r : Nat} {a b : List Line} (eq : book v r = a++b) {i} (hi : i ∈ b) :
    ∃ j, a.length ≤ j ∧ j < v.n ∧ i = row v r j := by
  obtain ⟨l,k,rfl⟩ := List.mem_iff_append.mp hi
  rw [← List.append_assoc] at eq
  exact ⟨(a++l).length,by simp,atRow v eq⟩

/-- The only reserve needed is enough shift to represent even the
unclipped discounted logarithms by natural numbers. -/
theorem paid (hn : 2 ≤ v.n) (hd : 3 ≤ v.d) (p : 0 < v.D)
    (t : ∀ j, j < v.n → v.t j ≤ v.D)
    (room : ∀ j, j < v.n → v.cut (win v) ≤ v.raw j) :
    sum Line.y (book v (win v)) ≤ sum Line.p (book v (win v)) := by
  let r := win v
  let a := (book v r).takeWhile (smallBid v.n v.d v.D)
  let b := (book v r).dropWhile (smallBid v.n v.d v.D)
  obtain ⟨eq,sm,hi⟩ := partition v.n v.d v.D (book v r)
  have e : book v r = a++b := eq.symm
  have sel : select v.n v.d v.D a b = r := independent v r
  change sum Line.y (book v r) ≤ sum Line.p (book v r)
  rw [e]
  apply selectedPayment _ _ _ hn hd p a b (by rw [← e]; simp [book]) (earlyRows v hn hd p e sm)
  · intro i l h
    rw [h]
    exact suffix v p (a:=a) (by rw [e,h])
  · intro l i k h
    exact (suffix v p (a:=l) (b:=k++b) (i:=i) (by rw [e,h,List.append_assoc]; rfl)).1
  · intro i h
    obtain ⟨j,_,hj,rfl⟩ := later v e h
    exact growth v p t j hj
  · intro he
    rw [sel] at he
    refine ⟨same v r a b e he,?_⟩
    intro i h
    obtain ⟨j,hj,lt,rfl⟩ := later v e h
    have high : (v.n+1)*v.D ≤ R v.n v.d*v.t r := by
      cases hb : b with
      | nil => simp [hb] at h
      | cons z zs =>
        have hh := hi z zs hb
        rw [(atRow v (a:=a) (b:=zs) (i:=z) (r:=r) (by rw [e,hb])).2,← he] at hh
        exact hh
    exact halfPay v p hd t r j (by omega) lt high (room j lt)
  · intro l i k h he
    rw [sel] at he
    have full : book v r = l ++ (i::k ++ b) := by rw [e,h,List.append_assoc]
    refine ⟨same v r _ _ full he,?_⟩
    intro z hz
    obtain ⟨j,hj,lt,rfl⟩ := later v full hz
    have low := sm i (show i ∈ a by rw [h];simp)
    have ex : i = row v r r := by
      have ee := (atRow v (a:=l) (i:=i) (b:=k++b) full).2
      rwa [← he] at ee
    rw [ex] at low ⊢
    exact lowPay v p hd r j (by omega) (Nat.le_of_lt low) (room j lt)

#print axioms paid
end Ledger
