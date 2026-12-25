import Std

namespace Budget

/-- Section 3. Here b = 2^d. -/
theorem powerBudget (n d : Nat) (hn : 2 ≤ n) (hd : 3 ≤ d) :
    20*n*n*n*(n+1)*d ≤ 2^(2*d*n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction i with
  | zero =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
    clear hd
    induction j with
    | zero => decide
    | succ j ih =>
      let d := 3+j
      change 20*2*2*2*(2+1)*(d+1) ≤ 2^(2*(d+1)*2)
      change 20*2*2*2*(2+1)*d ≤ 2^(2*d*2) at ih
      have hd : 3 ≤ d := by unfold d; omega
      have step := Nat.mul_le_mul_left (20*2*2*2*(2+1)) (show d+1 ≤ 2*d by omega)
      rw [show 2*(d+1)*2 = 2*d*2 + 4 by omega, Nat.pow_add]
      omega
  | succ i ih =>
    let n := 2+i
    change 20*(n+1)*(n+1)*(n+1)*(n+1+1)*d ≤ 2^(2*d*(n+1))
    change 20*n*n*n*(n+1)*d ≤ 2^(2*d*n) at ih
    have hn : 2 ≤ n := by unfold n; omega
    have g : n+1 ≤ 2*n := by omega
    have k : n+1+1 ≤ 2*(n+1) := by omega
    have e := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left 20 g) g) g) k) (Nat.le_refl d)
    have hh : 16 ≤ 2^(2*d) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 2*d by omega)
    rw [Nat.mul_succ (2*d), Nat.pow_add]
    apply Nat.le_trans e
    apply Nat.le_trans _ (Nat.mul_le_mul ih hh)
    change _ ≤ 20*n*n*n*(n+1)*d*(2*2*2*2)
    exact Nat.le_of_eq (by ac_rfl)

def B (n d : Nat) := 2^(d*n)
def R (n d : Nat) := 2^(3*d*n)
def early (n d : Nat) := 2*n*n*d
def late (n d : Nat) := 8*n*n*n*d*B n d

theorem enough (n d : Nat) (hn : 2 ≤ n) (hd : 3 ≤ d) :
    2*(n+1)*(early n d + late n d) ≤ R n d := by
  have hB : 1 ≤ B n d := Nat.pow_pos (by decide)
  have e : early n d ≤ 2*n*n*n*d*B n d := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2*n*n)
      (show 1 ≤ n by omega)) (Nat.le_refl d)) hB
    simpa [early] using h
  have h : early n d + late n d ≤ 10*n*n*n*d*B n d := by
    apply Nat.le_trans (Nat.add_le_add_right e _)
    unfold late
    rw [show 10 = 2+8 by decide]
    simp only [Nat.add_mul]
    exact Nat.le_refl _
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  unfold R
  rw [show 3*d*n = 2*d*n+d*n by simp only [Nat.mul_assoc]; omega,Nat.pow_add]
  apply Nat.le_trans _ (Nat.mul_le_mul_right (B n d) (powerBudget n d hn hd))
  change _ ≤ 2*10*n*n*n*(n+1)*d*B n d
  exact Nat.le_of_eq (by ac_rfl)

/- Each line is a prefix of the current order. t is the bid numerator
with denominator D. p, z, u and y use one common mass unit. u and y
are masses before and after discount, respectively, before clipping. -/
structure Line where
  t : Nat
  p : Nat
  z : Nat
  u : Nat
  y : Nat

def sum (f : Line → Nat) : List Line → Nat
  | [] => 0
  | l::ls => f l + sum f ls

/-- The previous bids sum to s. S is the largest early t*z.
The last condition is the local chord estimate in §3. -/
def Small (n d D S : Nat) : Nat → List Line → Prop
  | _, [] => True
  | s, l::ls =>
    l.t * l.z ≤ S ∧ sum Line.p (l::ls) ≤ 2*n*l.z ∧
    D*l.u ≤ D*l.p + d*(s+l.t)*l.p ∧ Small n d D S (s+l.t) ls

theorem charge (n d D S s : Nat) (ls : List Line) (h : Small n d D S s ls) :
    D*sum Line.u ls ≤ D*sum Line.p ls + d*s*sum Line.p ls + ls.length*(2*n*d*S) := by
  induction ls generalizing s with
  | nil => simp [sum]
  | cons l ls ih =>
    obtain ⟨ht,hz,hu,tail⟩ := h
    have ht' := Nat.mul_le_mul_left (2*n*d) ht
    have hz' := Nat.mul_le_mul_left (d*l.t) hz
    have hi := ih (s+l.t) tail
    simp only [sum,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at ht' hz' hu hi ⊢
    omega

theorem prefixGrowth (n d D S : Nat) (ls : List Line) (len : ls.length ≤ n)
    (h : Small n d D S 0 ls) :
    D*sum Line.u ls ≤ D*sum Line.p ls + early n d*S := by
  have e := charge n d D S 0 ls h
  have f := Nat.mul_le_mul_right (2*n*d*S) len
  have eq : n*(2*n*d*S) = early n d*S := by unfold early; ac_rfl
  simp only [Nat.mul_zero,Nat.zero_mul] at e
  omega


theorem sumAppend (f : Line → Nat) (a b : List Line) :
    sum f (a++b) = sum f a + sum f b := by
  induction a with
  | nil => simp [sum]
  | cons _ _ ih => simp [sum,ih,Nat.add_assoc]

/-- Local savings add over exactly the suffix containing the winner. -/
theorem discount (C T : Nat) (ls : List Line)
    (h : ∀ l ∈ ls, C*l.y + T*l.p ≤ C*l.u) :
    C*sum Line.y ls + T*sum Line.p ls ≤ C*sum Line.u ls := by
  induction ls with
  | nil => simp [sum]
  | cons l ls ih =>
    have := ih (by intro x hx; exact h _ (by simp [hx]))
    have := h l (by simp)
    simp only [sum,Nat.mul_add]
    omega

theorem highWins (n d D S : Nat) (hd : D > 0) (small large : List Line)
    (len : small.length ≤ n) (h : Small n d D S 0 small)
    (same : sum Line.y small = sum Line.u small)
    (z : Nat) (proxy : z ≤ sum Line.p large) (test : 4*n*n*d*S ≤ D*z)
    (halves : ∀ l ∈ large, 2*l.y ≤ l.p) :
    sum Line.y (small++large) ≤ sum Line.p (small++large) := by
  have cut (ls : List Line) (e : ∀ l ∈ ls, 2*l.y ≤ l.p) : 2*sum Line.y ls ≤ sum Line.p ls := by
    induction ls with
    | nil => simp [sum]
    | cons l ls ih =>
      have := ih (by intro x hx; exact e _ (by simp [hx]))
      have := e l (by simp)
      simp only [sum,Nat.mul_add]
      omega
  have save := Nat.mul_le_mul_left D (cut large halves)
  rw [Nat.mul_left_comm D] at save
  have cost := prefixGrowth n d D S small len h
  have bound := Nat.mul_le_mul_left D proxy
  have eq : 4*n*n*d*S = 2*(early n d*S) := by
    change 2*2*n*n*d*S = 2*(2*n*n*d*S)
    ac_rfl
  rw [sumAppend,sumAppend,same]
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [Nat.mul_add,Nat.mul_add]
  omega

/-- Failure of the large-bid test, including the empty-tail case z = 0. -/
theorem lowWins (n d D S : Nat) (hn : 2 ≤ n) (hd : 3 ≤ d) (pos : D > 0)
    (pre : List Line) (i : Line) (post large : List Line)
    (len : (pre ++ i::post).length ≤ n) (h : Small n d D S 0 (pre ++ i::post))
    (z : Nat) (proxy : sum Line.p large ≤ 2*n*z) (test : D*z ≤ 4*n*n*d*S)
    (growth : ∀ l ∈ large, l.u ≤ B n d*l.p)
    (winner : i.t * i.z = S) (lower : i.z ≤ sum Line.p (i::post ++ large))
    (same : sum Line.y pre = sum Line.u pre)
    (localSave : ∀ l ∈ (i::post ++ large),
      2*(n+1)*D*l.y + R n d*i.t*l.p ≤ 2*(n+1)*D*l.u) :
    sum Line.y ((pre ++ i::post) ++ large) ≤ sum Line.p ((pre ++ i::post) ++ large) := by
  have grow (ls : List Line) (e : ∀ l ∈ ls, l.u ≤ B n d*l.p) :
      sum Line.u ls ≤ B n d * sum Line.p ls := by
    induction ls with
    | nil => simp [sum]
    | cons l ls ih =>
      have := ih (by intro x hx; exact e _ (by simp [hx]))
      have := e l (by simp)
      simp only [sum,Nat.mul_add]
      omega
  have tail : D*sum Line.u large ≤ late n d*S := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (grow large growth))
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ proxy))
    have e := Nat.mul_le_mul_left (2*n*B n d) test
    have e₁ : D*(B n d*(2*n*z)) = 2*n*B n d*(D*z) := by ac_rfl
    have e₂ : late n d*S = 2*n*B n d*(4*n*n*d*S) := by
      change 2*4*n*n*n*d*B n d*S = _
      ac_rfl
    rw [e₁,e₂]
    exact e
  let all := (pre ++ i::post) ++ large
  have gain : D*sum Line.u all ≤ D*sum Line.p all + (early n d + late n d)*S := by
    have := prefixGrowth n d D S _ len h
    unfold all
    rw [sumAppend Line.u,sumAppend Line.p,Nat.mul_add,Nat.mul_add,Nat.add_mul]
    omega
  let C := 2*(n+1)
  have pay : C*((early n d + late n d)*S) ≤ R n d*i.t*sum Line.p (i::post ++ large) := by
    rw [← Nat.mul_assoc, Nat.mul_assoc (R n d)]
    exact Nat.mul_le_mul (enough n d hn hd) (by rw [← winner]; exact Nat.mul_le_mul_left _ lower)
  have net := Nat.mul_le_mul_left C gain
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc C D] at net
  have save : C*D*sum Line.y all + R n d*i.t*sum Line.p (i::post ++ large)
      ≤ C*D*sum Line.u all := by
    have := discount (C*D) (R n d*i.t) _ localSave
    unfold all
    rw [List.append_assoc,sumAppend Line.y,sumAppend Line.u,same,Nat.mul_add,Nat.mul_add]
    omega
  change sum Line.y all ≤ sum Line.p all
  apply Nat.le_of_mul_le_mul_left _ (show 0 < C*D from Nat.mul_pos (by unfold C; omega) pos)
  omega


/- Concrete tests of the accounting hypotheses (masses in common
units). These are not asserted to come from exponential scores. -/
theorem exampleHigh :
    sum Line.y [⟨1,1,1,1,1⟩,⟨3,1,1,1,0⟩] ≤ sum Line.p [⟨1,1,1,1,1⟩,⟨3,1,1,1,0⟩] :=
  highWins 2 3 262144 1 (by decide) [⟨1,1,1,1,1⟩] [⟨3,1,1,1,0⟩]
    (by decide) (by simp [Small,sum]) rfl 1 (by decide) (by decide)
    (by simp)

theorem exampleLow :
    sum Line.y [⟨1,1,2,1,0⟩,⟨0,1,1,1,0⟩] ≤ sum Line.p [⟨1,1,2,1,0⟩,⟨0,1,1,1,0⟩] :=
  lowWins 2 3 262144 2 (by decide) (by decide) (by decide) []
    ⟨1,1,2,1,0⟩ [⟨0,1,1,1,0⟩] [] (by decide) (by simp [Small,sum])
    0 (by decide) (by decide) (by simp) rfl (by decide) rfl
    (by simp [R])

#print axioms powerBudget
#print axioms enough
#print axioms prefixGrowth
#print axioms highWins
#print axioms lowWins
#print axioms exampleHigh
#print axioms exampleLow

/- The input order here is the current nonincreasing score order,
already made stable by original index. Positions start at zero. -/
def peak (f : Line → Nat) : List Line → Nat
  | [] => 0
  | l::ls => max (f l) (peak f ls)

/-- For positive integer masses the proxy is the largest power of two
not exceeding the suffix maximum. -/
def proxy (ls : List Line) := 2^(peak Line.p ls).log2

theorem suffixProxy (ls : List Line) (n : Nat) (len : ls.length ≤ n)
    (positive : 0 < peak Line.p ls) :
    proxy ls ≤ sum Line.p ls ∧ sum Line.p ls ≤ 2*n*proxy ls := by
  have lim (l : List Line) :
      peak Line.p l ≤ sum Line.p l ∧ sum Line.p l ≤ l.length * peak Line.p l := by
    induction l with
    | nil => simp [peak,sum]
    | cons a l ih =>
      have h := Nat.mul_le_mul_left l.length (Nat.le_max_right a.p (peak Line.p l))
      simp only [peak,sum,List.length_cons,Nat.succ_mul]
      omega
  have le := lim ls
  have h := Nat.lt_log2_self (n := peak Line.p ls)
  rw [Nat.pow_succ, Nat.mul_comm] at h
  refine ⟨Nat.le_trans (Nat.log2_self_le (by omega)) le.1,?_⟩
  apply Nat.le_trans le.2
  rw [Nat.mul_comm 2 n,Nat.mul_assoc]
  exact Nat.mul_le_mul len (Nat.le_of_lt h)

def product (l : Line) := l.t*l.z

/-- Earliest maximizer. The empty-list value is only a sentinel. -/
def firstMax : List Line → Nat
  | [] => 0
  | l::ls => if peak product ls ≤ product l then 0 else 1 + firstMax ls

theorem earlier (l : List Line) (ne : l ≠ []) :
    ∃ pre i post, l = pre ++ i::post ∧ firstMax l = pre.length ∧
      product i = peak product l ∧ (∀ a ∈ pre, product a < product i) ∧
      (∀ a ∈ post, product a ≤ product i) := by
  have top (xs : List Line) : ∀ a ∈ xs, product a ≤ peak product xs := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro a h
      rcases List.mem_cons.mp h with rfl|t
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih _ t) (Nat.le_max_right _ _)
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : peak product xs ≤ product x
    · refine ⟨[],x,xs,rfl,by simp [firstMax,h],by simp [peak,Nat.max_eq_left h],by simp,?_⟩
      exact fun a ha => Nat.le_trans (top _ _ ha) h
    · obtain ⟨pre,i,post,eq,e,m,pr,po⟩ := ih (by intro z; simp [z,peak] at h)
      refine ⟨x::pre,i,post,by simp [eq],?_,?_,?_,po⟩
      · simp [firstMax,h,e,Nat.add_comm]
      · simp [peak,m,Nat.max_eq_right (Nat.le_of_not_ge h)]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | t
        · omega
        · exact pr _ t

/-- Split off exactly the bids strictly below the large-bid cutoff,
stopping at the first bid that reaches it. -/
def smallBid (n d D : Nat) (l : Line) := decide (R n d*l.t < (n+1)*D)

theorem partition (n d D : Nat) (l : List Line) :
    let p := smallBid n d D
    l.takeWhile p ++ l.dropWhile p = l ∧
    (∀ a ∈ l.takeWhile p, R n d*a.t < (n+1)*D) ∧
    (∀ h tail, l.dropWhile p = h::tail → (n+1)*D ≤ R n d*h.t) := by
  induction l with
  | nil => simp
  | cons l ls ih =>
    by_cases h : R n d*l.t < (n+1)*D
    · have e : smallBid n d D l = true := by simp [smallBid,h]
      simp [List.takeWhile,List.dropWhile,e,h,ih.1,ih.2.1,ih.2.2]
      exact ih.2
    · have e : smallBid n d D l = false := by simp [smallBid,h]
      simp [List.takeWhile,List.dropWhile,e,Nat.le_of_not_gt h]

def select (n d D : Nat) (early late : List Line) : Nat :=
  match late with
  | [] => firstMax early
  | h::_ => if 4*n*n*d*peak product early ≤ D*h.z then early.length else firstMax early

def choose (n d D : Nat) (l : List Line) :=
  select n d D (l.takeWhile (smallBid n d D)) (l.dropWhile (smallBid n d D))

theorem validChoice (n d D : Nat) (l : List Line) (nonempty : l ≠ []) :
    choose n d D l < l.length := by
  have aux (a b : List Line) (ne : a++b ≠ []) : select n d D a b < (a++b).length := by
    have inside (h : a ≠ []) : firstMax a < a.length := by
      obtain ⟨p,i,r,eq,w,_⟩ := earlier a h
      rw [w,eq,List.length_append,List.length_cons]
      omega
    cases b with
    | nil => simpa [select] using inside (by simpa using ne)
    | cons x xs =>
      simp only [select,List.length_append,List.length_cons]
      split
      · omega
      · have := inside (by intro z; subst a; simp [peak] at *)
        omega
  have e := (partition n d D l).1
  have h := aux _ _ (show l.takeWhile (smallBid n d D) ++ l.dropWhile (smallBid n d D) ≠ []
    by rw [e]; exact nonempty)
  rw [e] at h
  exact h

theorem exampleTies :
    choose 2 3 262144 [⟨0,1,2,1,1⟩,⟨0,1,1,1,1⟩] = 0 ∧
    choose 2 3 262144 [⟨1,1,1,1,1⟩,⟨3,1,1,1,0⟩] = 1 := by decide

#print axioms suffixProxy
#print axioms earlier
#print axioms partition
#print axioms validChoice
#print axioms exampleTies

/-- The branch payment applied to the index returned by select.
Here a is the early segment and b starts at h or is empty.
The inputs below retain the analytic estimates as hypotheses. -/
theorem selectedPayment (n d D : Nat) (hn : 2 ≤ n) (hd : 3 ≤ d) (pos : D > 0)
    (a b : List Line) (len : (a++b).length = n)
    (small : Small n d D (peak product a) 0 a)
    (proxyH : ∀ h rest, b = h::rest → h.z ≤ sum Line.p b ∧ sum Line.p b ≤ 2*n*h.z)
    (proxyA : ∀ pre i post, a = pre ++ i::post → i.z ≤ sum Line.p (i::post ++ b))
    (growth : ∀ l ∈ b, l.u ≤ B n d*l.p)
    (ifHigh : select n d D a b = a.length →
      sum Line.y a = sum Line.u a ∧ ∀ l ∈ b, 2*l.y ≤ l.p)
    (ifLow : ∀ pre i post, a = pre ++ i::post → select n d D a b = pre.length →
      sum Line.y pre = sum Line.u pre ∧ ∀ l ∈ (i::post ++ b),
        2*(n+1)*D*l.y + R n d*i.t*l.p ≤ 2*(n+1)*D*l.u) :
    sum Line.y (a++b) ≤ sum Line.p (a++b) := by
  have bound : a.length ≤ n := by rw [List.length_append] at len; omega
  have low (ne : a ≠ []) (win : select n d D a b = firstMax a)
      (z) (hz : sum Line.p b ≤ 2*n*z) (test : D*z ≤ 4*n*n*d*peak product a) :
      sum Line.y (a++b) ≤ sum Line.p (a++b) := by
    obtain ⟨pre,i,post,eq,idx,prod,_⟩ := earlier a ne
    have h := proxyA pre i post eq
    obtain ⟨same,save⟩ := ifLow pre i post eq (win.trans idx)
    subst a
    exact lowWins n d D _ hn hd pos pre i post b bound small z hz test growth prod h same save
  cases b with
  | nil =>
    have ne : a ≠ [] := by intro e; simp [e] at len; omega
    exact low ne rfl 0 (by simp [sum]) (by simp)
  | cons h rest =>
    have pr := proxyH h rest rfl
    by_cases test : 4*n*n*d*peak product a ≤ D*h.z
    · obtain ⟨same,halves⟩ := ifHigh (by simp [select,test])
      exact highWins n d D _ pos _ _ bound small same _ pr.1 test halves
    · have ne : a ≠ [] := by intro e; simp [e,peak] at test
      exact low ne (by simp [select,test]) h.z pr.2 (Nat.le_of_not_ge test)

theorem examplePayment :
    sum Line.y [⟨1,1,1,1,1⟩,⟨3,1,1,1,0⟩] ≤ sum Line.p [⟨1,1,1,1,1⟩,⟨3,1,1,1,0⟩] := by
  apply selectedPayment 2 3 262144 (by decide) (by decide) (by decide)
    [⟨1,1,1,1,1⟩] [⟨3,1,1,1,0⟩] rfl
  · simp [Small,peak,product,sum]
  · simp [sum]
  · intro pre i post eq
    have e := congrArg List.length eq
    simp at e
    have ep : pre = [] := List.length_eq_zero_iff.mp (by omega)
    subst pre
    simp at eq
    rcases eq with ⟨rfl,rfl⟩
    decide
  · simp [B]
  · simp [sum]
  · intro pre i post eq chosen
    have := congrArg List.length eq
    simp [select,peak,product] at chosen
    simp at this
    omega

#print axioms selectedPayment
#print axioms examplePayment
end Budget
