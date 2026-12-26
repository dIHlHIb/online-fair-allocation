import Weights

namespace Online
open Families List Dyadic Budget

/-- l contains the agents in current order. getD is used only at
positions below the length. x and t are in units of 1/D. -/
def pack (n d D C : Nat) (x t : Nat → Nat) (l : List Nat) : Ledger.Data :=
  ⟨n,d,D,fun j => logW n d D C x (l.take (j+1)),fun j => t (l[j]?.getD 0)⟩

def winner (n d D C : Nat) (x t : Nat → Nat) (l : List Nat) :=
  l[Ledger.win (pack n d D C x t l)]?.getD 0

variable {n d D C : Nat} {l s : List Nat} {x y t : Nat → Nat}

theorem bids (v : Ledger.Data) (e : v = pack n d D C x t l)
    {k : Nat} (h : k ≤ l.length) : Ledger.acc v.t k = mass t (l.take k) := by
  induction k with
  | zero => simp [Ledger.acc,mass]
  | succ k ih =>
    have lt : k < l.length := h
    rw [Ledger.acc,ih (by omega),take_succ_eq_append_getElem lt,Families.join]
    simp [e,pack,lt,mass]

/-- A componentwise upper bound, with a discount at one included agent. -/
theorem withCut (x t y : Nat → Nat) (s : List Nat) (i c : Nat)
    (all : ∀ j ∈ s, y j ≤ x j + t j)
    (atI : i ∈ s → y i + c ≤ x i + t i) :
    mass y s + (if i ∈ s then c else 0) ≤ mass x s + mass t s := by
  induction s with
  | nil => simp [mass]
  | cons j s ih =>
    have h := ih (fun k hk => all k (by simp [hk])) (fun h => atI (by simp [h]))
    have := all j (by simp)
    simp only [mass,mem_cons]
    by_cases e : i = j
    · subst i
      have := atI (by simp)
      split <;> split at h <;> omega
    · simp only [e,false_or];omega

theorem anyGrowth (p : 0 < D) (hs : s.length ≤ n)
    (all : ∀ j ∈ s, y j ≤ x j + D) :
    weight n d D C y s ≤ B n d*weight n d D C x s := by
  have le : mass y s ≤ mass x s + n*D := by
    have e := withCut x (fun _ => D) y s 0 0 all (by simpa using all 0)
    have b := bound (l:=s) (x:=fun _ => D) (k:=D) (by intros; exact Nat.le_refl _)
    have := Nat.mul_le_mul_right D hs
    omega
  have h := Nat.mul_le_mul_left d le
  rw [Nat.mul_add,show d*(n*D) = D*(d*n) by ac_rfl] at h
  unfold weight B
  rw [Nat.mul_comm (2^_), ← shift _ _ _ p]
  apply mono p
  unfold logW
  omega

theorem room (hc : reserve n d ≤ C) (hd : 3 ≤ d) (len : l.length = n)
    (v : Ledger.Data) (e : v = pack n d D C x t l) (r j : Nat) :
    v.cut r ≤ v.raw j := by
  have sz : (l.take (j+1)).length ≤ n := by rw [length_take,len];omega
  have u := space hc D sz
  have nr : n+1 ≤ R n d+1 := by
    exact Nat.succ_le_succ (by
      have h := Nat.lt_two_pow_self (n:=n)
      unfold R
      exact Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_right (by decide)
        (Nat.le_mul_of_pos_left n (by omega))))
  have le := Nat.mul_le_mul_left d (Nat.mul_le_mul_right D nr)
  subst v
  simp only [Ledger.Data.cut,Ledger.Data.chargeAt,Ledger.Data.raw,pack,logW]
  have sm := Nat.mul_le_mul_left d (Nat.min_le_right (R n d*t (l[r]?.getD 0)) ((n+1)*D))
  omega

theorem tiny (hn : 2 ≤ n) (hd : 3 ≤ d) (p : 0 < D) (hc : reserve n d ≤ C)
    (len : l.length = n) (sub : s <+ l) {i} (hi : i ∈ s)
    (sm : x i < (n+1)*D) :
    weight n d D C x s * J n d ≤ pot n d D C x l := by
  apply byDrop p hc len sub hi
  have le := Nat.mul_le_mul_left D (twice hn hd).2
  have h := sub.length_le
  have b := Nat.mul_le_mul_left (D*R n d) (show 1 ≤ n+1-s.length by omega)
  rw [Nat.mul_one,← (twice hn hd).1,show D*(2*Schedule.half n d) = 2*(D*Schedule.half n d) by ac_rfl] at b
  rw [Nat.mul_comm] at sm
  rw [← (twice hn hd).1,show D*(2*Schedule.half n d) = 2*(D*Schedule.half n d) by ac_rfl]
  omega

theorem prefixStep (hn : 2 ≤ n) (hd : 3 ≤ d) (p : 0 < D) (hc : reserve n d ≤ C)
    (len : l.length = n) (v : Ledger.Data) (e : v = pack n d D C x t l)
    (r : Nat) (hr : r < n) (all : ∀ i ∈ l, y i ≤ x i + t i)
    (bt : ∀ i ∈ l, t i ≤ D)
    (disc : let i := l[r]?.getD 0; y i ≤ x i - R n d*t i)
    (j : Nat) (hj : j < n) :
    J n d * weight n d D C y (l.take (j+1)) ≤
    J n d * (Ledger.row v r j).y + B n d*pot n d D C x l := by
  let s := l.take (j+1)
  let i := l[r]?.getD 0
  have sub : s <+ l := take_sublist _ _
  have sz := Nat.le_trans sub.length_le (Nat.le_of_eq len)
  have act : y i ≤ x i - R n d*t i := disc
  have boundY : ∀ a ∈ s, y a ≤ x a + t a := fun a ha => all a (sub.subset ha)
  have ex : v.raw j = logW n d D C x s + d * mass t s := by
    rw [Ledger.Data.raw,bids v e (show j+1 ≤ l.length by omega)]
    subst v;rfl
  have cut : v.cut r = d * v.chargeAt r := by rw [e];rfl
  have h := exactLog hc D y sz
  have g := exactLog hc D x sz
  suffices alt : logW n d D C y s ≤ v.net r j ∨
      weight n d D C x s * J n d ≤ pot n d D C x l by
    rcases alt with left|right
    · have a : v.D = D := by rw [e];rfl
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      change J n d * w D _ ≤ J n d * w v.D _
      rw [a]
      exact Nat.mul_le_mul_left _ (mono p left)
    · have growth : weight n d D C y s ≤ B n d * weight n d D C x s :=
        anyGrowth p sz (fun k hk => Nat.le_trans (boundY k hk)
          (Nat.add_le_add_left (bt k (sub.subset hk)) _))
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      apply Nat.le_trans (Nat.mul_le_mul_left _ growth)
      rw [Nat.mul_left_comm,Nat.mul_comm (J n d)]
      exact Nat.mul_le_mul_left _ right
  by_cases early : j < r
  · left
    have u := withCut x t y s i 0 boundY (by simpa using boundY i)
    have u' := Nat.mul_le_mul_left d (show mass y s ≤ mass x s + mass t s by omega)
    rw [Nat.mul_add] at u'
    rw [Ledger.Data.net,if_pos early,ex]
    omega
  have mem : i ∈ s := by
    have a : r < s.length := by simp [s,len];omega
    have b : r < l.length := by omega
    have eq : i = s[r] := by simp [i,s,b]
    rw [eq];exact getElem_mem _
  by_cases sm : x i < (n+1)*D
  · exact .inr (tiny hn hd p hc len sub mem sm)
  left
  have val : v.chargeAt r = min (R n d*t i) ((n+1)*D) := by rw [e];rfl
  have u := withCut x t y s i (v.chargeAt r) boundY (by rw [val];intro;omega)
  rw [if_pos mem] at u
  have u' := Nat.mul_le_mul_left d u
  rw [Nat.mul_add,Nat.mul_add] at u'
  rw [Ledger.Data.net,if_neg early,ex,cut]
  omega

#print axioms prefixStep
end Online
