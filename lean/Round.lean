import Transition
namespace Online
open Families List Dyadic Budget
variable {n d D C : Nat} {l : List Nat} {x y t : Nat → Nat}

theorem round (hn : 2 ≤ n) (hd : 3 ≤ d) (p : 0 < D) (hc : reserve n d ≤ C)
    (len : l.length = n) (sorted : l.Pairwise (fun i j => x j ≤ x i))
    (all : ∀ i ∈ l, y i ≤ x i + t i) (bt : ∀ i ∈ l, t i ≤ D)
    (disc : let i := winner n d D C x t l; y i ≤ x i - R n d*t i) :
    J n d * pot n d D C y l ≤ J n d * pot n d D C x l + 2^n*(B n d*pot n d D C x l) := by
  let v := pack n d D C x t l
  let r := Ledger.win v
  let P := pot n d D C x l
  let f := weight n d D C y
  let g := weight n d D C x
  let K := B n d*P
  have hr : r < n := Ledger.valid v hn
  have b (j) (hj : j < v.n) : v.t j ≤ v.D := by
    have lt : j < l.length := by rw [len];exact hj
    change t (l[j]?.getD 0) ≤ D
    simp only [getElem?_eq_getElem lt,Option.getD_some]
    exact bt _ (getElem_mem _)
  have pay := Ledger.paid v hn hd p b (fun j _ => room hc hd len v rfl r j)
  have paid (a : List Nat) :
      sum Line.p (a.map (Ledger.row v r)) = mass g (a.map (fun j => l.take (j+1))) := by
    induction a with
    | nil => rfl
    | cons j a ih => rw [map_cons,map_cons,Budget.sum,mass,ih];rfl
  have pr (a : List Nat) (h : ∀ j ∈ a, j < n) :
      J n d * mass f (a.map (fun j => l.take (j+1))) ≤
      J n d * sum Line.y (a.map (Ledger.row v r)) + a.length*K := by
    induction a with
    | nil => simp [mass,Budget.sum]
    | cons j a ih =>
      have ee := ih (fun k hk => h _ (by simp [hk]))
      have u : J n d*f (l.take (j+1)) ≤ J n d*(Ledger.row v r j).y + K :=
        prefixStep hn hd p hc len v rfl r hr all bt disc j (h j (by simp))
      simp only [map_cons,mass,Budget.sum,length_cons,Nat.mul_add,Nat.succ_mul]
      omega
  have pref : J n d*mass f (paths l) ≤ J n d*mass g (paths l) + (paths l).length*K := by
    unfold paths
    rw [len,length_map]
    apply Nat.le_trans (pr (range n) (by simp))
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    rw [← paid]
    exact pay
  have extra (a : List (List Nat)) (h : ∀ s ∈ a, s ∈ rest l) :
      J n d*mass f a ≤ a.length*K := by
    induction a with
    | nil => simp [mass]
    | cons s a ih =>
      have u := h s (by simp)
      have sub := (skipped x sorted u).1
      have a1 := other p hc len hn hd sorted u
      have a2 : f s ≤ B n d*g s := anyGrowth p (by rw [← len];exact sub.length_le)
        (fun i hi => Nat.le_trans (all i (sub.subset hi))
          (Nat.add_le_add_left (bt i (sub.subset hi)) _))
      have a3 : J n d*f s ≤ K := by
        apply Nat.le_trans (Nat.mul_le_mul_left _ a2)
        rw [Nat.mul_left_comm,Nat.mul_comm (J n d)]
        exact Nat.mul_le_mul_left _ a1
      rw [mass,Nat.mul_add,length_cons,Nat.succ_mul,Nat.add_comm _ K]
      exact Nat.add_le_add a3 (ih (fun k hk => h _ (by simp [hk])))
  have er := extra (rest l) (by simp)
  have co := size l
  rw [len] at co
  have ne := Nat.mul_le_mul_right K (show (paths l).length + (rest l).length ≤ 2^n by omega)
  rw [Nat.add_mul] at ne
  have lower : J n d * (unitW D C + mass g (paths l)) ≤ J n d*P := by
    apply Nat.mul_le_mul_left
    unfold P pot family
    rw [mass,constant,splitSets]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  rw [Nat.mul_add] at lower
  change J n d * (weight n d D C y [] + mass f (sets l)) ≤ J n d*P + 2^n*K
  rw [constant,splitSets,Nat.mul_add,Nat.mul_add]
  omega

theorem scheduled {s : Nat} (hn : 2 ≤ n) (hs : 1 ≤ s)
    (first : Schedule.First n s d) (p : 0 < D) (hc : reserve n d ≤ C)
    (len : l.length = n) (sorted : l.Pairwise (fun i j => x j ≤ x i))
    (all : ∀ i ∈ l, y i ≤ x i + t i) (bt : ∀ i ∈ l, t i ≤ D)
    (disc : let i := winner n d D C x t l; y i ≤ x i - R n d*t i) :
    8*s*(s+1)*pot n d D C y l ≤ (8*s*(s+1)+1)*pot n d D C x l := by
  let K := 8*s*(s+1)
  have h := round hn first.1.1 p hc len sorted all bt disc
  have test : K*2^(n+3)*B n d ≤ J n d := (Schedule.test n s d hn hs first.1.1).mp first.1
  have b := Nat.le_trans (Nat.mul_le_mul_right (B n d)
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ n+3 by omega)))) test
  apply Nat.le_of_mul_le_mul_left _ (show 0 < J n d from Nat.pow_pos (by decide))
  change J n d * (K * _) ≤ J n d * ((K+1)*_)
  rw [Nat.mul_left_comm (J n d) K,Nat.succ_mul K,Nat.mul_add (J n d),Nat.mul_left_comm (J n d) K]
  apply Nat.le_trans (Nat.mul_le_mul_left K h)
  rw [Nat.mul_add K]
  apply Nat.add_le_add_left
  simp only [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ b

#print axioms scheduled
end Online
