import Families
import Payment
import Schedule
import Potential
namespace Online
open Families Dyadic List Budget
variable {I : Type}

/-- D_k / L, independent of the schedule. -/
def tax (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => tax n k + (n-k)

theorem taxMono (n : Nat) {k m : Nat} (e : k ≤ m) : tax n k ≤ tax n m := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tax];omega

def fee (n d D k : Nat) := d * (D * R n d * tax n k)
def reserve (n d : Nat) := d*(R n d*tax n n + (R n d+1))
def logW (n d D C : Nat) (x : I → Nat) (s : List I) :=
  D*C + d*mass x s - fee n d D s.length
def weight (n d D C : Nat) (x : I → Nat) (s : List I) := w D (logW n d D C x s)
def pot (n d D C : Nat) (x : I → Nat) (l : List I) :=
  mass (weight n d D C x) (family l)
def unitW (D C : Nat) := w D (D*C)

theorem radiusEq (n d : Nat) : R n d = Schedule.radius n d := by
  unfold R Schedule.radius
  rw [show 3*d*n = 3*n*d by ac_rfl]

theorem twice {n d : Nat} (hn : 2 ≤ n) (hd : 3 ≤ d) :
    2*Schedule.half n d = R n d ∧ n+1 ≤ Schedule.half n d := by
  have g := Nat.mul_le_mul_left (3*n) hd
  exact ⟨by rw [radiusEq];exact (Schedule.halfExact n d hn hd).1,
    Nat.le_trans (Nat.lt_two_pow_self (n:=n))
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

variable {n d D C : Nat} {l s : List I} {x y : I → Nat}

theorem space (hc : reserve n d ≤ C) (D : Nat) {k} (h : k ≤ n) :
    fee n d D k + d*((R n d+1)*D) ≤ D*C := by
  unfold fee
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hc)
  unfold reserve
  rw [Nat.mul_add d,Nat.mul_add D]
  apply Nat.add_le_add
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (taxMono n h)))
    exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

theorem exactLog (hc : reserve n d ≤ C) (D : Nat) (x : I → Nat) (h : s.length ≤ n) :
    logW n d D C x s + fee n d D s.length = D*C + d*mass x s := by
  have := space hc D h
  unfold logW
  omega

theorem constant {n d D C : Nat} (x : I → Nat) :
    weight n d D C x [] = unitW D C := by
  simp [weight,logW,fee,tax,mass,unitW]

theorem symmetric (n d D C : Nat) (x : I → Nat) {k : List I} (h : l.Perm k) :
    pot n d D C x l = pot n d D C x k :=
  totalPerm h _ (fun _ _ e => by simp only [weight,logW,e.length_eq,perm x e])

theorem below (sub : s <+ l) (x : I → Nat) :
    weight n d D C x s ≤ pot n d D C x l := one (member sub) _

def J (n d : Nat) := 2^(d * Schedule.half n d)

theorem byNeighbor (p : 0 < D) (hc : reserve n d ≤ C) (len : l.length = n)
    (sub : s <+ l) {a : List I} (ha : a <+ l)
    (cmp : mass x s + D*Schedule.half n d + D*R n d*tax n a.length ≤
      mass x a + D*R n d*tax n s.length) :
    weight n d D C x s * J n d ≤ pot n d D C x l := by
  apply Nat.le_trans _ (below ha x)
  unfold weight J
  rw [← shift _ _ _ p]
  apply mono p
  have le := Nat.mul_le_mul_left d cmp
  simp only [Nat.mul_add,show d*(D*Schedule.half n d) = D*(d*Schedule.half n d) by ac_rfl] at le
  have e := exactLog hc D x (show s.length ≤ n by rw [← len];exact sub.length_le)
  have g := exactLog hc D x (show a.length ≤ n by rw [← len];exact ha.length_le)
  unfold fee at e g
  omega

theorem byDrop (p : 0 < D) (hc : reserve n d ≤ C) (len : l.length = n)
    (sub : s <+ l) {i} (hi : i ∈ s)
    (small : x i + D*Schedule.half n d ≤ D*R n d*(n+1-s.length)) :
    weight n d D C x s * J n d ≤ pot n d D C x l := by
  obtain ⟨a,h,sz,eq⟩ := Families.remove hi x
  apply byNeighbor p hc len sub (h.trans sub)
  rw [sz,tax,Nat.mul_add,eq]
  rw [sz, Nat.add_sub_add_right] at small
  omega

theorem other (p : 0 < D) (hc : reserve n d ≤ C) (len : l.length = n)
    (hn : 2 ≤ n) (hd : 3 ≤ d) (sorted : l.Pairwise (fun i j => x j ≤ x i))
    (hs : s ∈ rest l) :
    weight n d D C x s * J n d ≤ pot n d D C x l := by
  obtain ⟨sub,i,hi,a,ha,sz,le⟩ := skipped x sorted hs
  by_cases h : x i + D*Schedule.half n d ≤ D*R n d*(n+1-s.length)
  · exact byDrop p hc len sub hi h
  apply byNeighbor p hc len sub ha
  have lt := ha.length_le
  rw [len,sz] at lt
  rw [sz,tax,Nat.mul_add]
  have eq : D*R n d = 2*(D*Schedule.half n d) := by
    rw [← (twice hn hd).1];ac_rfl
  rw [show n+1-s.length = (n-s.length)+1 by omega,Nat.mul_succ] at h
  omega

#print axioms other
end Online
