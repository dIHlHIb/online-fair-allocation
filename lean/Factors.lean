import TheoremOne

namespace Exact
open Scalar
variable {F : Type} [Scalar F] {n m : Nat} {S : Type}

/-- Factor p/q in the model of §1. Clearing denominators also covers
V = 0. The cap p ≤ q handles a stream on which all totals vanish. -/
def Guarantees (m : Nat) (A : Rule F n S) (s : S) (p q : F) :=
  0 ≤ p ∧ 0 < q ∧ p ≤ q ∧
  ∀ l : List (Item F), l.length = m → ∀ i : Fin n,
    let b := (record A s l).val i
    p*b.V ≤ sm n (q*(b.B+b.U))

def Attainable (n m : Nat) (p q : F) :=
  ∃ (S : Type) (A : Rule F n S) (s : S), Guarantees m A s p q

def UpperBound (n m : Nat) (a b : F) :=
  0 < b ∧ ∀ p q, Attainable n m p q → p*b ≤ a*q

/-- Least upper bound of the attainable factors, in ratio form. -/
def Optimum (n m : Nat) (p q : F) :=
  UpperBound n m p q ∧ ∀ a b, UpperBound n m a b → p*b ≤ a*q

def num (k : Nat) : F := sm k 1

theorem numMul (k : Nat) (x : F) : num k * x = sm k x := by
  rw [num,smRight,oneMul]

theorem numPos {k : Nat} (h : 0 < k) : (0 : F) < num k := smStrict h

theorem capped (_hn : 2 ≤ n) (hm : 4 ≤ m) :
    n*m.log2.log2 ≤ rateConstant n*m.log2 := by
  have two := (logScale n m hm).1
  have log : m.log2.log2 ≤ m.log2 := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.log2_self_le (by omega))
  have p : 1 ≤ (n+1)*Online.K n+1 := Nat.succ_pos _
  have e := Nat.mul_le_mul_right (n+10) p
  rw [Nat.one_mul] at e
  exact Nat.mul_le_mul (Nat.le_trans (by omega) e) log

theorem capAll (hn : 2 ≤ n) (hm : 4 ≤ m) (h : Converse.N n ≤ m) :
    UpperBound n m (num (5*m.log2.log2*n) : F) (num m.log2) := by
  have l := (logScale n m hm).1
  refine ⟨numPos (by omega),?_⟩
  rintro p q ⟨S,A,s,_,pq,_,guarantee⟩
  obtain ⟨xs,len,i,lt⟩ := upper A s hn hm h
  let b := (record A s xs).val i
  have val := recordValid A s xs i
  have nn : 0 ≤ b.B+b.U := plusNN val.1 val.2.1
  have vp : 0 < b.V := by
    apply flip
    intro e
    have neg := smLe (5*m.log2.log2) e
    rw [smZero] at neg
    exact clash lt (chain neg (smNN _ nn))
  apply unmulR vp
  rw [times p,numMul,mulSm]
  apply chain (smLe _ (guarantee xs len i))
  rw [smSwap m.log2 n,← mulSm]
  apply chain (smLe n (mulL pq (weak lt)))
  rw [times,numMul,smTimes (5*m.log2.log2) n,mulSm,smSwap n (5*m.log2.log2)]
  exact self _

variable [Arch F]

theorem achieves (hn : 2 ≤ n) (hm : 4 ≤ m) :
    Guarantees m (algorithm n hn) (start n : State F)
      (num (n*m.log2.log2)) (num (rateConstant n*m.log2)) := by
  have two := (logScale n m hm).1
  have log : 1 ≤ m.log2.log2 := by
    have := logMono (by decide : 0 < 2^1) two
    rwa [Nat.log2_two_pow] at this
  have p : 0 < n*m.log2.log2 := Nat.mul_pos (by omega) log
  have b := capped hn hm
  refine ⟨weak (numPos p),numPos (by omega),smMono (weak pos1) b,?_⟩
  intro xs len i
  dsimp only
  rw [numMul,numMul,smTimes]
  exact smLe n (lower hn hm xs len i)

/-- A sandwich for the entire set of factors. The lower endpoint is
achieved by a single machine at every length m ≥ 4. -/
theorem rate (hn : 2 ≤ n) (hm : 4 ≤ m) (h : Converse.N n ≤ m) :
    Attainable n m (num (n*m.log2.log2) : F) (num (rateConstant n*m.log2)) ∧
    UpperBound n m (num (5*m.log2.log2*n) : F) (num m.log2) :=
  ⟨⟨_,_,_,achieves hn hm⟩,capAll hn hm h⟩

theorem optimumRate (hn : 2 ≤ n) (hm : 4 ≤ m) (h : Converse.N n ≤ m)
    {p q : F} (opt : Optimum n m p q) :
    num (n*m.log2.log2)*q ≤ p*num (rateConstant n*m.log2) ∧
    p*num m.log2 ≤ num (5*m.log2.log2*n)*q := by
  obtain ⟨lo,hi⟩ := rate (F:=F) hn hm h
  exact ⟨opt.1.2 _ _ lo,opt.2 _ _ hi⟩

#print axioms achieves
#print axioms capAll
#print axioms rate
#print axioms optimumRate
end Exact
