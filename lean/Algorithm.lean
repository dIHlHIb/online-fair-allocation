import Accounts
namespace Online
open List Budget

structure State where
  s : Nat
  d : Nat
  D : Nat
  C : Nat
  a : Nat → Account

def start (n : Nat) : State :=
  ⟨0,3,1,reserve n 3,fun _ => ⟨1,0,0,0,0⟩⟩

def scores (n d D : Nat) (a : Nat → Account) (i : Nat) := score (R n d) D (a i)

/-- The choice is unique by leastness. -/
noncomputable def digit (n : Nat) (hn : 2 ≤ n) (s : Nat) :=
  Classical.choose (Schedule.existsFirst n s hn)

theorem least {n : Nat} (hn : 2 ≤ n) (s : Nat) :
    Schedule.First n s (digit n hn s) :=
  Classical.choose_spec (Schedule.existsFirst n s hn)

def prepared (z : State) (v : Item) (i : Nat) := prepare (z.a i) (v i)
def price (z : State) (v : Item) (i : Nat) := incoming (z.a i) (v i)

def pick (n d D C : Nat) (a : Nat → Account) (u : Nat → Nat) :=
  let x := scores n d D a
  winner n d D C x (fun i => bid D (a i) (u i)) (order n x)

def update (a : Nat → Account) (u : Nat → Nat) (w i : Nat) :=
  award (a i) (u i) (i = w)

/-- D is a common denominator and C an integer logarithm shift.
Both grow using only current and past data. -/
def move (n d : Nat) (z : State) (v : Item) : Nat × State :=
  let a := prepared z v
  let u := price z v
  let D := scale a (range n)*z.D
  let C := z.C + reserve n d
  let i := pick n d D C a u
  (i,⟨z.s+1,d,D,C,update a u i⟩)

noncomputable def play (n : Nat) (hn : 2 ≤ n) (z : State) (v : Item) :=
  move n (digit n hn (z.s+1)) z v

noncomputable def run (n : Nat) (hn : 2 ≤ n) (stream : List Item) :=
  stream.foldl (fun z v => (play n hn z v).2) (start n)

structure OK (n : Nat) (z : State) : Prop where
  pos : 0 < z.D
  room : reserve n z.d ≤ z.C
  base : 3 ≤ z.d
  first : z.s = 0 ∧ z.d = 3 ∨ 1 ≤ z.s ∧ Schedule.First n z.s z.d
  good : ∀ i ∈ range n, sound (z.a i)
  divides : ∀ i ∈ range n, divisor (z.a i) ∣ z.D
  safe : Safe n z.d z.D z.C z.s (scores n z.d z.D z.a) (range n)

theorem initOK {n : Nat} (hn : 2 ≤ n) : OK n (start n) := by
  refine ⟨Nat.zero_lt_one,Nat.le_refl _,Nat.le_refl _,.inl ⟨rfl,rfl⟩,?_,?_,?_⟩
  · intro i _;simp [sound,start]
  · intro i _;simp [divisor,start]
  · have e : scores n (start n).d (start n).D (start n).a = (fun _ => 0) := by
      funext i; simp [scores,start,score]
    rw [e]
    exact initial _ hn

variable {n d D C s : Nat}

theorem allocate (hn : 2 ≤ n) (fs : Schedule.First n (s+1) d) (p : 0 < D)
    (hc : reserve n d ≤ C) (a : Nat → Account) (u : Nat → Nat)
    (hu : ∀ i, u i ≤ (a i).H)
    (safe : Safe n d D C s (scores n d D a) (range n)) :
    let i := pick n d D C a u
    i < n ∧ Safe n d D C (s+1) (scores n d D (update a u i)) (range n) := by
  let x := scores n d D a
  let t := fun j => bid D (a j) (u j)
  let l := order n x
  let i := pick n d D C a u
  let y := scores n d D (update a u i)
  obtain ⟨per,st⟩ := sorting n x
  have len : l.length = n := by unfold l;rw [per.length_eq,length_range]
  have inside : i < n := by
    let r := Ledger.win (pack n d D C x t l)
    have lt : r < l.length := by rw [len]; exact Ledger.valid _ hn
    have eq : i = l[r] := by
      change l[r]?.getD 0 = _
      simp [lt]
    rw [eq]
    exact mem_range.mp (per.subset (getElem_mem _))
  refine ⟨inside, stepSafe safe ?_⟩
  change 8*(s+1)*(s+2)*pot n d D C y (range n) ≤
    (8*(s+1)*(s+2)+1)*pot n d D C x (range n)
  rw [← symmetric _ _ _ _ y per,← symmetric _ _ _ _ x per]
  apply scheduled hn (by omega) fs p hc len (st.imp (fun h => h.1)) (t:=t)
  · intro j _
    exact (nextScore _ _ (a j) (u j) (j=i)).1
  · intro j _
    exact bidBound _ _ _ (hu j)
  · exact (nextScore _ _ (a i) (u i) (i=i)).2 rfl

theorem moveOK (hn : 2 ≤ n) {z : State} (h : OK n z) (v : Item)
    (fs : Schedule.First n (z.s+1) d) :
    (move n d z v).1 < n ∧ OK n (move n d z v).2 := by
  let a := prepared z v
  let u := price z v
  let k := scale a (range n)
  let C := z.C + reserve n d
  let i := pick n d (k*z.D) C a u
  have de : z.d ≤ d := by
    rcases h.first with e|e
    · rw [e.2]; exact fs.1.1
    · exact Schedule.monotone _ _ _ _ _ e.1 (by omega) e.2 fs
  have inc : R n z.d ≤ R n d := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ de))
  have pk : 0 < k := (scaleSpec a (range n)).1
  have pc : reserve n d ≤ C := Nat.le_add_left _ _
  have ex (j) (hj : j ∈ range n) : divisor (a j) ∣ k*z.D :=
    Nat.dvd_trans ((scaleSpec a (range n)).2 j hj) (Nat.dvd_mul_right _ _)
  have before : Safe n d (k*z.D) C z.s (scores n d (k*z.D) a) (range n) :=
    changeUnit h.pos h.base h.room (length_range) h.safe _ pk de pc
      (fun j hj => rescore (v j) (h.good j hj) inc (h.divides j hj) (ex j hj))
  have next := allocate hn fs (Nat.mul_pos pk h.pos) pc a u
    (fun _ => Nat.le_max_right _ _) before
  refine ⟨next.1, Nat.mul_pos pk h.pos, pc, fs.1.1, .inr ⟨Nat.succ_pos _,fs⟩, ?_, ?_, next.2⟩
  · intro j hj;exact soundNext (z.a j) (v j) (j=i) (h.good j hj)
  · intro j hj;exact ex j hj

#print axioms moveOK
end Online
