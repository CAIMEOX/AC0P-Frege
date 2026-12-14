import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import RankApprox.Core

noncomputable section
/-! Modular Frege syntax. A finite acyclic table can share gates freely.
OR children form a set. MOD children form a multiset, including
repetitions. The list of proof lines need not be charged separately. -/
namespace ModFrege
open RankApprox MvPolynomial Classical

abbrev Lit (σ : Type) := σ × Bool
abbrev CNF (σ : Type) := Set (Finset (Lit σ))
abbrev Poly (p : ℕ) (σ : Type) := MvPolynomial σ (ZMod p)

inductive Gate (p : ℕ) (σ ι : Type)
 | input (x : σ)
 | extra (id : ℕ)
 | neg (a : ι)
 | dis (s : Finset ι)
 | md (a : ZMod p) (s : Multiset ι)
variable {p ℓ : ℕ} {σ ι : Type}

def Gate.child (i : ι) : Gate p σ ι → Prop
 | .input _ | .extra _ => False
 | .neg j => i=j
 | .dis s => i ∈ s
 | .md _ s => i ∈ s

/-- The rank certifies absence of cycles. Depth does not count negations. -/
structure Net (p : ℕ) (σ ι : Type) (ℓ : ℕ) where
  atGate : ι → Gate p σ ι
  rank : ι → ℕ
  depth : ι → ℕ
  before : ∀ {i j}, (atGate i).child j → rank j < rank i
  limit : ∀ i, depth i ≤ ℓ
  lowerNeg : ∀ {i j}, atGate i=.neg j → depth j ≤ depth i
  lowerOr : ∀ {i s}, atGate i=.dis s → ∀ j ∈ s, depth j < depth i
  lowerMod : ∀ {i a s}, atGate i=.md a s → ∀ j ∈ s, depth j < depth i
namespace Net
variable (G : Net p σ ι ℓ)

/-- A singleton disjunction may be identified directly with its child.
No extra gate or depth is needed in that case. -/
def dis (i : ι) (s : Finset ι) := G.atGate i=.dis s ∨ s={i}
def matchLit (i : ι) (l : Lit σ) : Prop :=
  if l.2 then G.atGate i=.input l.1
  else ∃ j, G.atGate i=.neg j ∧ G.atGate j=.input l.1

def AndGate (a b c : ι) : Prop :=
  ∃ x y z, G.atGate x=.neg a ∧ G.atGate y=.neg b ∧
    G.dis z {x,y} ∧ G.atGate c=.neg z

def IffGate (a b c : ι) : Prop :=
  ∃ x y u v, G.atGate x=.neg a ∧ G.atGate y=.neg b ∧
    G.dis u {x,b} ∧ G.dis v {a,y} ∧ G.AndGate u v c

/-- X, Y and Z are the three modular tests before and after adjoining B. -/
def Shift (B X Y Z : ι) : Prop :=
  ∃ a s, G.atGate X=.md a s ∧ G.atGate Y=.md a (B ::ₘ s) ∧ G.atGate Z=.md (a-1) s

def Full (B X Y Z R : ι) : Prop :=
  ∃ nb left right rhs, G.atGate nb=.neg B ∧ G.AndGate X nb left ∧
    G.AndGate Z B right ∧ G.dis rhs {left,right} ∧ G.IffGate Y rhs R

/-- One branch of the recurrence. Only the two MOD gates present
in the chosen clause are named. The parameter k is zero or one. -/
def Branch (B M Y : ι) (k : ZMod p) : Prop :=
  ∃ a s, G.atGate M=.md (a-k) s ∧ G.atGate Y=.md a (B ::ₘ s)

inductive Short (B M Y : ι) : ι → Prop
 | a {ny i} : G.Branch B M Y 0 → G.atGate ny=.neg Y → G.dis i {B,M,ny} → Short B M Y i
 | b {nm i} : G.Branch B M Y 0 → G.atGate nm=.neg M → G.dis i {B,nm,Y} → Short B M Y i
 | c {nb ny i} : G.Branch B M Y 1 → G.atGate nb=.neg B → G.atGate ny=.neg Y →
      G.dis i {nb,ny,M} → Short B M Y i
 | d {nb nm i} : G.Branch B M Y 1 → G.atGate nb=.neg B → G.atGate nm=.neg M →
      G.dis i {nb,Y,nm} → Short B M Y i
end Net

/-- Any finite proof of a gate. In particular, repeated proof lines
and arbitrary DAG reuse are permitted. Cut allows arbitrary residual
sets on both sides. -/
inductive Proved (G : Net p σ ι ℓ) (F : CNF σ) : ι → Prop
 | input {C s i} : C ∈ F → G.dis i s →
    (∀ l ∈ C, ∃ j ∈ s, G.matchLit j l) → Proved G F i
 | weaken {s i j} : Proved G F i → G.dis j s → i ∈ s → Proved G F j
 | enlarge {s t i j} : Proved G F i → G.dis i s → G.dis j t →
    s ⊆ t → Proved G F j
 | cut {i j k a b s t} : Proved G F i → Proved G F j → G.atGate b=.neg a →
    G.dis i (insert a s) → G.dis j (insert b t) →
    G.dis k (s ∪ t) → Proved G F k
 | merge {i j a s t} : Proved G F i → G.dis a s →
    G.dis i (insert a t) → G.dis j (s ∪ t) → Proved G F j
 | nest {i j a s t} : Proved G F j → G.dis a s →
    G.dis i (insert a t) → G.dis j (s ∪ t) → Proved G F i
 | em {a b i} : G.atGate b=.neg a → G.dis i {a,b} → Proved G F i
 | m1 {i} : G.atGate i=.md 0 0 → Proved G F i
 | m2 {i j a} : a ≠ 0 → G.atGate j=.md a 0 → G.atGate i=.neg j → Proved G F i
 | m3 {B X Y Z R} : G.Shift B X Y Z → G.Full B X Y Z R → Proved G F R
 | short {B M Y R} : G.Short B M Y R → Proved G F R

def Refutation (G : Net p σ ι ℓ) (F : CNF σ) : Prop := ∃ i, G.dis i ∅ ∧ Proved G F i
def litVal (p : ℕ) (l : Lit σ) : Poly p σ :=
  if l.2 then X l.1 else 1-X l.1

def violation (p : ℕ) (s : Finset (Lit σ)) : Poly p σ := ∏ i ∈ s, (1-litVal p i)
def Width (F : CNF σ) (n : ℕ) := ∀ s ∈ F, s.card ≤ n
end ModFrege

/-! Degree and Boolean-value bounds without multilinear reduction. -/
namespace ModFrege
open RankApprox MvPolynomial Finset
variable {p t a d : ℕ} [Fact p.Prime] {σ ι : Type}

def Boolean (f : Poly p σ) := ∀ x : σ → ZMod p, (∀ i, x i*x i=x i) →
  eval x f=0 ∨ eval x f=1

lemma bit_iff {z : ZMod p} : z*z=z ↔ z=0 ∨ z=1 := by
  rw [← sub_eq_zero,← mul_sub_one,mul_eq_zero,sub_eq_zero]

lemma primePred (p : ℕ) [Fact p.Prime] : 1 ≤ p-1 := by
  have := (Fact.out : Nat.Prime p).one_lt
  omega

lemma indicator (z : ZMod p) : 1-z^(p-1)=if z=0 then 1 else 0 := by
  split
  · next h => rw [h,zero_pow (by have := primePred p; omega),sub_zero]
  · next h => rw [ZMod.pow_card_sub_one_eq_one h,sub_self]

lemma bool_factor (f : Poly p σ) : Boolean (1-f^(p-1)) := by
  intro x _
  rw [map_sub,map_one,map_pow,indicator]
  split <;> simp

lemma bool_neg {f : Poly p σ} (h : Boolean f) : Boolean (1-f) := by
  intro x hx
  rw [map_sub,map_one]
  rcases h x hx with e|e <;> simp [e]

lemma bool_prod {s : Finset ι} {f : ι → Poly p σ}
    (h : ∀ i ∈ s, Boolean (f i)) : Boolean (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Boolean]
  | insert i s hi ih =>
    intro x hx
    rw [prod_insert hi,map_mul]
    rcases h i (mem_insert_self _ _) x hx with e|e
    · simp [e]
    · rw [e,one_mul]; exact ih (fun _ hj => h _ (mem_insert_of_mem hj)) _ hx

def rate (p t : ℕ) := t*(p-1)
def budget (p t d : ℕ) := (rate p t)^d
def under (p t d : ℕ) := if d=0 then 0 else budget p t (d-1)
lemma positive (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] : 0 < rate p t := Nat.mul_pos ht (primePred p)
lemma budget_one (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] (d : ℕ) :
    1 ≤ budget p t d := Nat.pow_pos (positive ht _)
lemma budget_mono (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] {i j} (h : i ≤ j) :
    budget p t i ≤ budget p t j := Nat.pow_le_pow_right (positive ht _) h
lemma budget_under (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] {i j} (h : i < j) :
    budget p t i ≤ under p t j := by
  rw [under,ite_eq_right (by omega : j≠0)]
  exact budget_mono ht _ (by omega)
lemma under_le (ht : 1 ≤ t) (p : ℕ) [Fact p.Prime] (d : ℕ) : under p t d ≤ budget p t d := by
  rw [under]
  split
  · exact Nat.zero_le _
  · exact budget_mono ht _ (Nat.sub_le _ _)
lemma grow (p t d : ℕ) : rate p t * under p t d ≤ budget p t d := by
  cases d with
  | zero => simp [under]
  | succ d => simp [under,budget,pow_succ']
variable {z y : Poly p σ}

lemma deg_sub (hz : z.totalDegree ≤ d) (hy : y.totalDegree ≤ d) :
    (z-y).totalDegree ≤ d := (totalDegree_sub _ _).trans (max_le hz hy)
lemma deg_neg (hz : z.totalDegree ≤ d) : (1-z).totalDegree ≤ d := deg_sub (by simp) hz
lemma deg_factor (hz : z.totalDegree ≤ d) : (1-z^(p-1)).totalDegree ≤ (p-1)*d :=
  deg_neg ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hz))

omit [Fact p.Prime] in
lemma deg_prod {s : Finset ι} {f : ι → Poly p σ} (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card*d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h _ (mem_insert_self _ _))
      (ih fun _ hj => h _ (mem_insert_of_mem hj)))

def modPoly (a : ZMod p) (s : Multiset ι) (g : ι → Poly p σ) := 1 - ((s.map g).sum - C a)^(p-1)
lemma deg_mod {g : ι → Poly p σ} {s : Multiset ι}
    (a : ZMod p) (h : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (modPoly a s g).totalDegree ≤ (p-1)*d := by
  apply deg_factor
  apply deg_sub _ (by simp)
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact (totalDegree_add _ _).trans (max_le (h x (Multiset.mem_cons_self _ _))
      (ih fun i hi => h i (Multiset.mem_cons_of_mem hi)))
variable [Fintype ι] {g : ι → Poly p σ}
omit [Fact p.Prime] in
lemma deg_mix (c : ι → ZMod p) (h : ∀ i, (g i).totalDegree ≤ a) : (mix g c).totalDegree ≤ a := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact h i)

lemma deg_approx (c : Fin t → ι → ZMod p) (h : ∀ i, (g i).totalDegree ≤ a) :
    (approx g c).totalDegree ≤ rate p t*a := by
  refine (deg_prod (s:=univ) (f:=fun i => 1-(mix g (c i))^(p-1))
    (fun i _ => deg_factor (deg_mix _ h))).trans ?_
  rw [card_univ,Fintype.card_fin,rate,mul_assoc]
end ModFrege
