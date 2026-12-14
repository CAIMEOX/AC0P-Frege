import Mathlib.Data.Nat.Choose.Basic
import PhaseCheck.Potential
import PhaseCheck.Clauses

noncomputable section
/-! Discrete interface between rounding at the centres and integration
along the paths. Only the actual family of perturbations is tested at
each starting array. -/
namespace ModFrege
open Finset

abbrev Bell (b : ℕ) := Fin b × Fin b
variable {b D : ℕ} {Z Ω : Type} [Field Z] [DecidableEq Z] [Fintype Ω]

def Skew (h : Bell b → Z) := (∀ i, h (i,i)=0) ∧ ∀ i j, h (i,j) = -h (j,i)
def adjust (h : Bell b → Z) (r : Fin b → Z) : Bell b → Z :=
  fun e => h e + r e.1 - r e.2

def AgreeOff (D : ℕ) (h h' : Bell b → Z) :=
  ∃ S : Finset (Fin b), S.card ≤ D ∧
    ∀ i j, i ∉ S → j ∉ S → h (i,j)=h' (i,j)

structure Rounding (h : Ω → Bell b → Z) (near : Ω → Finset (Bell b → Z)) where
  pick : (Bell b → Z) → Fin b → Z
  cov : ∀ x r, ∃ z, ∀ i, pick (adjust x r) i = pick x i + r i + z
  good : Finset Ω
  many : Fintype.card Ω ≤ 2*good.card
  stable : ∀ c ∈ good, ∀ y ∈ near c, ∃ z,
    8*(univ.filter fun i => pick y i ≠ pick (h c) i + z).card < b
end ModFrege

/-! Each of b centres has b consecutive ports, including a diagonal
port with no external edge. The vertex and edge counts are exact. -/
namespace ModFrege.Ports
open PhaseCheck Finset

abbrev Vertex (b : ℕ) := Bell b
abbrev Chain (b : ℕ) := Fin b × Fin (b-1)
abbrev Cross (b : ℕ) := (j : Fin b) × Fin j.val
abbrev Edge (b : ℕ) := Chain b ⊕ Cross b
def count (b : ℕ) := b*(b-1)+b.choose 2
variable {b : ℕ} {Z : Type} [Field Z]

@[simp] theorem vertices : Fintype.card (Vertex b) = b*b := by simp [Vertex,Bell,Fintype.card_prod]
@[simp] theorem edges : Fintype.card (Edge b)=count b := by
  simp only [Edge,Fintype.card_sum,Chain,Fintype.card_prod,Fintype.card_fin,
    Cross,Fintype.card_sigma,count,Nat.choose_two_right]
  rw [← Finset.sum_range_id]
  exact congrArg (_+·) (Fin.sum_univ_eq_sum_range id b)

def start (k : Fin (b-1)) : Fin b := ⟨k.val,by omega⟩
def finish (k : Fin (b-1)) : Fin b := ⟨k.val+1,by omega⟩
def first (e : Cross b) : Fin b := ⟨e.2.val,e.2.isLt.trans e.1.isLt⟩
lemma ordered (e : Cross b) : first e < e.1 := e.2.isLt
def between {i j : Fin b} (h : i<j) : Cross b := ⟨j,⟨i.val,h⟩⟩
def tail : Edge b → Vertex b
 | .inl (i,k) => (i,start k)
 | .inr e => (first e,e.1)
def head : Edge b → Vertex b
 | .inl (i,k) => (i,finish k)
 | .inr e => (e.1,first e)

def grad : (Vertex b → Z) →ₗ[Z] (Edge b → Z) where
  toFun g e := g (tail e)-g (head e)
  map_add' g f := by funext e; simp [add_sub_add_comm]
  map_smul' c g := by funext e; simp [mul_sub]

lemma grad_apply (g : Vertex b → Z) (e : Edge b) : grad g e=g (tail e)-g (head e) := rfl
lemma grad_const : grad (fun _ : Vertex b => (1:Z)) = 0 := by
  funext e
  rw [grad_apply,sub_self]; rfl

def charge (hb : 2 ≤ b) : (Vertex b → Z) →ₗ[Z] Z := LinearMap.proj (⟨0,by omega⟩,⟨0,by omega⟩)
lemma charge_one (hb : 2 ≤ b) : charge hb (fun _ => (1:Z)) ≠ 0 := one_ne_zero
lemma inj_cross {e f : Cross b} (h : first e=first f) (k : e.1=f.1) : e=f := by
  obtain ⟨x,i⟩ := e
  obtain ⟨y,j⟩ := f
  change x=y at k
  subst y
  have hv : i.val=j.val := congrArg (α:=Fin b) Fin.val h
  have he : i=j := Fin.ext hv
  rw [he]

lemma disjoint_cross {e f : Cross b} : tail (.inr e) ≠ head (.inr f) := by
  intro h
  have a : first e=f.1 := congrArg Prod.fst h
  have c : e.1=first f := congrArg Prod.snd h
  have bad := ordered e
  rw [a,c] at bad
  exact lt_asymm bad (ordered f)

lemma narrow [DecidableEq Z] (u : Vertex b) : wt (grad (axis u (1:Z))) ≤ 3 := by
  let L := (univ : Finset (Chain b)).filter fun e => tail (.inl e)=u
  let R := (univ : Finset (Chain b)).filter fun e => head (.inl e)=u
  let C := (univ : Finset (Cross b)).filter fun e => tail (.inr e)=u ∨ head (.inr e)=u
  have leL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have h := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    have h₁ : e.1=f.1 := congrArg Prod.fst (α:=Vertex b) h
    have h₂ : e.2.val=f.2.val := congrArg (α:=Fin b) Fin.val (congrArg Prod.snd (α:=Vertex b) h)
    exact Prod.ext h₁ (Fin.ext h₂)
  have leR : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    have h := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    have h₀ : e.2.val+1=f.2.val+1 := congrArg (α:=Fin b) Fin.val (congrArg Prod.snd (α:=Vertex b) h)
    have h₁ : e.1=f.1 := congrArg Prod.fst (α:=Vertex b) h
    exact Prod.ext h₁ (Fin.ext (Nat.succ.inj h₀))
  have leC : C.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    rcases (mem_filter.mp he).2 with h|h <;> rcases (mem_filter.mp hf).2 with g|g
    · exact inj_cross (congrArg Prod.fst (h.trans g.symm)) (congrArg Prod.snd (h.trans g.symm))
    · exact (disjoint_cross (h.trans g.symm)).elim
    · exact (disjoint_cross (g.trans h.symm)).elim
    · exact inj_cross (congrArg Prod.snd (h.trans g.symm)) (congrArg Prod.fst (h.trans g.symm))
  let T : Finset (Edge b) := (L ∪ R).image Sum.inl ∪ C.image Sum.inr
  have sub : (univ.filter fun e => grad (axis u (1:Z)) e ≠ 0) ⊆ T := by
    intro e he
    have incident : tail e=u ∨ head e=u := by
      by_contra! h
      exact (mem_filter.mp he).2 (by simp [grad_apply,axis,h.1,h.2])
    cases e with
    | inl e =>
      apply mem_union_left
      apply mem_image_of_mem
      simp [L,R,incident]
    | inr e =>
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,incident⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add leL leR)))
    (card_image_le.trans leC)))

/-! Integrate the edge labels on each path. The residual matrix changes
by a centre gradient under an arbitrary vertex gauge. -/
def prefixSet (j : Fin b) := (univ : Finset (Fin (b-1))).filter (fun k => k.val < j.val)
def integral (c : Edge b → Z) (v : Vertex b) := -(∑ k ∈ prefixSet v.2, c (.inl (v.1,k)))
def extLabel (c : Edge b → Z) (v : Vertex b) :=
  if h : v.1 < v.2 then c (.inr (between h))
  else if h : v.2 < v.1 then -c (.inr (between h)) else 0

def centre (c : Edge b → Z) (v : Bell b) := extLabel c v - integral c v + integral c v.swap
lemma skew (c : Edge b → Z) : Skew (centre c) := by
  constructor
  · intro i; simp [centre,extLabel]
  · intro i j
    rcases lt_trichotomy i j with h|h|h
    · simp [centre,extLabel,h,h.not_gt]; abel
    · subst i; simp [centre,extLabel]
    · simp [centre,extLabel,h,h.not_gt]; abel

lemma integral_zero (c : Edge b → Z) (i : Fin b) :
    integral c (i,⟨0,by have := i.isLt; omega⟩)=0 := by simp [integral,prefixSet]

lemma advance (c : Edge b → Z) (i : Fin b) (k : Fin (b-1)) :
    integral c (i,finish k) = integral c (i,start k) - c (.inl (i,k)) := by
  have he : prefixSet (finish k)=insert k (prefixSet (start k)) := by
    ext j
    simp [prefixSet,start,finish]
    omega
  have hn : k ∉ prefixSet (start k) := by simp [prefixSet,start]
  change -(∑ u ∈ prefixSet (finish k), c (.inl (i,u)))=_
  rw [he,sum_insert hn]
  unfold integral
  simp only
  abel

def root (g : Vertex b → Z) (i : Fin b) := g (i,⟨0,by have := i.isLt; omega⟩)
lemma integrated (c : Edge b → Z) (g : Vertex b → Z) (i j : Fin b) :
    integral (c+grad g) (i,j) = integral c (i,j)+g (i,j)-root g i := by
  have aux (k : ℕ) (hk : k < b) :
      integral (c+grad g) (i,⟨k,hk⟩) =
        integral c (i,⟨k,hk⟩)+g (i,⟨k,hk⟩)-root g i := by
    induction k with
    | zero => rw [integral_zero,integral_zero,zero_add]; exact (sub_self _).symm
    | succ k ih =>
      let a : Fin (b-1) := ⟨k,by omega⟩
      change integral (c+grad g) (i,finish a)=integral c (i,finish a)+g (i,finish a)-root g i
      have hs : integral (c+grad g) (i,start a) =
          integral c (i,start a)+g (i,start a)-root g i := ih (by omega)
      rw [advance,advance c,hs,Pi.add_apply,grad_apply,tail,head]
      abel
  exact aux j.val j.isLt

lemma gauge_ext (c : Edge b → Z) (g : Vertex b → Z) (i j : Fin b) :
    extLabel (c+grad g) (i,j) = extLabel c (i,j)+g (i,j)-g (j,i) := by
  rcases lt_trichotomy i j with h|h|h
  · simp only [extLabel,h,dite_eq_left,Pi.add_apply,grad_apply,tail,head,between,first]
    abel
  · subst j; simp [extLabel]
  · simp only [extLabel,dite_eq_left h,dite_eq_right h.not_gt,Pi.add_apply,
      grad_apply,tail,head,between,first]
    abel

theorem gauge (c : Edge b → Z) (g : Vertex b → Z) :
    centre (c+grad g)=adjust (centre c) (root g) := by
  funext ⟨i,j⟩
  simp only [centre,adjust,Prod.swap_prod_mk,gauge_ext,integrated]
  abel
end ModFrege.Ports
