import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import RankApprox.Core

noncomputable section
/-! A potential is defined only modulo constant vertex functions. We use
a genuine edge labelling as a state, so no quotient dimension is needed. -/
namespace PhaseCheck
open Finset
open scoped Classical
variable {V E Z : Type} [Fintype V] [Fintype E] [Field Z]
  [DecidableEq V] [DecidableEq E] [DecidableEq Z] {D : ℕ}

def wt {I : Type} [Fintype I] (u : I → Z) : ℕ := (univ.filter (fun i => u i ≠ 0)).card
@[simp] theorem wt_zero {I : Type} [Fintype I] : wt (0 : I → Z) = 0 := by simp [wt]
theorem wt_two {I : Type} [Fintype I] (x y : I → Z) :
    wt (x+y) ≤ wt x + wt y ∧ wt (x-y) ≤ wt x + wt y := by
  have ha := norm_add_le (Hamming.toHamming x) (Hamming.toHamming y)
  have hs := norm_sub_le (Hamming.toHamming x) (Hamming.toHamming y)
  simp only [← Hamming.toHamming_add, ← Hamming.toHamming_sub,
    Hamming.norm_eq_hammingNorm, Hamming.ofHamming_toHamming] at ha hs
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hs⟩

def axis {I : Type} [DecidableEq I] (i : I) (a : Z) : I → Z :=
  fun j => if j=i then a else 0

theorem wt_axis {I : Type} [Fintype I] [DecidableEq I] (i : I) (a : Z) : wt (axis i a) ≤ 1 := by
  apply card_le_one.mpr
  intro j hj k hk
  have aux (j) (hj : axis i a j ≠ 0) : j=i := by
    by_contra hn
    exact hj (ite_eq_right hn)
  exact (aux j (mem_filter.mp hj).2).trans (aux k (mem_filter.mp hk).2).symm

structure Stable (V E Z : Type) [Fintype V] [Fintype E] [DecidableEq E]
    [Field Z] [Fintype Z] [DecidableEq Z] (D : ℕ) where
  grad : (V → Z) →ₗ[Z] (E → Z)
  charge : (V → Z) →ₗ[Z] Z
  pot : (E → Z) → V → Z
  cov : ∀ x u, ∃ z, ∀ i, pot (x+grad u) i = pot x i + u i + z
  size : 2 < Fintype.card V
  good : Finset (E → Z)
  many : Fintype.card (E → Z) ≤ 2 * good.card
  near : ∀ x ∈ good, ∀ a, wt a ≤ D → ∃ u : V → Z,
    4 * wt u < Fintype.card V ∧ ∃ z, ∀ i, pot (x+a) i = pot x i + u i + z
namespace Stable
variable [Fintype Z]
variable (s : Stable V E Z D)
def Small (x a : E → Z) (u : V → Z) : Prop :=
  2 * wt u < Fintype.card V ∧ ∃ z, ∀ i, s.pot (x+a) i = s.pot x i + u i + z

def diff (x a : E → Z) :=
  if h : ∃ u, s.Small x a u then h.choose else 0

lemma unique {x a : E → Z} {u v : V → Z} (hu : s.Small x a u) (hv : s.Small x a v) : u=v := by
  obtain ⟨h₁,b,hb⟩ := hu
  obtain ⟨h₂,c,hc⟩ := hv
  have hex : ∃ i, u i = 0 ∧ v i = 0 := by
    by_contra! hn
    have sub : (univ : Finset V) ⊆
        (univ.filter fun i => u i ≠ 0) ∪ (univ.filter fun i => v i ≠ 0) := by
      intro i _
      by_cases h : u i = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn i h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h : Fintype.card V ≤ wt u + wt v :=
      (card_univ.symm.trans_le (card_le_card sub)).trans (card_union_le _ _)
    omega
  obtain ⟨i,hi,hj⟩ := hex
  have e := (hb i).symm.trans (hc i)
  rw [hi,hj] at e
  have he := add_left_cancel e
  subst c
  funext j
  exact add_left_cancel (add_right_cancel ((hb j).symm.trans (hc j)))

lemma diff_eq {x a : E → Z} {u : V → Z} (h : s.Small x a u) : s.diff x a = u := by
  unfold diff
  split
  · next he => exact s.unique he.choose_spec h
  · next he => exact False.elim (he ⟨_,h⟩)

@[simp] lemma diff_zero (x : E → Z) : s.diff x 0 = 0 := by
  apply s.diff_eq
  have := s.size
  exact ⟨by rw [wt_zero]; omega,0,by simp⟩

lemma diff_grad (x : E → Z) (u : V → Z) (hu : 2*wt u < Fintype.card V) :
    s.diff x (s.grad u) = u := s.diff_eq ⟨hu,s.cov x u⟩

lemma diff_good (x : E → Z) (hx : x ∈ s.good) (a : E → Z) (ha : wt a ≤ D) :
    4 * wt (s.diff x a) < Fintype.card V ∧ s.Small x a (s.diff x a) := by
  obtain ⟨u,hu,he⟩ := s.near x hx a ha
  have hs : s.Small x a u := ⟨by omega,he⟩
  rw [s.diff_eq hs]
  exact ⟨hu,hs⟩

def step (x a : E → Z) := x + a - s.grad (s.diff x a)
lemma diff_add {x : E → Z} (hx : x ∈ s.good) (a b : E → Z) (ha : wt a ≤ D) (hb : wt (a+b) ≤ D) :
    s.diff (s.step x a) b = s.diff x (a+b) - s.diff x a := by
  obtain ⟨h1,_,p,hp⟩ := s.diff_good x hx a ha
  obtain ⟨h2,_,q,hq⟩ := s.diff_good x hx _ hb
  apply s.diff_eq
  refine ⟨by have := (wt_two (s.diff x (a+b)) (s.diff x a)).2; omega,?_⟩
  obtain ⟨r,hr⟩ := s.cov (x+a) (-s.diff x a)
  obtain ⟨t,ht⟩ := s.cov (x+(a+b)) (-s.diff x a)
  refine ⟨q+t-p-r,?_⟩
  intro i
  unfold step
  rw [sub_eq_add_neg,← map_neg,show x+a+s.grad (-s.diff x a)+b =
    x+(a+b)+s.grad (-s.diff x a) by abel,ht,hr,hp,hq]
  simp only [Pi.neg_apply,Pi.sub_apply]
  abel

lemma step_add {x : E → Z} (hx : x ∈ s.good) (a b : E → Z) (ha : wt a ≤ D) (hb : wt (a+b) ≤ D) :
    s.step (s.step x a) b = s.step x (a+b) := by
  rw [step,s.diff_add hx a b ha hb,map_sub]
  unfold step
  abel
end Stable
end PhaseCheck
namespace PhaseCheck
open Finset Module
open scoped Classical

structure Phase (Z K : Type) [Field Z] [Fintype Z] [Field K] where
  val : Z → K
  zero : val 0 = 1
  add : ∀ x y, val (x+y) = val x * val y
  inj : Function.Injective val
  unit : (Fintype.card Z : K) ≠ 0

abbrev Space (E Z K : Type) := (E → Z) → K
namespace Stable
variable {V E Z K : Type} [Field K] [Fintype V] [Fintype E] [Field Z] [Fintype Z]
  [DecidableEq E] [DecidableEq Z] {D : ℕ}
  (s : Stable V E Z D)

def vec (K : Type) [Field K] := Pi.basisFun K (E → Z)
def U (K : Type) [Field K] : Submodule K (Space E Z K) :=
  Submodule.span K (Set.range fun x : ↥s.good => vec (E := E) (Z := Z) K x.val)

def shift (φ : Phase Z K) (a : E → Z) : Module.End K (Space E Z K) :=
  (vec K).constr K (fun x => φ.val (s.charge (s.diff x a)) • vec K (s.step x a))

lemma shift_apply (φ : Phase Z K) (a x : E → Z) :
    s.shift φ a (vec K x) = φ.val (s.charge (s.diff x a)) • vec K (s.step x a) :=
  Basis.constr_basis _ _ _ _

@[simp] lemma shift_zero (φ : Phase Z K) : s.shift φ 0 = 1 := by
  apply (vec K).ext
  intro i
  rw [shift_apply]
  simp [step,φ.zero]

lemma shift_grad (φ : Phase Z K) (u : V → Z) (hu : 2*wt u < Fintype.card V) :
    s.shift φ (s.grad u) = φ.val (s.charge u) • (1 : Module.End K (Space E Z K)) := by
  apply (vec K).ext
  intro i
  rw [shift_apply,step,diff_grad _ _ _ hu,add_sub_cancel_right]
  rfl

lemma shift_mul (φ : Phase Z K) (a b : E → Z) (hab : wt a + wt b ≤ D)
    (v : Space E Z K) (hv : v ∈ s.U K) :
    s.shift φ (a+b) v = s.shift φ a (s.shift φ b v) := by
  induction hv using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨x,hx⟩,rfl⟩ := ht
    have hb : wt b ≤ D := by omega
    have hba : wt (b+a) ≤ D := (wt_two b a).1.trans (by omega)
    rw [add_comm a b,shift_apply,shift_apply,map_smul,shift_apply,s.diff_add hx b a hb hba,
      s.step_add hx b a hb hba,smul_smul,← φ.add,← map_add,add_sub_cancel]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul c x _ hx => rw [map_smul,map_smul,map_smul,hx]

theorem dim (K : Type) [Field K] : finrank K (Space E Z K) ≤ 2 * finrank K (s.U K) := by
  have hl := (vec (E := E) (Z := Z) K).linearIndependent.comp
    (fun x : ↥s.good => x.val) Subtype.val_injective
  change LinearIndependent K (fun x : ↥s.good => vec (E := E) (Z := Z) K x.val) at hl
  rw [U,finrank_span_eq_card hl,Fintype.card_coe,finrank_pi]
  exact s.many
end Stable
end PhaseCheck
