import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import ModFrege.Ports
import SpectrumCheck.Core

noncomputable section
/-! Recovering phases modulo q-th roots of unity. The chosen root need
not be continuous: its distance to one is controlled on the unit circle. -/
namespace PhaseCheck
open Finset
open scoped Classical

structure Roots (Z : Type) [Field Z] [Fintype Z] where
  ζ : Z → ℂ
  add : ∀ a b, ζ (a+b) = ζ a * ζ b
  unit : ∀ a, ‖ζ a‖=1
  period : ∀ a, ζ a ^ Fintype.card Z = 1
  full : ∀ t : ℂ, t ^ Fintype.card Z = 1 → ∃ z, ζ z = t
  inj : Function.Injective ζ
namespace Roots
variable {Z : Type} [Field Z] [Fintype Z] (r : Roots Z)

lemma zero : r.ζ 0 = 1 := by
  have h : r.ζ 0 ≠ 0 := norm_ne_zero_iff.mp ((r.unit 0).trans_ne one_ne_zero)
  apply mul_left_cancel₀ h
  rw [← r.add,add_zero,mul_one]

lemma inv (j : Z) : r.ζ j * r.ζ (-j) = 1 := by rw [← r.add,add_neg_cancel,r.zero]

def standard (q : ℕ) [Fact q.Prime] : Roots (ZMod q) := by
  let z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / q)
  have h : q ≠ 0 := (Fact.out : Nat.Prime q).ne_zero
  have hp : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp _ h
  have hm (i : ℕ) : z^(i%q) = z^i := by simpa only [← hp.eq_orderOf] using pow_mod_orderOf z i
  refine ⟨fun x => z^x.val,?_,?_,?_,?_,?_⟩
  · intro a b; rw [ZMod.val_add,hm,pow_add]
  · intro a; rw [norm_pow,hp.norm'_eq_one h,one_pow]
  · intro a; rw [ZMod.card,← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]
  · intro t ht
    rw [ZMod.card] at ht
    obtain ⟨i,hi,he⟩ := hp.eq_pow_of_pow_eq_one ht
    exact ⟨(i:ZMod q),by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,he]⟩
  · intro x y hxy; exact ZMod.val_injective _ (hp.pow_inj x.val_lt y.val_lt hxy)
end Roots

def rootAngle (q : ℕ) (x : ℂ) := Complex.exp (((x.arg / q : ℝ) : ℂ) * Complex.I)
@[simp] lemma root_unit (q : ℕ) (x : ℂ) : ‖rootAngle q x‖=1 := Complex.norm_exp_ofReal_mul_I _
lemma root_pow {q : ℕ} (hq : 0 < q) {x : ℂ} (hx : ‖x‖=1) : rootAngle q x ^ q=x := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [rootAngle,← Complex.exp_nat_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    ← mul_assoc,mul_div_cancel₀ _ hq']
  simpa only [hx,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I x

lemma unit_ne {x : ℂ} (h : ‖x‖=1) : x ≠ 0 := fun he => by
  rw [he,norm_zero] at h
  exact zero_ne_one h

lemma norm_dist_one {x : ℂ} (hx : ‖x‖=1) : ‖x-1‖^2 = 1+1-2*x.re := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hx]
  simp

lemma root_close {q : ℕ} (hq : 0 < q) {x : ℂ} (hx : ‖x‖=1) : ‖rootAngle q x-1‖ ≤ ‖x-1‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_dist_one (root_unit _ _),norm_dist_one hx]
  have hlo : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (x.arg / q))
    (Complex.abs_arg_le_pi x)
    (by rw [abs_div,Nat.abs_cast]; exact div_le_self (abs_nonneg _) hlo)
  rw [Real.cos_abs,Real.cos_abs,Complex.cos_arg (unit_ne hx),hx,div_one] at h
  rw [rootAngle,Complex.exp_ofReal_mul_I_re]
  linarith
namespace Roots
variable {Z : Type} [Field Z] [Fintype Z] (r : Roots Z)

lemma quotient_close {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    ∃ j, ‖x-r.ζ j*y‖ ≤ ‖x^Fintype.card Z-y^Fintype.card Z‖ := by
  let q := Fintype.card Z
  let a := x/y
  have hq : 0 < q := Fintype.card_pos
  have ha : ‖a^q‖=1 := by rw [norm_pow,show ‖a‖=1 by rw [show a=x/y by rfl,norm_div,hx,hy,div_one],one_pow]
  let u := rootAngle q (a^q)
  have hu : ‖u‖=1 := root_unit _ _
  obtain ⟨j,hj⟩ := r.full (a/u) (by
    change (a/u)^q=1
    rw [div_pow,show u^q=a^q from root_pow hq ha,div_self (unit_ne ha)])
  have hj' : x=r.ζ j*u*y := by
    rw [hj,div_mul_cancel₀ _ (unit_ne hu),show a=x/y by rfl,div_mul_cancel₀ _ (unit_ne hy)]
  refine ⟨j,?_⟩
  calc
    _ = ‖u-1‖ := by
      rw [show x-r.ζ j*y=(r.ζ j*(u-1))*y by rw [hj']; ring,
        norm_mul,norm_mul,r.unit,hy,one_mul,mul_one]
    _ ≤ ‖a^q-1‖ := root_close hq ha
    _ = _ := by
      rw [show a=x/y by rfl,div_pow,div_sub_one (pow_ne_zero q (unit_ne hy)),
        norm_div,norm_pow,hy,one_pow,div_one]
end Roots

open SpectrumCheck
variable {I Z : Type} [Fintype I] [Field Z] [Fintype Z]

def phasePower (q : ℕ) (x : ℂ) : ℂ := (‖x‖ : ℂ) * (x/(‖x‖:ℂ))^q
theorem phasePower_mul (q : ℕ) (z x : ℂ) (hz : ‖z‖=1) :
    phasePower q (z*x) = z^q * phasePower q x := by
  rw [phasePower,phasePower,norm_mul,hz,one_mul,mul_div_assoc,mul_pow]
  ring

def anchor (q : ℕ) (α x : Vec I) : ℂ := ∑ i, α i * phasePower q (x i)
def turn (q : ℕ) (x : ℂ) : ℂ := rootAngle q ((‖x‖:ℂ) / x)
@[simp] lemma turn_unit (q : ℕ) (x : ℂ) : ‖turn q x‖=1 := root_unit _ _
lemma turn_pos {x : ℂ} (hx : x ≠ 0) {q : ℕ} (hq : 0 < q) : (turn q x)^q * x = (‖x‖:ℂ) := by
  have hn : ‖(‖x‖:ℂ)/x‖=1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hx)]
  rw [turn,root_pow hq hn,div_mul_cancel₀ _ hx]

lemma phase_difference {u v a b : ℂ} (hu : ‖u‖=1) (ha : u*a=(‖a‖:ℂ)) (hb : v*b=(‖b‖:ℂ)) :
    ‖u-v‖*‖b‖ ≤ 2*‖a-b‖ := by
  calc
    _ = ‖u*(b-a)+((‖a‖:ℂ)-(‖b‖:ℂ))‖ := by
      rw [← norm_mul,← ha,← hb]
      ring_nf
    _ ≤ ‖u*(b-a)‖ + ‖(‖a‖:ℂ)-(‖b‖:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,hu,one_mul,norm_sub_rev b a,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,two_mul]
      exact add_le_add le_rfl (abs_norm_sub_norm_le a b)
namespace Roots
variable (r : Roots Z)
local notation "q" => Fintype.card Z

lemma anchor_cov {u : ℂ} (hu : ‖u‖=1) (α x : Vec I) (g : I → Z) :
    anchor q α (fun i => u*(r.ζ (g i)*x i)) = u^q * anchor q α x := by
  rw [anchor,anchor,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [phasePower_mul _ _ _ hu,phasePower_mul _ _ _ (r.unit _),r.period,one_mul]
  ring

lemma anchored {u : ℂ} (hu : ‖u‖=1) (α x : Vec I) (g : I → Z) (hx : anchor q α x ≠ 0) :
    (turn q (anchor q α (fun i => u*(r.ζ (g i)*x i))) * u)^q *
      anchor q α x = (‖anchor q α x‖:ℂ) := by
  rw [mul_pow,mul_assoc,anchor_cov r hu]
  have h₁ := turn_pos (mul_ne_zero (pow_ne_zero q (unit_ne hu)) hx) (Fintype.card_pos (α := Z))
  rwa [norm_mul,norm_pow,hu,one_pow,one_mul] at h₁

lemma anchor_close (α x v : Vec I) (g : I → Z) {u : ℂ} (hu : ‖u‖=1)
    (hv : anchor q α v ≠ 0) (hx : anchor q α x ≠ 0) {κ : ℝ}
    (he : 2*‖anchor q α x-anchor q α v‖ ≤ κ*‖anchor q α v‖) :
    ∃ j, ‖turn q (anchor q α (fun i => u*(r.ζ (g i)*x i))) * u -
        r.ζ j * turn q (anchor q α v)‖ ≤ κ := by
  let t := turn q (anchor q α (fun i => u*(r.ζ (g i)*x i))) * u
  have ht : ‖t‖=1 := by simp [t,hu]
  obtain ⟨j,hj⟩ := r.quotient_close ht (turn_unit q (anchor q α v))
  refine ⟨j,hj.trans ?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
  exact (phase_difference (by rw [norm_pow,ht,one_pow])
    (r.anchored hu α x g hx) (turn_pos hv (Fintype.card_pos (α:=Z)))).trans he

def rotated (Z : Type) [Fintype Z] (α v : Vec I) : Vec I :=
  fun i => turn (Fintype.card Z) (anchor (Fintype.card Z) α v) * v i

lemma estimate (α x v y : Vec I) (g : I → Z) {u : ℂ} (hu : ‖u‖=1)
    (hy : ∀ i, y i = u*(r.ζ (g i)*x i)) (hv1 : mass v=1)
    (hv : anchor q α v ≠ 0) (hx : anchor q α x ≠ 0) {κ R : ℝ}
    (he : 2*‖anchor q α x-anchor q α v‖ ≤ κ*‖anchor q α v‖) (hd : ∑ i, ‖x i - v i‖^2 ≤ R) :
    ∃ j, ∑ i, ‖rotated Z α y i - r.ζ (g i+j) * rotated Z α v i‖^2 ≤
      2*R+2*κ^2 := by
  obtain ⟨j,hj⟩ := r.anchor_close α x v g hu hv hx he
  rw [← show y=(fun i => u*(r.ζ (g i)*x i)) from funext hy] at hj
  let t := turn q (anchor q α y)*u
  let t' := r.ζ j * turn q (anchor q α v)
  have ht : ‖t‖=1 := by simp [t,hu]
  change ‖t-t'‖ ≤ κ at hj
  refine ⟨j,?_⟩
  calc
    _ ≤ ∑ i, (2*‖x i-v i‖^2+(2*κ^2)*‖v i‖^2) := by
      refine sum_le_sum fun i _ => ?_
      have h :
          rotated Z α y i - r.ζ (g i+j)*rotated Z α v i =
          r.ζ (g i)*(t*(x i-v i)+(t-t')*v i) := by
        rw [rotated,rotated,hy,r.add]
        unfold t t'
        ring
      rw [h,norm_mul,r.unit,one_mul]
      have ht1 := norm_add_le (t*(x i-v i)) ((t-t')*v i)
      rw [norm_mul t (x i-v i),ht,one_mul,norm_mul (t-t') (v i)] at ht1
      have ht2 := ht1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hj (norm_nonneg _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) ht2 2).trans ?_
      nlinarith [sq_nonneg (‖x i-v i‖ - κ * ‖v i‖)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,show ∑ i, ‖v i‖^2 = 1 from hv1,mul_one]
      linarith
end Roots
end PhaseCheck
