import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
/-! The external spectral assumptions are inequalities on a finite
quadratic form. No distributional or asymptotic claims are assumed
about the input array in the deterministic argument. -/
namespace SpectrumCheck
open Finset
open scoped ComplexConjugate InnerProductSpace
open WithLp

abbrev Vec (I : Type) := I → ℂ
abbrev Arr (I R : Type) := I × I → R
variable {I Z : Type} [Fintype I]

def mass (v : Vec I) : ℝ := ∑ i, ‖v i‖^2
def overlap (v w : Vec I) : ℂ := ∑ i, conj (v i) * w i
def energy (A : Arr I ℂ) (v : Vec I) : ℝ := ∑ i, ∑ j, (conj (v i) * A (i,j) * v j).re
def shift [AddCommGroup Z] (h : Arr I Z) (r : I → Z) : Arr I Z :=
  fun e => h e + r e.1 - r e.2

def matrix (A : Arr I ℂ) (ζ : Z → ℂ) (h : Arr I Z) : Arr I ℂ :=
  fun e => A e * ζ (h e)

def close (v w : Vec I) (R : ℝ) : Prop := ∃ c : ℂ, ‖c‖=1 ∧ ∑ i, ‖c * w i - v i‖^2 ≤ R
def agrees (L : ℕ) (h h' : Arr I Z) : Prop :=
  ∃ S : Finset I, S.card ≤ L ∧ ∀ i ∉ S, ∀ j ∉ S, h (i,j)=h' (i,j)

structure Good (A : Arr I ℂ) (v : Vec I) (l g m : ℝ) : Prop where
  unit : mass v=1
  lo : 1 ≤ l
  hi : l ≤ 4
  gap : 0 < g
  bound : 0 ≤ m
  flat : ∀ i, ‖v i‖^2 ≤ m
  top : energy A v=l
  lower : ∀ x, -4*mass x ≤ energy A x
  upper : ∀ x, energy A x ≤ l*mass x - g*(mass x - ‖overlap v x‖^2)

structure Lines [AddCommGroup Z] (ζ : Z → ℂ) (w : Arr I Z → Vec I) : Prop where
  unit : ∀ h, mass (w h)=1
  equiv : ∀ h r, ∃ c : ℂ, ‖c‖=1 ∧
    ∀ i, w (shift h r) i=c*(ζ (r i)*w h i)

/-! Use the Hilbert norm on coordinate arrays via the canonical Euclidean space. -/
def scale (c : ℂ) (x : Vec I) : Vec I := fun i => c*x i
lemma norm_sq (x : Vec I) : ‖toLp 2 x‖^2 = mass x := EuclideanSpace.norm_sq_eq _
lemma inner_overlap (v : EuclideanSpace ℂ I) (y : Vec I) :
    ⟪v, toLp 2 y⟫_ℂ = overlap v.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma mass_nonneg (x : Vec I) : 0 ≤ mass x := (norm_sq x) ▸ sq_nonneg _
lemma scale_mass (c : ℂ) (x : Vec I) : mass (scale c x)=‖c‖^2 * mass x := by
  simp only [mass,scale,norm_mul,mul_pow,mul_sum]

omit [Fintype I] in
lemma scale_sub (c : ℂ) (x y : Vec I) : scale c x - scale c y=scale c (x-y) := by
  exact (smul_sub c x y).symm

lemma distance_eq (x y : Vec I) : mass (x-y) = mass x + mass y - 2 * (overlap y x).re := by
  rw [← norm_sq, WithLp.toLp_sub, norm_sub_rev, norm_sub_sq (𝕜 := ℂ),
    inner_overlap, norm_sq, norm_sq, RCLike.re_eq_complex_re]
  ring

lemma scale_right (c : ℂ) (x y : Vec I) : overlap x (scale c y) = c * overlap x y :=
  dotProduct_smul c (star x) y

lemma cauchy {v : Vec I} (hv : mass v = 1) (x : Vec I) : ‖overlap v x‖^2 ≤ mass x := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 v) (toLp 2 x)
  simpa only [inner_overlap, mul_pow, norm_sq, hv, one_mul] using pow_le_pow_left₀ (norm_nonneg _) h 2

lemma squared_triangle (x y z : Vec I) : mass (x-z) ≤ 2*mass (x-y)+2*mass (y-z) := by
  simp only [← norm_sq, WithLp.toLp_sub]
  have h := norm_add_le (toLp 2 x - toLp 2 y) (toLp 2 y - toLp 2 z)
  rw [sub_add_sub_cancel] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖toLp 2 x - toLp 2 y‖ - ‖toLp 2 y - toLp 2 z‖)]

lemma align (z : ℂ) : ∃ c : ℂ, ‖c‖=1 ∧ c*z=(‖z‖:ℂ) := by
  by_cases hz : z=0
  · exact ⟨1,norm_one,by simp [hz]⟩
  · exact ⟨(‖z‖:ℂ)/z,
      by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hz)],
      div_mul_cancel₀ _ hz⟩

lemma distance_of_overlap {v : Vec I} (hv : mass v=1) {x : Vec I} (hx : mass x ≤ 1) :
    ∃ c : ℂ, ‖c‖=1 ∧ mass (scale c x-v) ≤ 2*(1-‖overlap v x‖^2) := by
  obtain ⟨c,hc,hz⟩ := align (overlap v x)
  refine ⟨c,hc,?_⟩
  rw [distance_eq,scale_mass,hc,one_pow,one_mul,hv,scale_right,hz,Complex.ofReal_re]
  have h₀ := (cauchy hv x).trans hx
  have h₁ : ‖overlap v x‖ ≤ 1 := by nlinarith
  nlinarith [norm_nonneg (overlap v x)]

/-! The deficit below the top eigenvalue is a nonnegative quadratic
form vanishing at v. Its value at v - y equals its value at y. -/
lemma scale_energy (c : ℂ) (A : Arr I ℂ) (x : Vec I) :
    energy A (scale c x) = ‖c‖^2 * energy A x := by
  simp only [energy,scale,mul_sum,map_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show conj c * conj (x i) * A (i,j) * (c*x j) =
      (c*conj c)*(conj (x i)*A (i,j)*x j) by ring,
      Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq]

lemma energy_change (A : Arr I ℂ) (v y : Vec I) (t : ℝ) :
    energy A (scale (t:ℂ) v - y) =
      t^2 * energy A v + t * (energy A (v-y) - energy A v - energy A y) +
      energy A y := by
  simp only [energy,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply,scale,map_sub,map_mul,Complex.conj_ofReal,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im]
  ring

lemma mass_change (v y : Vec I) (t : ℝ) :
    mass (scale (t:ℂ) v-y) =
      t^2 * mass v + t * (mass (v-y)-mass v-mass y) + mass y := by
  rw [distance_eq,distance_eq,scale_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,scale_mass,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

lemma affine_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ b+t*a) : a=0 := by
  by_contra ha
  have ht := h ((-1-b)/a)
  rw [div_mul_cancel₀ _ ha] at ht
  linarith
namespace Good
variable {A : Arr I ℂ} {v : Vec I} {l g m : ℝ} (h : Good A v l g m)
include h

lemma maximum (x : Vec I) : energy A x ≤ l*mass x :=
  (h.upper x).trans (sub_le_self _ (mul_nonneg h.gap.le (sub_nonneg.mpr (cauchy h.unit x))))

lemma deficit (y : Vec I) : l * mass (v-y) - energy A (v-y) = l*mass y-energy A y := by
  apply sub_eq_zero.mp
  apply affine_zero _ (l*mass y-energy A y)
  intro t
  have he := h.maximum (scale (t:ℂ) v - y)
  rw [energy_change,mass_change,h.top,h.unit] at he
  linarith

lemma deletion (y : Vec I) (he : mass (v-y) + mass y=1) : l-12*mass y ≤ energy A (v-y) := by
  have hd := h.deficit y
  rw [show mass (v-y)=1-mass y by linarith] at hd
  nlinarith [h.lower y,mul_le_mul_of_nonneg_right h.hi (mass_nonneg y)]
end Good
end SpectrumCheck
