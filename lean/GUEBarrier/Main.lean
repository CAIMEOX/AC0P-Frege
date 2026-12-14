import Mathlib.Algebra.Order.Chebyshev
import GUEBarrier.Derivative
import GUEStein.Barrier

noncomputable section
/-! Coordinate bounds uniform in the ambient matrix. -/
namespace GUEBarrier
open GUEModel Matrix Finset
open scoped ComplexConjugate
variable {b : ℕ} {K η : ℝ}

def Uniform (F : Space b → Mat b) := ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Space b) i j, ‖F x i j‖ ≤ C
def UniformScalar (f : Space b → ℝ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C
def Growth (F : Space b → Mat b) := ∃ C : ℝ, ∀ x i j, ‖F x i j‖ ≤ C*(1+‖x‖)
variable {F G : Space b → Mat b} {f : Space b → ℝ}

lemma Uniform.mul (h : Uniform F) (k : Uniform G) : Uniform (fun x => F x*G x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  refine ⟨b*(C*D),by positivity,?_⟩
  intro x i j
  dsimp only
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul univ _ (C*D) ?_).trans_eq (by simp [nsmul_eq_mul])
  intro l _
  rw [norm_mul]
  exact mul_le_mul (h x i l) (k x l j) (norm_nonneg _) hC

lemma Uniform.sub (h : Uniform F) (k : Uniform G) : Uniform (fun x => F x-G x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := k
  exact ⟨C+D,by positivity,fun x i j =>
    (norm_sub_le _ _).trans (add_le_add (h x i j) (k x i j))⟩

lemma Uniform.pow2 (h : Uniform F) : Uniform (fun x => F x^2) := by
  simp only [pow_two]
  exact h.mul h

lemma Uniform.traced (h : Uniform F) : UniformScalar (fun x => (trace (F x)).re) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨b*C,by positivity,fun x => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [Matrix.trace]
  exact (norm_sum_le _ _).trans
    ((sum_le_card_nsmul univ _ C (fun i _ => h _ i i)).trans_eq (by simp [nsmul_eq_mul]))

lemma Uniform.smul (h : Uniform F) (h₀ : UniformScalar f) : Uniform (fun x => f x • F x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,k⟩ := h₀
  refine ⟨D*C,by positivity,fun x i j => ?_⟩
  dsimp only
  rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (k _) (h _ _ _) (norm_nonneg _) hD

lemma Uniform.growth (h : Uniform F) : Growth F := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,fun x i j => (h x i j).trans
    (le_mul_of_one_le_right hC (le_add_of_nonneg_right (norm_nonneg _)))⟩

lemma Growth.add (h : Growth F) (g : Growth G) : Growth (fun x => F x + G x) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D,fun x i j => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h _ _ _) (g _ _ _))

lemma Uniform.weight (hb : 0<b) (hK : 0<K) (h : Uniform F) : Growth (fun x => z K x • F x) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := z_growth hb hK
  refine ⟨C*D,fun x i j => ?_⟩
  dsimp only
  rw [Matrix.smul_apply,norm_smul,Real.norm_eq_abs,mul_comm,mul_assoc C]
  exact mul_le_mul (h _ _ _) (g _) (abs_nonneg _) hC

theorem denominator (hb : 0<b) (hK : 0<K) (x : Space b) : (b:ℝ)*K^2 ≤ s K 0 2 x := by
  have hm : (∑ i, r K 0 x i) = b*K := by simpa [s] using s_one hb hK x
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := r K 0 x)
  rw [hm, card_univ, Fintype.card_fin, mul_pow, sq (b:ℝ), mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity : (0:ℝ) < b)

theorem uniform_A (hb : 0<b) (u : Space b) :
    Uniform (fun _ : Space b => A u) := ⟨‖u‖,norm_nonneg _,fun _ => A_bound hb _⟩

theorem uniform_R (hb : 0<b) (hK : 0<K) (hη : 0 ≤ η) : Uniform (R (b:=b) K η) := by
  refine ⟨(b:ℝ)*b*K,by positivity,fun x i j => ?_⟩
  rw [R_eq hb hK hη,diag_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul univ _ (b*K) ?_).trans_eq (by simp [nsmul_eq_mul,mul_assoc])
  intro l _
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (r_pos hb hK hη _ _)]
  apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (r_pos hb hK hη x l).le) (entry_le x j l)).trans
  exact (mul_le_of_le_one_left (r_pos hb hK hη x l).le (entry_le x i l)).trans
    (r_le hb hK hη x l)

theorem uniform_slope (hb : 0<b) (hK : 0<K) (u : Space b) :
    UniformScalar (fun x => slope K x u) := by
  obtain ⟨C,hC,hu⟩ := ((uniform_R hb hK le_rfl).pow2.mul (uniform_A hb u)).traced
  have low : 0 < (b:ℝ)*K^2 := by positivity
  refine ⟨C/(b*K^2),by positivity,fun x => ?_⟩
  dsimp only [slope]
  rw [trace_real hb hK le_rfl,abs_div,abs_of_pos (s_pos hb hK le_rfl _ x)]
  exact div_le_div₀ hC (hu x) low (denominator hb hK x)

theorem uniform_dR (hb : 0<b) (hK : 0<K) (hη : 0≤η) (u : Space b) :
    Uniform (fun x => dR K η x u) := by
  have h := uniform_R hb hK hη
  exact ((h.mul (uniform_A hb u)).mul h).sub (h.pow2.smul (uniform_slope hb hK u))

theorem growth_dZR (hb : 0<b) (hK : 0<K) (hη : 0≤η) (u : Space b) :
    Growth (fun x => dZR K η x u) :=
  ((uniform_R hb hK hη).smul (uniform_slope hb hK u)).growth.add
    ((uniform_dR hb hK hη u).weight hb hK)

/-! Gaussian integration by parts at any positive barrier level, with
any nonnegative shift. No regularity of ordered eigenvalues is assumed. -/
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

theorem smooth_R (hb : 0<b) (hK : 0<K) (hη : 0≤η) : GUEStein.Smooth (R (b:=b) K η) (dR K η) where
  cont := continuous_R hb hK hη
  deriv := hasDerivAt_R hb hK hη
  dcont := continuous_dR hb hK hη
  coeff := (uniform_R hb hK hη).growth
  slope u := (uniform_dR hb hK hη u).growth

theorem smooth_zR (hb : 0<b) (hK : 0<K) (hη : 0≤η) :
    GUEStein.Smooth (fun x : Space b => z K x • R K η x) (dZR K η) where
  cont := (continuous_z hb hK).smul (continuous_R hb hK hη)
  deriv := hasDerivAt_zR hb hK hη
  dcont := continuous_dZR hb hK hη
  coeff := (uniform_R hb hK hη).weight hb hK
  slope := growth_dZR hb hK hη

theorem h_zero (hb : 0<b) (hK : 0<K) (hη : 0≤η) :
    Integrable (h (b:=b) K η) (stdGaussian (Space b)) ∧
      (∫ x, h K η x ∂stdGaussian (Space b))=0 :=
  GUEStein.h_zero_of_smooth hb hK hη (smooth_R hb hK hη)

theorem j_zero (hb : 0<b) (hK : 0<K) : Integrable (j (b:=b) K) (stdGaussian (Space b)) ∧
      (∫ x, j K x ∂stdGaussian (Space b))=0 :=
  GUEStein.j_zero_of_smooth hb hK (smooth_zR hb hK le_rfl)
end GUEBarrier
