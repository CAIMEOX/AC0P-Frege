import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Matrix.Hermitian
import SpectrumCheck.Core

noncomputable section
/-! A normalized Hermitian Gaussian matrix from a standard real Gaussian
on the ambient space of complex square matrices. -/
namespace GUEModel
open Matrix
open scoped ComplexConjugate

abbrev Space (b : ℕ) := EuclideanSpace ℂ (Fin b × Fin b)
variable {b : ℕ}

def A (x : Space b) : Matrix (Fin b) (Fin b) ℂ :=
  Matrix.of fun i j => (x (i,j) + conj (x (j,i))) / (2 * (Real.sqrt b : ℂ))

@[simp] theorem A_apply (x : Space b) (i j : Fin b) :
    A x i j = (x (i,j) + conj (x (j,i))) / (2 * (Real.sqrt b : ℂ)) := rfl

theorem A_isHermitian (x : Space b) : (A x).IsHermitian := by
  ext i j
  simp [add_comm]

/-! Unitary conjugation and entrywise Hermitian phase changes are
real isometries on the source space. No density formula is needed. -/
open MeasureTheory ProbabilityTheory WithLp SpectrumCheck

abbrev Mat (b : ℕ) := Matrix (Fin b) (Fin b) ℂ
abbrev V (b : ℕ) := Vec (Fin b)
def arr (x : Space b) : Arr (Fin b) ℂ := fun e => A x e.1 e.2
lemma overlap_mat (w u : V b) : overlap w u = star w ⬝ᵥ u := rfl
lemma energy_mat (x : Space b) (u : V b) : energy (arr x) u = (overlap u (A x *ᵥ u)).re := by
  rw [overlap_mat, dot_mulVec_eq_sum_sum, Finset.sum_comm]
  simp only [Complex.re_sum]
  rfl

def raw (x : Space b) : Mat b := Matrix.of fun i j => x (i,j)
@[simp] lemma raw_apply (x : Space b) (i j : Fin b) : raw x i j = x (i,j) := rfl
def pack (B : Mat b) : Space b := toLp 2 fun e => B e.1 e.2
@[simp] lemma raw_pack (B : Mat b) : raw (pack B) = B := rfl
@[simp] lemma raw_add (x y : Space b) : raw (x+y) = raw x + raw y := rfl
@[simp] lemma raw_smul (c : ℝ) (x : Space b) : raw (c • x) = c • raw x := rfl
@[simp] lemma pack_add (B C : Mat b) : pack (B+C) = pack B + pack C := rfl
@[simp] lemma pack_smul (c : ℝ) (B : Mat b) : pack (c • B) = c • pack B := rfl
lemma A_formula (x : Space b) : A x = (2 * (Real.sqrt b : ℂ))⁻¹ • (raw x + (raw x)ᴴ) := by
  ext i j
  simp [div_eq_mul_inv, mul_comm]

theorem continuous_A : Continuous (A (b := b)) := by
  apply continuous_matrix
  intro i j
  simp only [A_apply]
  fun_prop

lemma trace_raw (x : Space b) : Matrix.trace (raw x * (raw x)ᴴ) = (↑(‖x‖^2) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [Matrix.trace, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def rotate (U : Mat b) (x : Space b) : Space b := pack (U * raw x * Uᴴ)
lemma A_rotate (U : Mat b) (x : Space b) : A (rotate U x) = U * A x * Uᴴ := by
  rw [A_formula, A_formula]
  simp only [rotate, raw_pack, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

def rotateIso (U : Mat b) (hU : Uᴴ * U = 1) : Space b →ₗᵢ[ℝ] Space b where
  toFun := rotate U
  map_add' := by intro x y; simp [rotate, mul_add, add_mul]
  map_smul' := by intro c x; simp [rotate]
  norm_map' := by
    intro x
    have hh : ‖rotate U x‖^2 = ‖x‖^2 := by
      apply Complex.ofReal_injective
      rw [← trace_raw, ← trace_raw]
      simp only [rotate, raw_pack, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * raw x), hU,
        Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU,
        Matrix.one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem rotate_preserving (U : Mat b) (hU : Uᴴ * U = 1) :
    MeasurePreserving (rotate U) (stdGaussian (Space b)) (stdGaussian (Space b)) :=
  ⟨(rotateIso U hU).continuous.measurable,
    stdGaussian_map ((rotateIso U hU).toLinearIsometryEquiv rfl)⟩

def phase (z : Fin b × Fin b → ℂ) (x : Space b) : Space b := toLp 2 fun e => x e * z e
def phaseIso (z : Fin b × Fin b → ℂ) (hz : ∀ e, ‖z e‖=1) :
    Space b →ₗᵢ[ℝ] Space b where
  toFun := phase z
  map_add' := by intro x y; ext e; simp [phase, add_mul]
  map_smul' := by intro c x; ext e; simp [phase, mul_assoc]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq, phase, hz]

theorem phase_preserving (z : Fin b × Fin b → ℂ) (hz : ∀ e, ‖z e‖=1) :
    MeasurePreserving (phase z) (stdGaussian (Space b)) (stdGaussian (Space b)) :=
  ⟨(phaseIso z hz).continuous.measurable,
    stdGaussian_map ((phaseIso z hz).toLinearIsometryEquiv rfl)⟩

lemma A_phase (z : Fin b × Fin b → ℂ) (hs : ∀ i j, conj (z (j,i)) = z (i,j))
    (x : Space b) (i j : Fin b) :
    A (phase z x) i j = A x i j * z (i,j) := by
  simp only [A_apply, phase, map_mul, hs]
  ring

@[simp] lemma A_neg (x : Space b) : A (-x) = - A x := by
  ext i j
  simp only [A_apply, PiLp.neg_apply, map_neg, Matrix.neg_apply]
  ring

theorem neg_preserving (b : ℕ) :
    MeasurePreserving (fun x : Space b => -x) (stdGaussian (Space b)) (stdGaussian (Space b)) := by
  have e : phase (b := b) (fun _ => -1) = fun x : Space b => -x := by
    ext x i
    simp [phase]
  rw [← e]
  exact phase_preserving _ (by simp)

theorem integral_abs_dual (L : StrongDual ℝ (Space b)) (hL : ‖L‖ ≤ 1) :
    (∫ x, |L x| ∂stdGaussian (Space b)) ≤ 1 := by
  have h : MemLp L 2 (stdGaussian (Space b)) := IsGaussian.memLp_two_id.continuousLinearMap_comp L
  have h₂ := variance_dual_stdGaussian L
  rw [variance_of_integral_eq_zero h.aemeasurable (integral_strongDual_stdGaussian L)] at h₂
  have hi := (h.integrable (by norm_num)).abs
  have h₃ := integral_mono (hi.const_mul 2) (h.integrable_sq.add (integrable_const (1:ℝ)))
    (show (fun x => 2 * |L x|) ≤ (fun x => L x ^ 2 + 1) from
      fun x => by nlinarith [sq_nonneg (|L x|-1),sq_abs (L x)])
  simp only [Pi.add_apply] at h₃
  rw [integral_const_mul, integral_add h.integrable_sq (integrable_const _), h₂,
    integral_const, probReal_univ, one_smul] at h₃
  nlinarith [norm_nonneg L]

lemma A_diag_re (x : Space b) (i : Fin b) : (A x i i).re = (x (i,i)).re / Real.sqrt b := by
  rw [A_apply, show (2:ℂ) * (Real.sqrt b : ℂ) = ↑(2 * Real.sqrt b) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.add_re, Complex.conj_re]
  rw [← two_mul, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem integral_abs_diag (i : Fin b) :
    (∫ x : Space b, |(A x i i).re| ∂stdGaussian (Space b)) ≤ 1/Real.sqrt b := by
  let L : StrongDual ℝ (Space b) :=
    Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (i,i)).restrictScalars ℝ)
  have hn : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (x (i,i))).trans (PiLp.norm_apply_le x _)
  simp_rw [A_diag_re, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_div]
  exact div_le_div_of_nonneg_right (integral_abs_dual L hn) (by positivity)
end GUEModel
