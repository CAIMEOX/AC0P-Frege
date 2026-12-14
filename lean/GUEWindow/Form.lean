import Mathlib.Tactic.Positivity
import GUEBarrier.Definitions
import GUEModel.Invariant
import SpectrumCheck.Core

noncomputable section
/-! Passing from individual eigenvalues, in arbitrary index order,
to the quadratic-form bounds used for deletion and rounding. -/
namespace GUEWindow
open GUEModel GUEBarrier SpectrumCheck Matrix Finset WithLp
open scoped ComplexConjugate InnerProductSpace
variable {b : ℕ}

abbrev basis (x : Space b) := (A_isHermitian x).eigenvectorBasis
abbrev col (x : Space b) (i : Fin b) := (basis x i).ofLp
lemma energy_eq (x : Space b) (y : Fin b → ℂ) :
    energy (arr x) y = (star y ⬝ᵥ (A x *ᵥ y)).re := energy_mat x y

lemma energy_top (x : Space b) (i : Fin b) : energy (arr x) (col x i) = eig x i := by
  rw [energy_eq, eig, (A_isHermitian x).eigenvalues_eq, RCLike.re_eq_complex_re]

lemma unit_col (x : Space b) (i : Fin b) : mass (col x i) = 1 := by
  unfold mass col
  rw [← EuclideanSpace.norm_sq_eq, (basis x).orthonormal.1 i, one_pow]

lemma parseval (x : Space b) (y : Fin b → ℂ) : ∑ j, ‖overlap (col x j) y‖^2 = mass y := by
  simpa only [col, inner_overlap, norm_sq]
    using (basis x).sum_sq_norm_inner_right (toLp 2 y)

lemma prod_energy (x : Space b) (y : Fin b → ℂ) :
    energy (arr x) y = ∑ j, eig x j * ‖overlap (col x j) y‖^2 := by
  let w := toLp 2 y
  let T := Matrix.toEuclideanLin (A x)
  have symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (A_isHermitian x)
  have hf (i : Fin b) : T (basis x i) = (eig x i : ℂ) • basis x i := by
    apply WithLp.ofLp_injective
    change (A x *ᵥ col x i) = _
    rw [col,basis,(A_isHermitian x).mulVec_eigenvectorBasis]
    ext j
    simp [eig, Complex.real_smul]
  have he : energy (arr x) y = (⟪w,T w⟫_ℂ).re := by
    rw [energy_eq,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [he, ← (basis x).sum_inner_mul_inner,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← symm, hf, inner_smul_left, ← inner_conj_symm]
  change (conj (⟪basis x i,w⟫_ℂ) *
    (conj (eig x i : ℂ)*⟪basis x i,w⟫_ℂ)).re = _
  rw [Complex.conj_ofReal, mul_comm, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp [w, col, inner_overlap]

lemma energy_le (x : Space b) (y : Fin b → ℂ) (l : ℝ) (h : ∀ i, eig x i ≤ l) :
    energy (arr x) y ≤ l * mass y := by
  rw [prod_energy,← parseval x,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

lemma diag_le (x : Space b) (l : ℝ) (h : ∀ i, eig x i ≤ l) (i : Fin b) : (A x i i).re ≤ l := by
  simpa [energy,arr,mass,Pi.single_apply,apply_ite,ite_mul,mul_ite,ite_pow] using
    energy_le x (Pi.single i 1) l h

lemma energy_gap (x : Space b) (y : Fin b → ℂ) (i : Fin b) (g : ℝ)
    (sep : ∀ j, j ≠ i → eig x j ≤ eig x i - g) :
    energy (arr x) y ≤ eig x i * mass y -
      g * (mass y - ‖overlap (col x i) y‖^2) := by
  let v := fun j => ‖overlap (col x j) y‖^2
  have e : ∑ j, v j = mass y := parseval x y
  have e' : ∑ j ∈ univ.erase i, v j = mass y - v i := by
    rw [sum_erase_eq_sub (mem_univ i),e]
  have h : ∑ j ∈ univ.erase i, eig x j * v j ≤
      (eig x i - g) * (mass y - v i) := by
    rw [← e', Finset.mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (sep j (mem_erase.mp hj).1) (sq_nonneg _)
  rw [sum_erase_eq_sub (mem_univ i)] at h
  rw [prod_energy]
  dsimp [v] at h
  linarith

def Regular (x : Space b) (g : ℝ) := ∃ v l, Good (arr x) v l g 1
lemma spectral (x : Space b) (i : Fin b) (g : ℝ) (lo : 1 ≤ eig x i) (hi : eig x i ≤ 4)
    (neg : ∀ j, eig (-x) j ≤ 4) (pos : 0 < g) (sep : ∀ j, j ≠ i → eig x j ≤ eig x i - g) :
    Regular x g := by
  refine ⟨col x i, eig x i, unit_col x i,lo,hi,pos,zero_le_one,?_,
    energy_top x i,?_,fun y => energy_gap x y i g sep⟩
  · intro j
    have eq := unit_col x i
    exact (single_le_sum (f:=fun j => ‖col x i j‖^2)
      (fun j _ => sq_nonneg _) (mem_univ j)).trans_eq eq
  · intro y
    have h := energy_le (-x) y 4 neg
    have e : energy (arr (-x)) y = -energy (arr x) y := by
      rw [energy_eq,energy_eq,A_neg,neg_mulVec,dotProduct_neg,Complex.neg_re]
    rw [e] at h
    linarith
end GUEWindow
