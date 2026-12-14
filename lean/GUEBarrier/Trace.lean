import GUEBarrier.Definitions

noncomputable section
/-! A single eigenbasis is used at each matrix. This gives all mixed
traces at an arbitrary nonnegative shift. -/
namespace GUEBarrier
open Matrix GUEModel Finset
open scoped ComplexConjugate
variable {b : ℕ} {K η t : ℝ}

def basis (x : Space b) : Mat b := ↑(U x)
lemma left_unit (x : Space b) : (basis x)ᴴ * basis x = 1 := Unitary.coe_star_mul_self (U x)
lemma right_unit (x : Space b) : basis x * (basis x)ᴴ = 1 := Unitary.coe_mul_star_self (U x)
def diag (x : Space b) (d : Fin b → ℝ) :=
  Unitary.conjStarAlgAut ℂ (Mat b) (U x) (diagonal (fun i => (d i:ℂ)))

lemma diag_eq (x : Space b) (d : Fin b → ℝ) :
    diag x d = basis x * diagonal (fun i => (d i:ℂ)) * (basis x)ᴴ := rfl

lemma diag_eig (x : Space b) : diag x (eig x) = A x := (A_isHermitian x).spectral_theorem.symm
lemma diag_apply (x : Space b) (d : Fin b → ℝ) (i j) :
    diag x d i j = ∑ k, basis x i k * (d k:ℂ) * conj (basis x j k) := by
  rw [diag_eq,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,conjTranspose_apply,Complex.star_def]

lemma diag_one (x : Space b) : diag x (fun _ => 1) = 1 := by
  rw [diag]
  simp

lemma diag_const (x : Space b) (a : ℝ) : diag x (fun _ => a) = a • (1:Mat b) := by
  have e : diagonal (fun _ : Fin b => (a:ℂ))=a • (1:Mat b) := by
    ext i j
    by_cases hi : i=j <;> simp [hi]
  rw [diag,e,show a • (1:Mat b)=(a:ℂ) • (1:Mat b) from by
    ext i j; simp [Complex.real_smul],map_smul,map_one]

lemma diag_sub (x : Space b) (d e : Fin b → ℝ) : diag x (fun i => d i-e i)=diag x d-diag x e := by
  simp only [diag,← map_sub,diagonal_sub,Complex.ofReal_sub]

lemma diag_mul (x : Space b) (d e : Fin b → ℝ) :
    diag x d * diag x e=diag x (fun i => d i*e i) := by
  simp only [diag,← map_mul,diagonal_mul_diagonal,Complex.ofReal_mul]

lemma diag_pow (x : Space b) (d : Fin b → ℝ) (n : ℕ) :
    diag x d ^ n=diag x (fun i => (d i)^n) := by
  simp only [diag, ← map_pow, Matrix.diagonal_pow, Complex.ofReal_pow]; rfl

lemma diag_trace (x : Space b) (d : Fin b → ℝ) : trace (diag x d) = ((∑ i, d i:ℝ):ℂ) := by
  rw [diag_eq,trace_mul_cycle,left_unit,one_mul,trace_diagonal,Complex.ofReal_sum]

lemma diag_det (x : Space b) (d : Fin b → ℝ) : det (diag x d) = ∏ i, (d i:ℂ) := by
  rw [diag_eq,det_mul,det_mul,mul_right_comm,← det_mul,right_unit,det_one,one_mul,det_diagonal]

lemma P_eq (x : Space b) (t : ℝ) : P x t=diag x (fun i => t-eig x i) := by
  rw [diag_sub,diag_const,diag_eig,P]

lemma det_nonzero {x : Space b} (hu : upper x t) : (P x t).det ≠ 0 := by
  rw [P_eq,diag_det]
  exact prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hu i)).ne'

lemma res_eq {x : Space b} (hu : upper x t) : res x t = diag x (fun i => (t-eig x i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [P_eq,diag_mul]
  have e (i) := mul_inv_cancel₀ (sub_pos.mpr (hu i)).ne'
  simp only [e]
  exact diag_one x

/-! Scalar expressions read from the resolvent without a choice of a
measurable eigenbasis. -/
lemma P_hermitian (x : Space b) (t : ℝ) : (P x t).IsHermitian := by
  exact (Matrix.isHermitian_one.smul (show IsSelfAdjoint t from rfl)).sub (A_isHermitian _)

lemma R_hermitian (K η : ℝ) (x : Space b) : (R K η x).IsHermitian := (P_hermitian x _).inv
lemma res_trace {x : Space b} (hu : upper x t) : trace (res x t) = (sumInv x t:ℂ) := by
  rw [res_eq hu,diag_trace]; rfl

lemma res_left {x : Space b} (hu : upper x t) : res x t * P x t=1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_nonzero hu))

lemma res_right {x : Space b} (hu : upper x t) : P x t * res x t=1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_nonzero hu))
variable (hb : 0<b) (hK : 0<K) (hη : 0≤η)
include hb hK hη

theorem R_eq (x : Space b) : R K η x = diag x (r K η x) := res_eq (upper_shift hb hK hη x)
theorem trace_powers (j : ℕ) (x : Space b) : trace ((R K η x)^j) = (s K η j x:ℂ) := by
  rw [R_eq hb hK hη,diag_pow,diag_trace]
  rfl

theorem trace_real (j : ℕ) (x : Space b) : (trace ((R K η x)^j)).re = s K η j x := by
  rw [trace_powers hb hK hη,Complex.ofReal_re]

theorem trace_joint (j : ℕ) (x : Space b) :
    trace ((R K 0 x)^2*(R K η x)^j) = (joint K η j x:ℂ) := by
  rw [R_eq hb hK (le_refl 0),R_eq hb hK hη,diag_pow,diag_pow,diag_mul,diag_trace]
  rfl

theorem A_mul_R (x : Space b) : A x * R K η x = (z K x+η) • R K η x - 1 := by
  have eq : ((z K x+η) • (1:Mat b)-A x)*R K η x=1 := res_right (upper_shift hb hK hη x)
  rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_iff_eq_add] at eq
  rw [eq,add_sub_cancel_left]

theorem trace_A_R (x : Space b) : (trace (A x * R K η x)).re=(z K x+η)*s K η 1 x - b := by
  have h := trace_real hb hK hη 1 x
  rw [pow_one] at h
  rw [A_mul_R hb hK hη,trace_sub,trace_smul,trace_one,Fintype.card_fin,
    Complex.sub_re,Complex.natCast_re,Complex.smul_re,smul_eq_mul,h]
end GUEBarrier
