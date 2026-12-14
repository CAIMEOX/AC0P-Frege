import GUEBarrier.Trace
import GUEBarrier.Definitions
import GUEStein.Stein

noncomputable section
/-! Traces of the directional derivative of a shifted adaptive
resolvent and of the same field multiplied by its barrier. -/
namespace GUEStein
open GUEModel Matrix Finset
open GUEBarrier (R dR dZR slope z s joint R_hermitian trace_powers trace_joint trace_real)
variable {b : ℕ} {K η : ℝ}

lemma square_term {X : Mat b} {c : ℝ} (hx : trace X=(c:ℂ)) :
    (∑ i : Dir b, (trace (H i*(X*H i*X))).re) = c^2 / b := by
  simp only [← Matrix.mul_assoc,← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul]
  rw [sandwich,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul,hx,
    div_mul_eq_mul_div,← sq,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    Complex.div_ofReal_re,Complex.ofReal_re]

lemma slope_sum (Y : Mat b) (hy : Y.IsHermitian) (d : ℝ) :
    ∑ i : Dir b, ((trace (Y*H i)).re/d) • H i = (d⁻¹*(b:ℝ)⁻¹) • Y := by
  simp only [div_eq_inv_mul,mul_smul,← Finset.smul_sum,reconstruct Y hy]

lemma slope_term (hb : 0 < b) (hK : 0 < K) (hη : 0 ≤ η) (x : Space b) (j : ℕ) :
    (∑ i : Dir b, (trace (H i*(slope K x (axis i) • (R K η x)^j))).re) =
    joint K η j x / s K 0 2 x / b := by
  have he (i : Dir b) : H i*(slope K x (axis i) • (R K η x)^j) =
      (((trace ((R K 0 x)^2*H i)).re / (trace ((R K 0 x)^2)).re) • H i) * (R K η x)^j := by
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  simp_rw [he]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Finset.sum_mul,slope_sum _ ((R_hermitian _ _ _).pow _),
    Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,trace_real hb hK le_rfl,
    trace_joint hb hK hη,Complex.ofReal_re]
  ring

theorem div_R (hb : 0 < b) (hK : 0 < K) (hη : 0 ≤ η) (x : Space b) :
    div (dR K η) x = ((s K η 1 x)^2 - joint K η 2 x/s K 0 2 x) / b := by
  have ht := trace_powers hb hK hη 1 x
  rw [pow_one] at ht
  simp only [GUEStein.div,dR,← show ∀ i : Dir b, H i = A (axis i) from fun _ => rfl,
    Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re,sum_sub_distrib]
  rw [square_term ht, slope_term hb hK hη,sub_div]

theorem div_ZR (hb : 0 < b) (hK : 0 < K) (x : Space b) :
    div (dZR K 0) x =
      (joint K 0 1 x/s K 0 2 x+z K x*((s K 0 1 x)^2-joint K 0 2 x/s K 0 2 x))/b := by
  have ht := slope_term hb hK (le_refl 0) x 1
  simp only [pow_one] at ht
  unfold GUEStein.div dZR
  simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re,sum_add_distrib]
  rw [ht]
  have h₁ (i : Dir b) : (trace (H i*(z K x • dR K 0 x (axis i)))).re =
      z K x * (trace (H i * dR K 0 x (axis i))).re := by
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]
  simp_rw [h₁]
  rw [← mul_sum,← GUEStein.div,div_R hb hK le_rfl,add_div,mul_div_assoc]

/-! Zero-mean identities. All integrability requirements for the residual
fields follow from their equality to an integrable difference. -/
open MeasureTheory ProbabilityTheory
open GUEBarrier (h j trace_A_R)
open scoped Matrix.Norms.Elementwise

lemma centered {F : Space b → Mat b} {dF : Space b → Space b → Mat b}
    (sm : Smooth F dF) (r : Space b → ℝ) (eq : ∀ x, r x = (lhs F x-div dF x)/b) :
    Integrable r (stdGaussian (Space b)) ∧
      (∫ x, r x ∂stdGaussian (Space b))=0 := by
  have hs := stein sm
  unfold Formula at hs
  rw [show r = _ from funext eq]
  refine ⟨(sm.integrable_lhs.sub sm.integrable_div).div_const _,?_⟩
  rw [integral_div,integral_sub sm.integrable_lhs sm.integrable_div,hs,sub_self,zero_div]

theorem h_zero_of_smooth (hb : 0 < b) (hK : 0 < K) (hη : 0 ≤ η)
    (sm : Smooth (R (b:=b) K η) (dR K η)) :
    Integrable (h (b:=b) K η) (stdGaussian (Space b)) ∧
      (∫ x, h K η x ∂stdGaussian (Space b))=0 := by
  apply centered sm
  intro x
  rw [lhs,trace_A_R hb hK hη,div_R hb hK hη]
  rfl

theorem j_zero_of_smooth (hb : 0 < b) (hK : 0 < K)
    (sm : Smooth (fun x : Space b => z K x • R K 0 x) (dZR K 0)) :
    Integrable (j (b:=b) K) (stdGaussian (Space b)) ∧
      (∫ x, j K x ∂stdGaussian (Space b))=0 := by
  apply centered sm
  intro x
  rw [lhs,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,
    trace_A_R hb hK le_rfl,add_zero,div_ZR hb hK]
  rfl
end GUEStein
