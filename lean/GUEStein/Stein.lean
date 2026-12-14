import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import GUEStein.Coordinates

noncomputable section
/-! One-dimensional Stein identity from integration by parts for
integrable products. No unproved boundary limits are used. -/
namespace GUEStein
open MeasureTheory ProbabilityTheory

lemma derivative_density (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  simp only [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one]
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹)
  convert h using 1
  · funext t; simp [gaussianPDFReal]
  · simp; ring

lemma weighted {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x*f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))] at hf
  simpa only [smul_eq_mul,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]
    using hf

theorem scalar {f df : ℝ → ℝ} (deriv : ∀ x, HasDerivAt f (df x) x)
    (hf : Integrable f (gaussianReal 0 1)) (hx : Integrable (fun x => x * f x) (gaussianReal 0 1))
    (hd : Integrable df (gaussianReal 0 1)) :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, df x ∂gaussianReal 0 1 := by
  let d := fun x => -x*gaussianPDFReal 0 1 x
  have eq : d * f = -(fun x => gaussianPDFReal 0 1 x * (x * f x)) := by
    funext x; simp only [d,Pi.mul_apply,Pi.neg_apply]; ring
  have h₀ : Integrable (d*f) := by rw [eq]; exact (weighted hx).neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u:=gaussianPDFReal 0 1)
    (u':=d) (v:=f) (v':=df) (fun x _ => derivative_density x) (fun x _ => deriv x)
    (weighted hd) h₀ (weighted hf)
  have he (x : ℝ) : d x*f x = -(gaussianPDFReal 0 1 x*(x*f x)) := congrFun eq x
  simp only [he,integral_neg,neg_neg] at h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact h.symm

/-! Resampling the projection on one unit direction and keeping the
orthogonal residual gives the original standard Gaussian law. -/
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def perp (e x : E) := x - inner ℝ e x • e
def redraw (e : E) (p : E × ℝ) := perp e p.1 + p.2 • e
lemma redraw_inner (e x : E) (t : ℝ) (he : ‖e‖=1) : inner ℝ e (redraw e (x,t)) = t := by
  simp only [redraw,perp,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,one_pow,mul_one,sub_self,zero_add]

lemma redraw_apply (e y : E) (p : E × ℝ) :
    inner ℝ (redraw e p) y = inner ℝ p.1 (perp e y) + inner ℝ e y * p.2 := by
  simp only [redraw,perp,inner_add_left,inner_sub_left,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right]
  rw [real_inner_comm e p.1]
  ring

lemma perp_sq {e : E} (he : ‖e‖=1) (x : E) : ‖perp e x‖^2 + (inner ℝ e x)^2 = ‖x‖^2 := by
  rw [perp,norm_sub_sq_real,real_inner_smul_right,real_inner_comm e x,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,he]
  ring

lemma continuous_redraw (e : E) : Continuous (redraw e) := by
  unfold redraw perp
  fun_prop
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma redraw_law {e : E} (he : ‖e‖=1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (redraw e) = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext y
  have h (p : E×ℝ) :
      Complex.exp ((inner ℝ (redraw e p) y : ℂ) * Complex.I) =
       Complex.exp ((inner ℝ p.1 (perp e y) : ℂ)*Complex.I) *
       Complex.exp ((inner ℝ e y : ℂ)*(p.2:ℂ)*Complex.I) := by
    rw [redraw_apply,Complex.ofReal_add,Complex.ofReal_mul,add_mul,Complex.exp_add]
  rw [charFun_apply,integral_map (continuous_redraw e).aemeasurable (by fun_prop)]
  simp_rw [h]
  rw [integral_prod_mul (fun x => Complex.exp ((inner ℝ x (perp e y) : ℂ)*Complex.I))
    (fun t : ℝ => Complex.exp ((inner ℝ e y : ℂ)*(t:ℂ)*Complex.I)),
    ← charFun_apply,← charFun_apply_real,charFun_stdGaussian,charFun_gaussianReal,
    charFun_stdGaussian,← Complex.exp_add]
  have hz := congrArg (fun r : ℝ => (r:ℂ)) (perp_sq he y)
  simp only [Complex.ofReal_add,Complex.ofReal_pow] at hz
  simp only [NNReal.coe_one,Complex.ofReal_one,Complex.ofReal_zero]
  rw [← hz]
  congr 1
  ring
end GUEStein

/-! A Gaussian integration-by-parts theorem in any finite-dimensional
real inner product space, in a single unit direction. -/
namespace GUEStein
open MeasureTheory ProbabilityTheory
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E} {f df : E → ℝ}

lemma line_deriv (hd : ∀ x, HasDerivAt (fun t : ℝ => f (x+t • e)) (df x) 0) (x : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (redraw e (x,r))) (df (redraw e (x,t))) t := by
  have h : HasDerivAt (fun r : ℝ => f (redraw e (x,t) + r • e))
      (df (redraw e (x,t))) (t-t) := by rw [sub_self]; exact hd _
  convert h.comp_sub_const t t using 1
  funext r
  simp only [redraw,add_assoc,← add_smul,add_sub_cancel]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma redraw_integrable (he : ‖e‖=1) (hf : Integrable f (stdGaussian E)) :
    Integrable (fun p => f (redraw e p)) ((stdGaussian E).prod (gaussianReal 0 1)) := by
  rw [← redraw_law he] at hf
  exact hf.comp_measurable (continuous_redraw e).measurable

theorem directional (he : ‖e‖=1) (hd : ∀ x, HasDerivAt (fun t : ℝ => f (x+t • e)) (df x) 0)
    (hf : Integrable f (stdGaussian E))
    (hx : Integrable (fun x => inner ℝ e x * f x) (stdGaussian E))
    (hd' : Integrable df (stdGaussian E)) :
    (∫ x, inner ℝ e x * f x ∂stdGaussian E) = ∫ x, df x ∂stdGaussian E := by
  have h₁ := redraw_integrable he hf
  have h₂ := redraw_integrable he hx
  have h₃ := redraw_integrable he hd'
  have hp (g : E → ℝ) (hg : Integrable g (stdGaussian E)) :
      (∫ x, g x ∂stdGaussian E) =
      ∫ p, g (redraw e p) ∂(stdGaussian E).prod (gaussianReal 0 1) := by
    have hm := hg.aestronglyMeasurable
    rw [← redraw_law he] at hm
    exact (congrArg (fun μ => ∫ x, g x ∂μ) (redraw_law he).symm).trans
      (integral_map (continuous_redraw e).aemeasurable hm)
  rw [hp _ hx,hp _ hd',integral_prod _ h₂,integral_prod _ h₃]
  apply integral_congr_ae
  filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae,h₃.prod_right_ae] with x ha hb hc
  simp only [redraw_inner _ _ _ he] at hb ⊢
  exact scalar (line_deriv hd x) ha hb hc
end GUEStein

/-! Projecting a matrix field with at most linear growth gives a square
integrable scalar function, also for each fixed directional derivative. -/
namespace GUEStein
open GUEModel Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise
variable {b : ℕ}

def probe (Q : Mat b) : Mat b →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M => (Q*M).trace.re
    map_add' := fun X Y => by rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
    map_smul' := fun r X => by
      rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,RingHom.id_apply,smul_eq_mul]
      simp }
variable {F : Space b → Mat b} {dF : Space b → Space b → Mat b}

lemma growth (hc : Continuous F) (h : ∃ c : ℝ, ∀ x i j, ‖F x i j‖ ≤ c*(1+‖x‖))
    (Q : Mat b) : MemLp (fun x => probe Q (F x)) 2 (stdGaussian (Space b)) := by
  obtain ⟨c,hc'⟩ := h
  have hu : MemLp (fun x : Space b => 1 + ‖x‖) 2 (stdGaussian (Space b)) :=
    (memLp_const (1:ℝ)).add IsGaussian.memLp_two_id.norm
  obtain ⟨d,hd,hd'⟩ := (probe Q).bound
  have ht := hu.const_mul (d * |c|)
  refine ht.mono ((probe Q).continuous.comp hc).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  have hb : ‖F x‖ ≤ |c| * (1+‖x‖) := by
    refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
    exact (hc' _ _ _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  refine (hd' _).trans ?_
  change _ ≤ ‖d * |c| * (1+‖x‖)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hd.le

lemma mem_axis (k : Dir b) : MemLp (fun x => inner ℝ (axis k) x) 2 (stdGaussian (Space b)) := by
  refine IsGaussian.memLp_two_id.mono (by fun_prop) ?_
  refine ae_of_all _ fun x => ?_
  have h := norm_inner_le_norm (𝕜:=ℝ) (axis k) x
  rwa [axis_unit,one_mul] at h
namespace Smooth
variable (h : Smooth F dF)
include h

lemma part (k : Dir b) :
    Integrable (fun x => inner ℝ (axis k) x * probe (H k) (F x)) (stdGaussian (Space b)) :=
  (mem_axis k).integrable_mul (growth h.cont h.coeff _)

lemma dpart (k : Dir b) :
    Integrable (fun x => probe (H k) (dF x (axis k))) (stdGaussian (Space b)) :=
  (growth (h.dcont _) (h.slope _) _).integrable (by norm_num)

theorem integrable_div : Integrable (div dF) (stdGaussian (Space b)) :=
  integrable_finsetSum Finset.univ (fun i _ => h.dpart i)

theorem integrable_lhs : Integrable (lhs F) (stdGaussian (Space b)) := by
  simp_rw [show lhs F = _ from funext (lhs_sum F)]
  exact integrable_finsetSum Finset.univ (fun i _ => h.part i)
end Smooth

/-! Gaussian integration by parts for the matrix-valued fields used in
the resolvent argument. The projected directions include b^{-1/2}. -/
theorem Smooth.identity (h : Smooth F dF) (k : Dir b) :
    (∫ x, inner ℝ (axis k) x * probe (H k) (F x) ∂stdGaussian (Space b)) =
      ∫ x, probe (H k) (dF x (axis k)) ∂stdGaussian (Space b) := by
  refine directional (axis_unit k) ?_ ((growth h.cont h.coeff _).integrable (by norm_num))
    (h.part k) (h.dpart k)
  intro x
  exact (probe (H k)).hasFDerivAt.comp_hasDerivAt 0 (h.deriv x (axis k))

theorem stein (h : Smooth F dF) : Formula F dF := by
  unfold Formula GUEStein.div
  rw [show lhs F = _ from funext (lhs_sum F)]
  change (∫ x, ∑ k, inner ℝ (axis k) x * probe (H k) (F x) ∂stdGaussian (Space b)) =
    ∫ x, ∑ k, probe (H k) (dF x (axis k)) ∂stdGaussian (Space b)
  rw [integral_finsetSum _ (fun i _ => h.part i),integral_finsetSum _ (fun i _ => h.dpart i)]
  exact Finset.sum_congr rfl fun k _ => h.identity k
end GUEStein
