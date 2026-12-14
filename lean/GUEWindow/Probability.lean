import GUEWindow.Detector
import GUEModel.Invariant

noncomputable section
/-! Expectation of the nonnegative certificate. Only four centered
functions, a coordinate of the diagonal, and their linear combinations occur. -/
namespace GUEWindow
open GUEModel GUEBarrier MeasureTheory ProbabilityTheory
variable {b : ℕ} {a : ℝ}

def Avg (f : Space b → ℝ) (t : ℝ) :=
  Integrable f (stdGaussian (Space b)) ∧
  (∫ x, f x ∂stdGaussian (Space b)) = t
namespace Avg
variable {f g : Space b → ℝ} {t u : ℝ}

lemma const (c : ℝ) : Avg (fun _ : Space b => c) c := ⟨integrable_const _, by simp⟩
lemma add (p : Avg f t) (q : Avg g u) : Avg (fun x => f x+g x) (t+u) :=
  ⟨p.1.add q.1, by rw [integral_add p.1 q.1, p.2, q.2]⟩
lemma sub (p : Avg f t) (q : Avg g u) : Avg (fun x => f x-g x) (t-u) :=
  ⟨p.1.sub q.1, by rw [integral_sub p.1 q.1, p.2, q.2]⟩
lemma div (p : Avg f t) (c : ℝ) : Avg (fun x => f x/c) (t/c) :=
  ⟨p.1.div_const c, by rw [integral_div, p.2]⟩
lemma times (p : Avg f t) (c : ℝ) : Avg (fun x => c*f x) (c*t) :=
  ⟨p.1.const_mul c, by rw [integral_const_mul, p.2]⟩
lemma neg (p : Avg f t) : Avg (fun x => -f x) (-t) := ⟨p.1.neg, by rw [integral_neg,p.2]⟩
lemma flip (p : Avg f t) : Avg (fun x => f (-x)) t :=
  ⟨(neg_preserving b).integrable_comp_of_integrable p.1, by
    rw [(neg_preserving b).integral_comp measurableEmbedding_neg f,p.2]⟩
end Avg

lemma diag (k : Fin b) : ∃ t, Avg (fun x : Space b => |(A x k k).re|) t ∧ t ≤ 1/Real.sqrt b := by
  refine ⟨_,⟨?_,rfl⟩,integral_abs_diag k⟩
  simp_rw [A_diag_re,abs_div]
  let L : StrongDual ℝ (Space b) :=
    Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (k,k)).restrictScalars ℝ)
  have hi : Integrable L (stdGaussian (Space b)) :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp L).integrable (by norm_num)
  exact hi.abs.div_const _

structure Tests (b : ℕ) (η : ℝ) : Prop where
  low : Avg (b:=b) (h 1 0) 0
  weighted : Avg (b:=b) (j 1) 0
  high : Avg (h (scale b) 0 (b:=b)) 0
  shifted : Avg (h (scale b) η (b:=b)) 0

lemma bound_risk (k : Fin b) (ha : 0<a) (small : a≤1)
    (big : 1/Real.sqrt b ≤ a^2) (e : Tests b (a^2)) :
    Integrable (Risk k a) (stdGaussian (Space b)) ∧
      (∫ x, Risk k a x ∂stdGaussian (Space b)) ≤ 16*a := by
  obtain ⟨t,tavg,tle⟩ := diag k
  have step : Avg (Loss k (a^2)) (t/2+3*a^2) := by
    have h₁ := ((((e.shifted.neg.add (e.weighted.div 2)).add
      (tavg.div 2)).add ((e.low.times (a^2)).div 2)).add (Avg.const (3*a^2)))
    simpa only [neg_zero, zero_div, zero_add, mul_zero, add_zero] using! h₁
  have h₂ : Avg (Risk k a) (a/2+3*a^2+(t/2+3*a^2)/a+(t/2+3*a^2)+(t/2+3*a^2)) := by
    have h₃ := ((((((e.low.sub (e.high.div (scale b))).div 2).add
      (Avg.const (a/2))).add (Avg.const (3*a^2))).add (step.div a)).add step).add step.flip
    simpa only [zero_div, sub_zero, zero_add] using! h₃
  refine ⟨h₂.1,h₂.2.trans_le ?_⟩
  have hh : (t/2+3*a^2)/a ≤ 4*a := by
    rw [div_le_iff₀ ha]
    linarith only [tle,big,sq_nonneg a]
  nlinarith only [hh,tle,big,ha,small]

/-! A uniform probability estimate for the actual spectral-window predicate,
assuming only the centered residuals. -/
variable {L : ℕ}

theorem probability {g a : ℝ} (hb : 2≤b) (ha : 0<a) (hs : a≤1) (big : 1 ≤ b*(a^2)^2)
    (bound : 1/Real.sqrt b ≤ a^2) (hg : 0<g) (gg : 1 ≤ b*g)
    (tiny : 512*a ≤ 1/1000) (below : 3*b*g*(512*a) ≤ 1) (e : Tests b (a^2)) :
    (stdGaussian (Space b)).real {x | ¬ Regular x g} ≤ 1/32 := by
  have pb : 0<(b:ℝ) := Nat.cast_pos.mpr (by omega)
  let k : Fin b := ⟨0,by omega⟩
  have small : a^2≤1 := by nlinarith only [ha,hs]
  obtain ⟨hi,he⟩ := bound_risk k ha hs bound e
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (risk_nonneg hb k ha small big)) hi (512*a)
  refine (measureReal_mono (μ:=stdGaussian (Space b)) (s₂:={x | 512*a ≤ Risk k a x}) ?_).trans ?_
  · intro x hx
    by_contra h
    apply hx
    have lt : Risk k a x < 512*a := lt_of_not_ge h
    exact detect hb k ha small big x hg gg (lt.trans_le tiny)
      ((mul_lt_mul_of_pos_left lt (by positivity : 0<(3:ℝ)*b*g)).trans_le below)
  · have ha' : 0 < 512*a := by positivity
    apply le_of_mul_le_mul_left _ ha'
    linarith only [hm,he]

def epsilon (L : ℕ) := ((L:ℝ)^25)⁻¹
def gap (L : ℕ) := ((L:ℝ)^78)⁻¹
lemma eta_sq (L : ℕ) : epsilon L ^ 2 = ((L:ℝ)^50)⁻¹ := by rw [epsilon,inv_pow,← pow_mul]

lemma eta_pos (hl : 10^60 ≤ L) : 0<epsilon L := by
  have hp : 0<(L:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold epsilon
  positivity

lemma regular_probability (hl : 10^60 ≤ L) (hlo : L^100 ≤ b) (hhi : b<(L+1)^100)
    (e : Tests b (epsilon L^2)) :
    (stdGaussian (Space b)).real {x | ¬ Regular x (gap L)} ≤ 1/32 := by
  have hlarge : (10:ℝ)^60 ≤ L := by exact_mod_cast hl
  have one : (1:ℝ)≤L := by linarith only [hlarge]
  have pos : 0<(L:ℝ) := zero_lt_one.trans_le one
  have lower : (L:ℝ)^100 ≤ b := by exact_mod_cast hlo
  have hb : 2 ≤ b := by
    have hs : L ≤ L^100 := Nat.le_self_pow (by decide) L
    omega
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have small : epsilon L ≤ 1 := (inv_le_one_of_one_le₀ (one_le_pow₀ one))
  have big : 1 ≤ b*(epsilon L^2)^2 := by
    rw [eta_sq,inv_pow,←pow_mul]
    field_simp
    exact lower
  have bound : 1/Real.sqrt b ≤ epsilon L ^ 2 := by
    rw [eta_sq,one_div]
    apply inv_anti₀ (by positivity)
    rw [Real.le_sqrt (by positivity) hp.le]
    rw [← pow_mul]
    exact lower
  have hg : 0 < gap L := by unfold gap; positivity
  have gg : 1 ≤ b*gap L := by
    unfold gap
    field_simp
    exact (pow_le_pow_right₀ one (show 78≤100 by decide)).trans lower
  have tiny : 512*epsilon L ≤ 1/1000 := by
    unfold epsilon
    field_simp
    linarith only [le_self_pow₀ one (by decide : 25 ≠ 0),hlarge]
  have upper : (b:ℝ) ≤ 2^100 * (L:ℝ)^100 := by
    have hh : (b:ℝ) < ((L:ℝ)+1)^100 := by exact_mod_cast hhi
    rw [← mul_pow]
    exact hh.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have below : 3*b*gap L*(512*epsilon L) ≤ 1 := by
    have hu : 1536 * (2:ℝ)^100 ≤ (L:ℝ)^3 := by
      linarith only [le_self_pow₀ one (by decide : 3 ≠ 0),hlarge]
    unfold epsilon gap
    field_simp
    linarith only [upper,mul_le_mul_of_nonneg_right hu (by positivity : 0≤(L:ℝ)^100)]
  exact probability hb (eta_pos hl) small big bound hg gg tiny below e
end GUEWindow
