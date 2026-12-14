import Mathlib.Analysis.Calculus.Deriv.Slope
import GUEBarrier.Growth
import GUEStein.Coordinates

noncomputable section
/-! The exact two-point resolvent identity yields the directional
derivative of the implicit scalar, also at repeated eigenvalues. -/
namespace GUEBarrier
open GUEModel Matrix Filter Topology
variable {b : ℕ} {K η : ℝ}

lemma shifted (K η : ℝ) (x u : Space b) (t : ℝ) :
    P x (z K x+η) - P (x+t • u) (z K (x+t • u)+η) =
    t • A u - (z K (x+t • u)-z K x) • (1:Mat b) := by
  rw [P,P,A_move,sub_smul,add_smul,add_smul]
  abel

theorem difference (hb : 0<b) (hK : 0<K) (hη : 0≤η) (x u : Space b) (t : ℝ) :
    R K η (x+t • u) - R K η x =
      t • (R K η (x+t • u)*A u*R K η x) -
      (z K (x+t • u)-z K x) • (R K η (x+t • u)*R K η x) := by
  let y := x+t • u
  have h₁ : P x (z K x+η) * R K η x=1 := res_right (upper_shift hb hK hη _)
  have h₂ : R K η y * P y (z K y+η)=1 := res_left (upper_shift hb hK hη _)
  calc
    _ = R K η y * (P x (z K x+η)-P y (z K y+η)) * R K η x := by
      rw [mul_sub,sub_mul,h₂,one_mul,mul_assoc,h₁,mul_one]
    _ = _ := by
      unfold y
      rw [shifted,mul_sub,sub_mul,mul_smul_comm,mul_smul_comm,mul_one,smul_mul_assoc,smul_mul_assoc]

def num (K : ℝ) (x u : Space b) (t : ℝ) := (trace (R K 0 (x+t • u) * A u * R K 0 x)).re
def den (K : ℝ) (x u : Space b) (t : ℝ) := (trace (R K 0 (x+t • u) * R K 0 x)).re
variable (hb : 0<b) (hK : 0<K)
include hb hK

lemma num_cont (x u : Space b) : Continuous (num K x u) :=
  continuous_reTrace
    ((((continuous_R hb hK le_rfl).comp (continuous_const.add
      (continuous_id.smul continuous_const))).mul continuous_const).mul continuous_const)

lemma den_cont (x u : Space b) : Continuous (den K x u) :=
  continuous_reTrace (((continuous_R hb hK le_rfl).comp
    (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const)

lemma den_ne (x u : Space b) : den K x u 0 ≠ 0 := by
  rw [den,zero_smul,add_zero,← pow_two,trace_real hb hK (le_refl _)]
  exact (s_pos hb hK le_rfl _ _).ne'

omit hb hK in
lemma at_zero (K : ℝ) (x u : Space b) : num K x u 0 / den K x u 0 = slope K x u := by
  rw [num,den,zero_smul,add_zero,trace_mul_cycle,← pow_two,slope]

theorem secant (x u : Space b) (t : ℝ) : (z K (x+t • u)-z K x) * den K x u t=t*num K x u t := by
  have h := congrArg (fun M : Mat b => M.trace.re)
    (difference hb hK (le_refl 0) x u t)
  have c (y : Space b) : (R K 0 y).trace.re=(b:ℝ)*K := by
    have ht := trace_real hb hK (le_refl 0) 1 y
    rwa [pow_one,s_one hb hK] at ht
  simp only [trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,c,sub_self] at h
  exact (sub_eq_zero.mp h.symm).symm

/-! Directional derivatives of both matrix functions for Stein's
identity. The scalar argument uses only continuity at the base point. -/
open scoped Matrix.Norms.Elementwise

theorem scalar_limit (x u : Space b) :
    Tendsto (fun t : ℝ => t⁻¹ * (z K (x+t • u)-z K x))
      (𝓝[≠] 0) (𝓝 (slope K x u)) := by
  have n := (num_cont hb hK x u).continuousAt (x:=0)
  have d := (den_cont hb hK x u).continuousAt (x:=0)
  have dn := den_ne hb hK x u
  rw [← at_zero]
  refine ((n.div d dn).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (d.eventually_ne dn),self_mem_nhdsWithin] with t ht hn
  change t ≠ 0 at hn
  symm
  apply (eq_div_iff ht).mpr
  rw [mul_assoc,secant hb hK,inv_mul_cancel_left₀ hn]

theorem hasDerivAt_z (x u : Space b) :
    HasDerivAt (fun t : ℝ => z K (x+t • u)) (slope K x u) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add,zero_smul,add_zero,smul_eq_mul] using scalar_limit hb hK x u
variable (hη : 0 ≤ η)
include hη

/- Use the submultiplicative matrix norm for inversion. Only the topology enters the derivative. -/
open scoped Matrix.Norms.Operator in
theorem hasDerivAt_R (x u : Space b) :
    HasDerivAt (fun t : ℝ => R K η (x+t • u)) (dR K η x u) 0 := by
  have deriv := (((hasDerivAt_z hb hK x u).add_const η).smul_const (1 : Mat b)).sub
    (((hasDerivAt_id' (0:ℝ)).smul_const (A u)).const_add (A x))
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_nonzero (upper_shift hb hK hη x)))
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivAt_of_eq 0 deriv
    (by simp [P])
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ← Ring.inverse_unit, hu.unit_spec, one_smul, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, neg_sub, Function.comp_def] at h
  simpa only [R, res, Matrix.nonsing_inv_eq_ringInverse, P, Pi.sub_apply, A_move, dR, pow_two] using! h

theorem hasDerivAt_zR (x u : Space b) :
    HasDerivAt (fun t : ℝ => z K (x+t • u) • R K η (x+t • u)) (dZR K η x u) 0 := by
  have h := (hasDerivAt_z hb hK x u).smul (hasDerivAt_R hb hK hη x u)
  rw [dZR,add_comm]
  rw [zero_smul,add_zero] at h
  exact h
end GUEBarrier
