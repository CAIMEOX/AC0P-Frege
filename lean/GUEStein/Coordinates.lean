import Mathlib.Analysis.Matrix.Normed
import GUEModel.Invariant

noncomputable section
/-! The two real coordinate directions per complex entry of the
ambient Gaussian vector. H includes the normalization of A. -/
namespace GUEStein
open GUEModel Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise ComplexConjugate RealInnerProductSpace

abbrev Mat (b : ℕ) := Matrix (Fin b) (Fin b) ℂ
abbrev Dir (b : ℕ) := (Fin b × Fin b) × Bool
variable {b : ℕ}

def axis (k : Dir b) : Space b := EuclideanSpace.single k.1 (if k.2 then Complex.I else 1)
def H (k : Dir b) : Mat b := A (axis k)
theorem hermitian (k : Dir b) : (H k).IsHermitian := A_isHermitian _
def div (dF : Space b → Space b → Mat b) (x : Space b) : ℝ :=
  ∑ k : Dir b, ((H k * dF x (axis k)).trace).re

def lhs (F : Space b → Mat b) (x : Space b) : ℝ := ((A x * F x).trace).re

structure Smooth (F : Space b → Mat b) (dF : Space b → Space b → Mat b) : Prop where
  cont : Continuous F
  deriv : ∀ x u, HasDerivAt (fun t : ℝ => F (x+t • u)) (dF x u) 0
  dcont : ∀ u, Continuous (fun x => dF x u)
  coeff : ∃ C : ℝ, ∀ x i j, ‖F x i j‖ ≤ C*(1+‖x‖)
  slope : ∀ u, ∃ C : ℝ, ∀ x i j, ‖dF x u i j‖ ≤ C*(1+‖x‖)

def Formula (F : Space b → Mat b) (dF : Space b → Space b → Mat b) : Prop :=
  (∫ x, lhs F x ∂stdGaussian (Space b)) = ∫ x, div dF x ∂stdGaussian (Space b)

/-! Real coordinates and the projected Hermitian matrix directions. -/
open Finset

lemma axis_unit (k : Dir b) : ‖axis k‖=1 := by
  rw [axis,EuclideanSpace.single,PiLp.norm_single]
  split <;> simp

lemma axis_value (p : Fin b × Fin b) (a : Bool) (t : Fin b × Fin b) :
    axis (p,a) t = if t=p then (if a then Complex.I else 1) else 0 :=
  PiLp.single_apply _ _ _ _ _

lemma axis_re (x : Space b) (p : Fin b × Fin b) : inner ℝ (axis (p,false)) x = (x p).re := by
  rw [PiLp.inner_apply,sum_eq_single p]
  · simp [axis,EuclideanSpace.single]
  · intro j _ hj; rw [axis_value,ite_eq_right hj,inner_zero_left]
  · simp

lemma axis_im (x : Space b) (p : Fin b × Fin b) : inner ℝ (axis (p,true)) x = (x p).im := by
  rw [PiLp.inner_apply,sum_eq_single p]
  · simp [axis,EuclideanSpace.single]
  · intro j _ hj; rw [axis_value,ite_eq_right hj,inner_zero_left]
  · simp

theorem expand (x : Space b) : ∑ k : Dir b, (inner ℝ (axis k) x) • axis k = x := by
  rw [Fintype.sum_prod_type]
  ext i
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  simp only [Fintype.sum_bool,axis_im,axis_re,PiLp.add_apply,PiLp.smul_apply,
    Complex.real_smul,axis_value,Bool.false_eq_true,ite_false,ite_true]
  rw [sum_eq_single i]
  · rw [ite_eq_left rfl,ite_eq_left rfl,mul_one,add_comm,Complex.re_add_im]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),ite_eq_right (Ne.symm hj),mul_zero,mul_zero,add_zero]
  · simp

def linear (b : ℕ) : Space b →ₗ[ℝ] Mat b where
  toFun := A
  map_add' x y := by
    ext i j
    rw [Matrix.add_apply,A_apply,A_apply,A_apply]
    simp only [PiLp.add_apply,map_add,add_add_add_comm,add_div]
  map_smul' t x := by
    ext i j
    simp only [RingHom.id_apply,Matrix.smul_apply,A_apply,PiLp.smul_apply,Complex.real_smul,
      map_mul,Complex.conj_ofReal]
    ring

theorem expand_A (x : Space b) : ∑ k : Dir b, (inner ℝ (axis k) x) • H k = A x := by
  have h := congrArg (linear b) (expand x)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem lhs_sum (F : Space b → Mat b) (x : Space b) :
    lhs F x = ∑ k : Dir b,
      inner ℝ (axis k) x * ((H k * F x).trace).re := by
  rw [lhs,← expand_A x,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]
  simp

/-! The Hermitian directions are the orthogonal projections of all
ambient coordinates. Their second tensor is the swap divided by b. -/
def hit (a p : Fin b × Fin b) : ℂ := if a=p then 1 else 0
lemma real_dir (p : Fin b × Fin b) (i j : Fin b) :
    H (p,false) i j = (hit (i,j) p + hit (j,i) p) / (2 * (Real.sqrt b : ℂ)) := by
  rw [H,A_apply,axis_value,axis_value]
  simp [hit,apply_ite (conj : ℂ →+* ℂ)]

lemma imag_dir (p : Fin b × Fin b) (i j : Fin b) :
    H (p,true) i j =
      (Complex.I * hit (i,j) p - Complex.I * hit (j,i) p) / (2 * (Real.sqrt b : ℂ)) := by
  rw [H,A_apply,axis_value,axis_value]
  by_cases he : (j,i)=p <;>
    simp [hit,mul_ite,sub_eq_add_neg,he]

lemma pair_sum (x y z w d : ℂ) : (Complex.I*x-Complex.I*y)/d * ((Complex.I*z-Complex.I*w)/d) +
      (x+y)/d * ((z+w)/d) = (2*(x*w+y*z))/d^2 := by
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,sq]
  apply congrArg (· / (d*d))
  calc
    _ = Complex.I^2 * ((x-y)*(z-w)) + (x+y)*(z+w) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

lemma sum_hit (p q : Fin b × Fin b) : ∑ r, hit p r * hit q r = if q=p then 1 else 0 := by
  simp [hit,eq_comm]

theorem entries (i j u v : Fin b) :
    ∑ k : Dir b, H k i j * H k u v = if i=v ∧ j=u then (b:ℂ)⁻¹ else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,real_dir,imag_dir,pair_sum]
  rw [← Finset.sum_div,← Finset.mul_sum,sum_add_distrib,sum_hit,sum_hit]
  have hs : (Real.sqrt b : ℂ)^2 = b := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) b)
  rw [mul_pow,hs]
  have he : (v,u)=(i,j) ↔ i=v ∧ j=u := by simp [eq_comm]
  have hf : (u,v)=(j,i) ↔ i=v ∧ j=u := by simp [eq_comm,and_comm]
  simp only [he,hf]
  split
  · rw [div_eq_mul_inv,_root_.mul_inv_rev]; ring
  · simp

/-! Two contractions of the completeness relation, with the same
normalization as GUEModel.A. -/
lemma middle (i j u v : Fin b) (x : ℂ) :
    ∑ k : Dir b, H k i j*x*H k u v =
      if i=v ∧ j=u then (b:ℂ)⁻¹*x else 0 := by
  simp only [mul_right_comm _ x,← Finset.sum_mul]
  rw [entries,ite_mul,zero_mul]

theorem sandwich (R : Mat b) : ∑ k : Dir b, H k * R * H k = (trace R / (b:ℂ)) • (1 : Mat b) := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,Finset.sum_mul,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ (α:=Dir b)),middle]
  by_cases h : i=j
  · rw [h]; simp [Matrix.trace,Finset.mul_sum,div_eq_mul_inv,mul_comm]
  · simp [h]

lemma coeff (a c : Fin b) (x : ℂ) (i j : Fin b) :
    ∑ k : Dir b, (x*H k a c)*H k i j =
      if a=j ∧ c=i then (b:ℂ)⁻¹*x else 0 := by
  simp only [mul_assoc,← Finset.mul_sum]
  rw [entries,mul_ite,mul_zero,mul_comm]

theorem complex_reconstruct (R : Mat b) : ∑ k : Dir b, trace (R*H k) • H k = (b:ℂ)⁻¹ • R := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,
    Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ (α:=Dir b)),coeff]
  simp [and_comm,ite_and]

lemma real_trace {R T : Mat b} (hr : R.IsHermitian) (ht : T.IsHermitian) :
    ((trace (R*T)).re : ℂ) = trace (R*T) := by
  apply Complex.conj_eq_iff_re.mp
  change star (trace (R*T))=_
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hr.eq,ht.eq,Matrix.trace_mul_comm]

theorem reconstruct (R : Mat b) (hr : R.IsHermitian) :
    ∑ k : Dir b, (trace (R*H k)).re • H k = (b:ℝ)⁻¹ • R := by
  rw [← show (b:ℂ)⁻¹ • R = (b:ℝ)⁻¹ • R from by
    ext i j
    simp [Matrix.smul_apply,Complex.real_smul]]
  rw [← complex_reconstruct R]
  refine sum_congr rfl fun k _ => ?_
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,real_trace hr (hermitian k)]
  rfl
end GUEStein
