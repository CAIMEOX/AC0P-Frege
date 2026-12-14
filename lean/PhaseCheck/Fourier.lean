import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight
import PhaseCheck.Potential

noncomputable section
/-! The Fourier reader is a linear map on all functions. Its value on one
character is the shift just constructed. -/
namespace PhaseCheck
open Finset
open scoped Classical
variable {Z K E : Type} [Field Z] [Fintype Z] [Field K] [Fintype E]

def dot (a x : E → Z) := a ⬝ᵥ x
namespace Phase
variable (φ : Phase Z K)

def wave (a : E → Z) : Space E Z K := fun x => φ.val (dot a x)
lemma wave_zero : φ.wave (0 : E → Z) = 1 := by
  funext x
  simp [wave,dot,φ.zero]

lemma wave_mul (a b : E → Z) : φ.wave a * φ.wave b = φ.wave (a+b) := by
  funext x
  simp only [wave, dot, Pi.mul_apply, add_dotProduct, φ.add]

lemma phase_sum (x : Z) : (∑ t : Z, φ.val (t*x)) = if x=0 then (Fintype.card Z : K) else 0 := by
  split
  · next h => simp [h,φ.zero]
  · next h =>
    let χ : AddChar Z K := ⟨fun t => φ.val (t*x), by simp [φ.zero],
      fun u v => by rw [add_mul, φ.add]⟩
    exact AddChar.sum_eq_zero_of_ne_one (ψ := χ) (AddChar.ne_one_iff.mpr
      ⟨1, by change φ.val (1*x) ≠ 1; rw [one_mul, ← φ.zero]; exact φ.inj.ne h⟩)
variable [DecidableEq E] [DecidableEq Z]

lemma wave_sum (a : E → Z) : (∑ x, φ.wave a x) =
    if a=0 then (Fintype.card (E → Z) : K) else 0 := by
  split
  · next h => simp [h,φ.wave_zero]
  · next h =>
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact h (funext hn)
    let χ : AddChar (E → Z) K := ⟨φ.wave a, by simp [wave,dot,φ.zero],
      fun x y => by simp only [wave, dot, dotProduct_add, φ.add]⟩
    apply AddChar.sum_eq_zero_of_ne_one (ψ := χ)
    exact AddChar.ne_one_iff.mpr ⟨axis i 1, by
      change φ.val (dot a (axis i 1)) ≠ 1
      simp [dot,dotProduct,axis,mul_ite,← φ.zero,φ.inj.eq_iff,hi]⟩

def coeff (a : E → Z) : Space E Z K →ₗ[K] K where
  toFun f := (Fintype.card (E → Z) : K)⁻¹ *
    ∑ x, φ.val (-dot a x) * f x
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by simp [mul_sum,mul_left_comm]

lemma coeff_wave (a b : E → Z) : φ.coeff a (φ.wave b) = if a=b then 1 else 0 := by
  have he (x : E → Z) : φ.val (-dot a x) * φ.wave b x = φ.wave (b-a) x := by
    simp only [wave, dot, sub_dotProduct]
    rw [sub_eq_add_neg, φ.add, mul_comm]
  change (Fintype.card (E → Z) : K)⁻¹ * (∑ x, φ.val (-dot a x) * φ.wave b x) = _
  simp_rw [he]
  rw [φ.wave_sum]
  have hc : (Fintype.card (E → Z) : K) ≠ 0 := by
    rw [Fintype.card_fun,Nat.cast_pow]
    exact pow_ne_zero _ φ.unit
  by_cases h : a=b
  · rw [h,sub_self,ite_eq_left rfl,ite_eq_left rfl,inv_mul_cancel₀ hc]
  · rw [ite_eq_right h,ite_eq_right (sub_ne_zero.mpr (Ne.symm h)),mul_zero]
end Phase
namespace Stable
variable {V : Type} [Fintype V] [DecidableEq E] [DecidableEq Z] {D : ℕ}
    (s : Stable V E Z D) (φ : Phase Z K)

def read : Space E Z K →ₗ[K] Module.End K (Space E Z K) where
  toFun f := ∑ a, φ.coeff a f • s.shift φ a
  map_add' f g := by simp [add_smul,sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum,smul_smul]

lemma read_wave (a : E → Z) : s.read φ (φ.wave a) = s.shift φ a := by
  change (∑ b, φ.coeff b (φ.wave a) • s.shift φ b) = _
  simp [φ.coeff_wave,ite_smul]

@[simp] lemma read_one : s.read φ 1 = 1 := by rw [← φ.wave_zero,s.read_wave,s.shift_zero]
end Stable
end PhaseCheck

/-! A polynomial of degree d in edge indicators has a character expansion
using at most d edges per term. No degree bound is charged for the rest
of the ambient space. -/
namespace PhaseCheck
open Finset MvPolynomial
open scoped Classical
variable {E Z K : Type} [Fintype E] [Field Z] [Fintype Z] [Field K] [DecidableEq Z]
namespace Phase
variable (φ : Phase Z K)

def band (E : Type) [Fintype E] (d : ℕ) : Submodule K (Space E Z K) :=
  Submodule.span K {f | ∃ a : E → Z, wt a ≤ d ∧ f=φ.wave a}

lemma wave_mem {a : E → Z} {d : ℕ} (h : wt a ≤ d) :
    φ.wave a ∈ φ.band E d := Submodule.subset_span ⟨a,h,rfl⟩

lemma band_mono {a b : ℕ} (h : a ≤ b) : φ.band E a ≤ φ.band E b := by
  apply Submodule.span_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx.trans h,rfl⟩

lemma band_mul {a b : ℕ} {f g : Space E Z K} (hf : f ∈ φ.band E a) (hg : g ∈ φ.band E b) :
    f*g ∈ φ.band E (a+b) := by
  unfold band at hf hg
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨u,hu,rfl⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨v,hv,rfl⟩ := h
      rw [wave_mul]
      exact φ.wave_mem ((wt_two u v).1.trans (Nat.add_le_add hu hv))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma band_one (d : ℕ) : (1 : Space E Z K) ∈ φ.band E d := by
  rw [← φ.wave_zero]
  exact φ.wave_mem (by simp)

lemma band_pow {f : Space E Z K} (hf : f ∈ φ.band E 1) (n : ℕ) : f^n ∈ φ.band E n := by
  induction n with
  | zero => rw [pow_zero]; exact φ.band_one 0
  | succ n ih => rw [pow_succ]; exact φ.band_mul ih hf

lemma pointwise (a : E → Z) (b : Z) (x : E → Z) : (if dot a x = b then (1:K) else 0) =
      ((Fintype.card Z : K)⁻¹ •
        ∑ t : Z, φ.val (-(t*b)) • φ.wave (t • a)) x := by
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,wave,show ∀ t : Z, dot (t • a) x = t * dot a x from fun t => smul_dotProduct t a x]
  simp_rw [← φ.add,show ∀ t : Z, -(t*b)+t*dot a x = t*(dot a x-b) from fun t => by ring]
  rw [φ.phase_sum]
  by_cases h : dot a x=b
  · rw [ite_eq_left h,sub_eq_zero.mpr h,ite_eq_left rfl,inv_mul_cancel₀ φ.unit]
  · rw [ite_eq_right h,ite_eq_right (sub_ne_zero.mpr h),mul_zero]
end Phase

def bit (R : Type) [CommSemiring R] (i : E × Z) (x : E → Z) : R :=
  if x i.1=i.2 then 1 else 0

omit [Fintype E] [Field Z] [Fintype Z] in
lemma bit_bool (R : Type) [CommSemiring R] (i : E × Z) (x : E → Z) :
    bit R i x * bit R i x = bit R i x := by
  unfold bit
  split <;> simp
variable [DecidableEq E]

lemma point_mem (φ : Phase Z K) (i : E × Z) : bit K i ∈ φ.band E 1 := by
  let a := axis i.1 (1:Z)
  have h : bit K i = ((Fintype.card Z : K)⁻¹ •
       ∑ t : Z, φ.val (-(t*i.2)) • φ.wave (t • a)) := by
    funext x
    rw [← φ.pointwise]
    simp [a,dot,dotProduct,axis,bit,ite_mul]
  rw [h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro t _
  apply Submodule.smul_mem
  have he : t • a = axis i.1 t := by
    funext j
    simp [a,axis,mul_ite]
  exact φ.wave_mem (he ▸ wt_axis i.1 t)
variable {R : Type} [Field R] [Algebra R K]

def probe (E Z : Type) [Field Z] [DecidableEq Z] (R K : Type) [Field R] [Field K] [Algebra R K] :
    MvPolynomial (E × Z) R →ₐ[R] Space E Z K := aeval (bit K)

omit [Fintype E] [Fintype Z] [DecidableEq E] in
lemma probe_eval (p : MvPolynomial (E × Z) R) (x : E → Z) :
    probe E Z R K p x = algebraMap R K (eval (fun i => bit R i x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [probe,aeval_C,Pi.algebraMap_apply,eval_C]
  | add f g hf hg => rw [map_add,map_add,map_add,Pi.add_apply,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,Pi.mul_apply,hf,eval_X]
    simp [probe,bit,apply_ite (algebraMap R K)]

lemma probe_monomial (φ : Phase Z K) (e : (E × Z) →₀ ℕ) (a : R) :
    probe E Z R K (monomial e a) ∈ φ.band E e.degree := by
  induction e using Finsupp.induction₂ with
  | zero =>
    rw [← C_apply,probe,aeval_C]
    have h : algebraMap R (Space E Z K) a = algebraMap R K a • (1 : Space E Z K) := by
      funext x
      simp
    rw [h]
    exact Submodule.smul_mem _ _ (φ.band_one _)
  | add_single i j e _ _ ih =>
    rw [monomial_add_single,map_mul,map_pow,map_add,Finsupp.degree_single]
    apply φ.band_mul ih
    rw [probe,aeval_X]
    exact φ.band_pow (point_mem φ i) _

lemma probe_mem (φ : Phase Z K) (p : MvPolynomial (E × Z) R) :
    probe E Z R K p ∈ φ.band E p.totalDegree := by
  conv => arg 2; rw [p.as_sum,map_sum]
  apply Submodule.sum_mem
  intro e he
  exact φ.band_mono (show e.degree ≤ p.totalDegree from le_totalDegree he)
    (probe_monomial φ _ _)
end PhaseCheck
