import Rademacher.Core
import SpectrumCheck.Core

noncomputable section
/-! A two-point estimate for the gradient of an even complex moment.
The proof uses only algebra and the triangle inequality. -/
namespace Rademacher
open Finset
open scoped ComplexConjugate

def grad (k : ℕ) (z : ℂ) := conj z * ((‖z‖^(2*k) : ℝ) : ℂ)
lemma grad_moment (k : ℕ) (z : ℂ) : (z * grad k z).re = ‖z‖^(2*(k+1)) := by
  rw [grad,← mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,mul_comm,← pow_add]
  congr 1

lemma power_slope (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) : a*(b^n-a^n) ≤ n*(b-a)*b^n := by
  have hb' := ha.trans hb
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := pow_le_pow_left₀ ha hb n
    have h₁ := mul_le_mul_of_nonneg_right ih hb'
    have h₂ : a*a^n ≤ b*b^n := mul_le_mul hb hn (by positivity) hb'
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hb)
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith

lemma grad_le (k : ℕ) {x y : ℂ} (h : ‖x‖ ≤ ‖y‖) :
    ‖grad k x - grad k y‖ ≤ ((2*k:ℕ)+1:ℝ) * ‖x-y‖ * ‖y‖^(2*k) := by
  let a : ℝ := ‖x‖^(2*k)
  let b : ℝ := ‖y‖^(2*k)
  have hab : a ≤ b := pow_le_pow_left₀ (norm_nonneg _) h _
  have hb : 0 ≤ b := by unfold b; positivity
  have hdiff : ‖y‖-‖x‖ ≤ ‖x-y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hs : ‖x‖ * (b-a) ≤ ((2*k:ℕ) : ℝ)*‖x-y‖*b :=
    (power_slope _ (norm_nonneg x) h).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity)) hb)
  have eq : grad k x - grad k y = (conj x - conj y) * (b:ℂ) - conj x * ((b-a:ℝ):ℂ) := by
    change conj x * (a:ℂ) - conj y * (b:ℂ) = _
    rw [Complex.ofReal_sub]
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,← map_sub,Complex.norm_conj,Complex.norm_conj,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  change _ ≤ ((2*k:ℕ)+1:ℝ) * ‖x-y‖ * b
  linarith

lemma grad_bound (k : ℕ) (x y : ℂ) :
    ‖grad k x-grad k y‖ ≤ ((2*k:ℕ)+1:ℝ) * ‖x-y‖ *
      (‖x‖^(2*k)+‖y‖^(2*k)) := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact (grad_le k h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
  · rw [norm_sub_rev (grad _ _),norm_sub_rev x y]
    exact (grad_le k h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))

/-! Pair a sign vector with the result of flipping one coordinate. -/
variable {I : Type} [DecidableEq I]

def changeAt (i : I) (a : Sign I) : Sign I := fun j => if j=i then !(a j) else a j
lemma twice (i : I) (a : Sign I) : changeAt i (changeAt i a)=a := by
  funext j
  by_cases h : j=i <;> simp [changeAt,h]

def flip (i : I) : Sign I ≃ Sign I := ⟨changeAt i,changeAt i,twice i,twice i⟩
lemma flip_eps (i : I) (a : Sign I) : eps (flip i a i) = -eps (a i) := by
  change eps (changeAt i a i) = _
  cases h : a i <;> simp [changeAt,eps,h]

lemma eps_norm (a : Bool) : ‖eps a‖=1 := by cases a <;> simp [eps]
variable [Fintype I]

lemma change_sum (i : I) (a : Sign I) (v : I → ℂ) :
    S a v - S (flip i a) v = 2 * (eps (a i)*v i) := by
  rw [S,S,← sum_sub_distrib,sum_eq_single i]
  · rw [flip_eps,neg_mul,sub_neg_eq_add,two_mul]
  · intro j _ hj
    have he : flip i a j=a j := by change changeAt i a j=_; simp [changeAt,hj]
    rw [he,sub_self]
  · simp

def term (k : ℕ) (i : I) (v : I → ℂ) (a : Sign I) : ℝ := (eps (a i)*v i*grad k (S a v)).re

omit [DecidableEq I] in
lemma term_sum (k : ℕ) (a : Sign I) (v : I → ℂ) : ∑ i, term k i v a = ‖S a v‖^(2*(k+1)) := by
  simp only [term,← Complex.re_sum,← sum_mul]
  exact grad_moment _ _

lemma pair_term (k : ℕ) (i : I) (v : I → ℂ) (a : Sign I) :
    term k i v a + term k i v (flip i a) =
    (eps (a i)*v i*(grad k (S a v)-grad k (S (flip i a) v))).re := by
  rw [term,term,flip_eps,neg_mul,neg_mul,← Complex.add_re,mul_sub,sub_eq_add_neg]

lemma pair_zero (i : I) (v : I → ℂ) (a : Sign I) :
    term 0 i v a + term 0 i v (flip i a) = 2*‖v i‖^2 := by
  rw [pair_term]
  simp only [grad,mul_zero,pow_zero,Complex.ofReal_one,mul_one,← map_sub,change_sum,
    map_mul,map_ofNat]
  rw [← map_mul]
  let t := eps (a i)*v i
  change (t*(2*conj t)).re=_
  rw [mul_left_comm t,Complex.mul_conj,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp [t,eps_norm]

lemma pair_bound (k : ℕ) (i : I) (v : I → ℂ) (a : Sign I) :
    term k i v a + term k i v (flip i a) ≤
      (2*((2*k:ℕ)+1:ℝ)*‖v i‖^2) *
        (‖S a v‖^(2*k)+‖S (flip i a) v‖^(2*k)) := by
  rw [pair_term]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,eps_norm,one_mul]
  refine (mul_le_mul_of_nonneg_left (grad_bound _ _ _) (norm_nonneg _)).trans ?_
  rw [change_sum,norm_mul,norm_mul,eps_norm,one_mul,Complex.norm_ofNat]
  exact le_of_eq (by ring)

/-! Exact second moment and an elementary recursive bound on all even
moments. All sums count sign choices, without dividing by cardinalities. -/
open SpectrumCheck (mass mass_nonneg)

def moment (k : ℕ) (v : I → ℂ) : ℝ := ∑ a : Sign I, ‖S a v‖^(2*k)
lemma moment_nonneg (k : ℕ) (v : I → ℂ) : 0 ≤ moment k v := sum_nonneg fun _ _ => by positivity

lemma pair_sum (k : ℕ) (i : I) (v : I → ℂ) :
    2 * ∑ a, term k i v a = ∑ a, (term k i v a + term k i v (flip i a)) := by
  rw [sum_add_distrib,Equiv.sum_comp (flip i) (term k i v),two_mul]

lemma split_moment (k : ℕ) (v : I → ℂ) : moment (k+1) v = ∑ i, ∑ a, term k i v a := by
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (term_sum _ a v).symm

lemma term_zero (i : I) (v : I → ℂ) :
    (∑ a, term 0 i v a) = (Fintype.card (Sign I) : ℝ) * ‖v i‖^2 := by
  have h := pair_sum 0 i v
  simp only [pair_zero,sum_const,card_univ,nsmul_eq_mul] at h
  linarith

lemma second (v : I → ℂ) : moment 1 v = (Fintype.card (Sign I) : ℝ) * mass v := by
  rw [split_moment 0]
  simp only [term_zero,mass,mul_sum]

lemma term_bound (k : ℕ) (i : I) (v : I → ℂ) :
    (∑ a, term k i v a) ≤ (2*((2*k:ℕ)+1:ℝ)*‖v i‖^2)*moment k v := by
  have h := (pair_sum k i v).trans_le (sum_le_sum (fun a _ => pair_bound k i v a))
  rw [← mul_sum,sum_add_distrib,
    Equiv.sum_comp (flip i) (fun a => ‖S a v‖^(2*k))] at h
  unfold moment
  linarith

lemma step (k : ℕ) (v : I → ℂ) : moment (k+1) v ≤ 2*((2*k:ℕ)+1:ℝ)*mass v*moment k v := by
  rw [split_moment]
  refine (sum_le_sum (fun i _ => term_bound k i v)).trans ?_
  rw [← sum_mul,← mul_sum]
  exact le_rfl

lemma fourth {v : I → ℂ} (hv : mass v=1) : moment 2 v ≤ 6*(Fintype.card (Sign I) : ℝ) := by
  have h := step 1 v
  rw [second,hv] at h
  norm_num at h ⊢
  exact h

lemma moments (v : I → ℂ) (k : ℕ) : moment k v ≤ (4*(k:ℝ)*mass v)^k * Fintype.card (Sign I) := by
  have hm := mass_nonneg v
  induction k with
  | zero => simp [moment]
  | succ k ih =>
    refine (step k v).trans ?_
    rw [pow_succ',mul_assoc (4*((k+1:ℕ):ℝ)*mass v)]
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hm)
      (ih.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hm) k)
        (by positivity))) (moment_nonneg _ _) (by positivity)
    · push_cast; linarith
    · push_cast; linarith

/-! A small-ball estimate at one half and a Markov estimate obtained
from the high even moment. The bounds have integral numerators. -/
open Classical

lemma moment_cut (x : ℝ) (hx : 0≤x) : 16*x^2 + 64*(if x<1/2 then (1:ℝ) else 0) ≤ 68+x^4 := by
  split
  · next h => nlinarith [pow_nonneg hx 4]
  · nlinarith [sq_nonneg (x^2-8)]

lemma sign_small (v : I → ℂ) (hv : mass v=1) :
    32*(univ.filter (fun a : Sign I => ‖S a v‖<1/2)).card ≤ 29*Fintype.card (Sign I) := by
  have h := sum_le_sum (s:=univ) (fun a : Sign I => fun _ => moment_cut ‖S a v‖ (norm_nonneg _))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_boole,sum_const,
    card_univ,nsmul_eq_mul] at h
  have h₂ := second v
  have h₄ := fourth hv
  change (∑ a : Sign I, ‖S a v‖^2) = _ at h₂
  change (∑ a : Sign I, ‖S a v‖^4) ≤ _ at h₄
  rw [h₂,hv] at h
  have hr : 32*((univ.filter (fun a : Sign I => ‖S a v‖<1/2)).card : ℝ)
      ≤ 29*(Fintype.card (Sign I) : ℝ) := by linarith
  exact_mod_cast hr

lemma sign_tail (v : I → ℂ) {k : ℕ} {δ : ℝ} (hd : 0<δ) (hm : 8*(k:ℝ)*mass v ≤ δ^2) :
    2^k * (univ.filter (fun a : Sign I => δ < ‖S a v‖)).card ≤ Fintype.card (Sign I) := by
  let bad := univ.filter (fun a : Sign I => δ < ‖S a v‖)
  have lower : (bad.card:ℝ) * δ^(2*k) ≤ moment k v := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ bad)
      (f:=fun a => ‖S a v‖^(2*k)) (fun _ _ _ => by positivity))
    exact sum_le_sum fun a ha => pow_le_pow_left₀ hd.le (mem_filter.mp ha).2.le _
  have hv := mass_nonneg v
  have rate : 2^k*(4*(k:ℝ)*mass v)^k ≤ δ^(2*k) := by
    rw [← mul_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have bound : 2^k * (bad.card : ℝ) ≤ (Fintype.card (Sign I) : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0<δ^(2*k) by positivity)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (lower.trans (moments v k)) (by positivity)).trans ?_
    rw [← mul_assoc,mul_comm (Fintype.card (Sign I) : ℝ)]
    exact mul_le_mul_of_nonneg_right rate (by positivity)
  exact_mod_cast bound
end Rademacher
