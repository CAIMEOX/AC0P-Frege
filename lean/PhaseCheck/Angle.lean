import PhaseCheck.Rotation

noncomputable section
namespace PhaseCheck
open SpectrumCheck Finset

def direction (x : ℂ) := if x=0 then 1 else x / (‖x‖ : ℂ)
@[simp] lemma direction_unit (x : ℂ) : ‖direction x‖=1 := by
  unfold direction
  split
  · exact norm_one
  · next hx =>
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
       div_self (norm_ne_zero_iff.mpr hx)]

@[simp] lemma radius_direction (x : ℂ) : (‖x‖ : ℂ) * direction x = x := by
  unfold direction
  split
  · next h => simp [h]
  · next h =>
    have e : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [mul_div_cancel₀ _ e]

lemma power_eq (q : ℕ) (x : ℂ) : phasePower q x = (‖x‖:ℂ) * (direction x)^q := by
  by_cases h : x=0
  · simp [phasePower,h]
  · rw [phasePower,direction,ite_eq_right h]

@[simp] lemma power_norm (q : ℕ) (x : ℂ) : ‖phasePower q x‖=‖x‖ := by
  rw [power_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    norm_pow,direction_unit,one_pow,mul_one]

lemma diff_directions (x y : ℂ) : ‖x‖ * ‖direction x - direction y‖ ≤ 2*‖x-y‖ := by
  have h : (‖x‖:ℂ) * (direction x-direction y) =
      x-y + ((‖y‖:ℂ)-(‖x‖:ℂ)) * direction y := by
    rw [mul_sub,radius_direction,sub_mul,radius_direction]
    ring
  calc
    _ = ‖(‖x‖:ℂ) * (direction x-direction y)‖ := by simp
    _ ≤ _ := by
      rw [h]
      apply (norm_add_le _ _).trans
      rw [norm_mul,direction_unit,mul_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,two_mul,abs_sub_comm]
      exact add_le_add le_rfl (abs_norm_sub_norm_le _ _)

lemma circle_power {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (q : ℕ) : ‖x^q-y^q‖ ≤ q*‖x-y‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show x^(q+1)-y^(q+1)=(x^q-y^q)*x+y^q*(x-y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul (y^q),norm_pow,hy,hx,one_pow,one_mul,mul_one,
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

lemma power_lipschitz (q : ℕ) (hq : q ≤ 3) (x y : ℂ) :
    ‖phasePower q x - phasePower q y‖ ≤ 7 * ‖x-y‖ := by
  have he : phasePower q x - phasePower q y =
      (‖x‖:ℂ)*(direction x ^ q-direction y ^ q) +
        ((‖x‖:ℂ)-(‖y‖:ℂ))*direction y ^ q := by rw [power_eq,power_eq]; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul ((‖x‖:ℂ)-(‖y‖:ℂ)),norm_pow,direction_unit,
    one_pow,mul_one,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_left (circle_power (direction_unit x) (direction_unit y) q)
      (norm_nonneg x)
  rw [mul_left_comm ‖x‖] at h1
  have h2 := mul_le_mul_of_nonneg_left (diff_directions x y) (Nat.cast_nonneg (α:=ℝ) q)
  have h3 := mul_le_mul_of_nonneg_right (show (q:ℝ) ≤ 3 by exact_mod_cast hq)
    (show 0 ≤ 2*‖x-y‖ by positivity)
  linarith [abs_norm_sub_norm_le x y]
variable {I : Type} [Fintype I]

theorem power_mass (q : ℕ) (v : Vec I) :
    mass (fun i => phasePower q (v i)) = mass v := by simp [mass]

theorem power_close (q : ℕ) (hq : q ≤ 3) (u v : Vec I) :
    (∑ i, ‖phasePower q (u i) - phasePower q (v i)‖^2) ≤
    49*∑ i, ‖u i-v i‖^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply (pow_le_pow_left₀ (norm_nonneg _) (power_lipschitz q hq (u i) (v i)) 2).trans
  exact le_of_eq (by ring)
end PhaseCheck

/-! Maximizing the real score is nearest-root rounding. At ties we only
use the maximizing property; equivariance will be enforced separately. -/
namespace PhaseCheck.Roots
open Finset SpectrumCheck
open scoped Classical
variable {Z I : Type} [Field Z] [Fintype Z] (r : Roots Z)

def score (θ x : ℂ) (j : Z) : ℝ := (θ*x*r.ζ (-j)).re
def choose (θ x : ℂ) : Z := (exists_max_image univ (r.score θ x) univ_nonempty).choose
lemma winner (θ x : ℂ) (j : Z) : r.score θ x j ≤ r.score θ x (r.choose θ x) :=
  (exists_max_image univ (r.score θ x) univ_nonempty).choose_spec.2 j (mem_univ _)

lemma move_score (θ x : ℂ) (a j : Z) : r.score θ (r.ζ a*x) (j+a)=r.score θ x j := by
  have h : r.ζ a * r.ζ (-(j+a)) = r.ζ (-j) := by rw [← r.add]; congr 1; abel
  rw [score,score,show θ*(r.ζ a*x)*r.ζ (-(j+a))=θ*x*(r.ζ a*r.ζ (-(j+a))) by ring,h]

lemma score_bound {θ : ℂ} (hθ : ‖θ‖=1) (x y : ℂ) (j : Z) :
    r.score θ x j - r.score θ y j ≤ ‖x-y‖ := by
  rw [score,score,← Complex.sub_re,← sub_mul,← mul_sub]
  have h := Complex.abs_re_le_norm (θ*(x-y)*r.ζ (-j))
  rw [norm_mul,norm_mul,r.unit,hθ,one_mul,mul_one] at h
  exact (le_abs_self _).trans h

def Separated (δ : ℝ) (θ x : ℂ) : Prop := ∀ i j, i ≠ j → δ ≤ |r.score θ x i-r.score θ x j|
lemma gap {δ : ℝ} {θ x : ℂ} (hθ : ‖θ‖=1) (hs : r.Separated δ θ x)
    (z : ℂ) (a : Z) (hne : r.choose θ z ≠ r.choose θ x+a) :
    δ ≤ 2*‖z-r.ζ a*x‖ := by
  let j := r.choose θ z - a
  let i := r.choose θ x
  have hj : j+a=r.choose θ z := sub_add_cancel _ _
  have he : i≠j := fun h => hne (hj.symm.trans (congrArg (·+a) h.symm))
  have h₁ := hs i j he
  rw [abs_of_nonneg (sub_nonneg.mpr (r.winner θ x j))] at h₁
  have h₂ := r.score_bound hθ (r.ζ a*x) z (i+a)
  rw [r.move_score,norm_sub_rev] at h₂
  have h₃ := r.score_bound hθ z (r.ζ a*x) (j+a)
  rw [r.move_score,hj] at h₃
  linarith [r.winner θ z (i+a)]
variable [Fintype I]

def damaged (δ : ℝ) (θ x : Vec I) := univ.filter (fun i => ¬r.Separated δ (θ i) (x i))
def errors (θ x z : Vec I) (a : I → Z) :=
  univ.filter fun i => r.choose (θ i) (z i) ≠ r.choose (θ i) (x i) + a i

lemma error_bound {δ : ℝ} (hδ : 0 < δ) {θ : Vec I} (hθ : ∀ i, ‖θ i‖=1) (x z : Vec I) (a : I → Z) :
    δ^2 * ((r.errors θ x z a \ r.damaged δ θ x).card:ℝ) ≤
      4 * ∑ i, ‖z i-r.ζ (a i)*x i‖^2 := by
  let S := r.errors θ x z a \ r.damaged δ θ x
  calc
    _ = ∑ _i ∈ S, δ^2 := by simp only [S,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ S, 4 * ‖z i-r.ζ (a i)*x i‖^2 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      have he : r.Separated δ (θ i) (x i) := by_contra fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
      have h := r.gap (hθ i) he (z i) (a i) (mem_filter.mp hm).2
      nlinarith [pow_le_pow_left₀ hδ.le h 2]
    _ ≤ ∑ i, 4 * ‖z i-r.ζ (a i)*x i‖^2 := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)
    _ = _ := by rw [mul_sum]

lemma compare_counts {δ : ℝ} (hδ : 0 < δ) {θ : Vec I} (hθ : ∀ i, ‖θ i‖=1)
    (x z z' : Vec I) (a a' : I → Z) {D : ℝ} (h : ∑ i, ‖z i-r.ζ (a i)*x i‖^2 ≤ D)
    (h' : ∑ i, ‖z' i-r.ζ (a' i)*x i‖^2 ≤ D) (R : I → Prop) [DecidablePred R]
    (hr : ∀ i, R i → ¬ r.Separated δ (θ i) (x i) ∨
      r.choose (θ i) (z i) ≠ r.choose (θ i) (x i) + a i ∨
      r.choose (θ i) (z' i) ≠ r.choose (θ i) (x i) + a' i) :
    δ^2 * ((univ.filter R).card:ℝ) ≤ δ^2 * ((r.damaged δ θ x).card:ℝ) + 8*D := by
  let S := r.damaged δ θ x
  let A := r.errors θ x z a \ S
  let B := r.errors θ x z' a' \ S
  have sub : univ.filter R ⊆ S ∪ (A ∪ B) := by
    intro i hi
    by_cases hs : i ∈ S
    · exact mem_union_left _ hs
    rw [mem_union,or_iff_right hs,mem_union]
    rcases hr i (mem_filter.mp hi).2 with h|h|h
    · exact (hs (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
    · exact Or.inl (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hs⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hs⟩)
  have hc : (univ.filter R).card ≤ S.card + (A.card+B.card) :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le A B) _))
  have hc' : ((univ.filter R).card:ℝ) ≤ S.card + ((A.card:ℝ)+B.card) := by exact_mod_cast hc
  have h1 : δ^2*(A.card:ℝ) ≤ 4*D := (r.error_bound hδ hθ x z a).trans (by linarith)
  have h2 : δ^2*(B.card:ℝ) ≤ 4*D := (r.error_bound hδ hθ x z' a').trans (by linarith)
  change _ ≤ δ^2 * (S.card:ℝ) + _
  linarith [mul_le_mul_of_nonneg_left hc' (sq_nonneg δ)]
end PhaseCheck.Roots

/-! For a fixed pair of scores, at most one bad direction. -/
namespace PhaseCheck
open Finset
open scoped Classical

def slope (j : Fin 2048) : ℂ := 1 + (j.val:ℂ)*Complex.I
def angle (j : Fin 2048) := direction (slope j)
@[simp] lemma angle_unit (j : Fin 2048) : ‖angle j‖=1 := direction_unit _
lemma slope_bound (j : Fin 2048) : ‖slope j‖ ≤ 2048 := by
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_natCast]
  exact_mod_cast show 1+j.val ≤ 2048 by omega

lemma small_score {δ : ℝ} (x : ℂ) (j : Fin 2048) (h : |(angle j * x).re| < δ) :
    |x.re-(j.val:ℝ)*x.im| < 2048*δ := by
  have e : x.re-(j.val:ℝ)*x.im=‖slope j‖ * (angle j*x).re := by
    have hh := congrArg Complex.re
      (show (‖slope j‖:ℂ)* (angle j * x) = slope j * x by
        rw [← mul_assoc,angle,radius_direction])
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
    rw [hh]
    simp [slope,Complex.mul_re]
  rw [e,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (slope_bound j) (abs_nonneg _))
    (mul_lt_mul_of_pos_left h (by norm_num))

lemma unique_bad {δ : ℝ} (hδ : 0 < δ) (x : ℂ) (hx : 10^9 * δ < ‖x‖)
    {i j : Fin 2048} (hi : |(angle i*x).re| < δ) (hj : |(angle j*x).re| < δ) :
    i=j := by
  have helper (k l : Fin 2048) (hk : |(angle k*x).re| < δ)
      (hl : |(angle l*x).re| < δ) (hkl : k<l) : False := by
    have h := small_score x k hk
    have h' := small_score x l hl
    have hd : (k.val:ℝ) + 1 ≤ l.val := by
      exact_mod_cast show k.val+1 ≤ l.val by omega
    have hu : (k.val:ℝ) ≤ 2048 := by exact_mod_cast k.isLt.le
    have g := abs_sub (x.re-(k.val:ℝ)*x.im) (x.re-(l.val:ℝ)*x.im)
    rw [show x.re-(k.val:ℝ)*x.im-(x.re-(l.val:ℝ)*x.im) =
        ((l.val:ℝ)-k.val)*x.im by ring,abs_mul,abs_of_nonneg (show 0 ≤
        (l.val:ℝ)-k.val by linarith)] at g
    have him : |x.im| < 4096*δ := by
      nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg x.im)]
    have hre := abs_sub (x.re-(k.val:ℝ)*x.im) (-(k.val:ℝ)*x.im)
    rw [neg_mul,sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,abs_of_nonneg
      (Nat.cast_nonneg k.val : (0:ℝ) ≤ k.val)] at hre
    nlinarith [Complex.norm_le_abs_re_add_abs_im x,
      mul_le_mul_of_nonneg_right hu (abs_nonneg x.im)]
  rcases lt_trichotomy i j with h|h|h
  · exact (helper i j hi hj h).elim
  · exact h
  · exact (helper j i hj hi h).elim
namespace Roots
variable {Z : Type} [Field Z] [Fintype Z] (r : Roots Z)

lemma root_separation (hz : Fintype.card Z ≤ 3) {i j : Z} (hij : i ≠ j) :
    1 ≤ ‖r.ζ i - r.ζ j‖ := by
  have h0 : r.ζ i-r.ζ j ≠ 0 := sub_ne_zero.mpr (fun h => hij (r.inj h))
  have he := (r.period i).trans (r.period j).symm
  have h₂ : 1<Fintype.card Z := Fintype.one_lt_card
  rcases (show Fintype.card Z = 2 ∨ Fintype.card Z = 3 from by omega) with h|h
  · rw [h,← sub_eq_zero, sq_sub_sq] at he
    have hs := (mul_eq_zero.mp he).resolve_right h0
    have ht : r.ζ i-r.ζ j = 2*r.ζ i := by
      rw [show r.ζ j = -r.ζ i by exact eq_neg_of_add_eq_zero_right hs]
      ring
    rw [ht,norm_mul,r.unit,mul_one]
    norm_num
  · rw [h] at he
    have hq : r.ζ i^2+r.ζ i*r.ζ j+r.ζ j^2=0 := by
      apply (mul_eq_zero.mp (show (r.ζ i-r.ζ j)*(r.ζ i^2+r.ζ i*r.ζ j+r.ζ j^2)=0 from by
        rw [show (r.ζ i-r.ζ j)*(r.ζ i^2+r.ζ i*r.ζ j+r.ζ j^2)=
          r.ζ i^3-r.ζ j^3 by ring,he,sub_self])).resolve_left h0
    have hsq : (r.ζ i-r.ζ j)^2 = -(3:ℂ)*r.ζ i*r.ζ j := by
      rw [← add_zero (-(3:ℂ)*r.ζ i*r.ζ j),← hq]
      ring
    have hnorm := congrArg (fun z : ℂ => ‖z‖) hsq
    simp only [norm_pow,norm_mul,norm_neg,r.unit,mul_one] at hnorm
    norm_num at hnorm
    nlinarith [norm_nonneg (r.ζ i-r.ζ j)]

theorem angle_count (hz : Fintype.card Z ≤ 3) {δ : ℝ} (hδ : 0 < δ) (x : ℂ) (hx : 10^9 * δ < ‖x‖) :
    (univ.filter fun j : Fin 2048 => ¬r.Separated δ (angle j) x).card ≤ 9 := by
  let bad (a : Z × Z) := univ.filter fun j : Fin 2048 =>
    a.1≠a.2 ∧ |r.score (angle j) x a.1-r.score (angle j) x a.2| < δ
  have hb (a : Z × Z) (_ : a ∈ univ) : (bad a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨he,h₁⟩ := (mem_filter.mp hi).2
    obtain ⟨_,h₂⟩ := (mem_filter.mp hj).2
    let w := x*(r.ζ (-a.1)-r.ζ (-a.2))
    have hw : 10^9 * δ < ‖w‖ := by
      have sep := r.root_separation hz (show -a.1 ≠ -a.2 from fun h => he (neg_injective h))
      rw [show w = _ from rfl,norm_mul]
      exact hx.trans_le (le_mul_of_one_le_right (norm_nonneg _) sep)
    have same (k : Fin 2048) : (angle k*w).re =
        r.score (angle k) x a.1-r.score (angle k) x a.2 := by
      simp only [w,← mul_assoc,mul_sub,Complex.sub_re,score]
    apply unique_bad hδ w hw
    · rwa [same]
    · rwa [same]
  have sub : (univ.filter fun j : Fin 2048 => ¬r.Separated δ (angle j) x) ⊆
      univ.biUnion bad := by
    intro j hj
    have h := (mem_filter.mp hj).2
    unfold Separated at h
    push Not at h
    obtain ⟨a,b,hne,ht⟩ := h
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,ht⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ _ 1 hb).trans
  rw [card_univ,Fintype.card_prod,mul_one]
  exact Nat.mul_le_mul hz hz
end Roots
end PhaseCheck
