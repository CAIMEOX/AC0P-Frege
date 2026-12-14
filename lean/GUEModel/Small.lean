import GUEModel.Moments
import ModFrege.Result

noncomputable section
/-! For a fixed pair of coordinates, at most one of a million separated
slopes can witness a very small first coordinate with positive second mass. -/
namespace GUEModel
open Matrix MeasureTheory ProbabilityTheory Finset
open scoped Classical
variable {b : ℕ} {i j : Fin b}

def slope (k : Fin 1000000) : ℝ := (k.val : ℝ)/1000000
lemma slope_nn (k : Fin 1000000) : 0 ≤ slope k := by unfold slope; positivity
lemma slope_le (k : Fin 1000000) : slope k ≤ 1 := by
  have h : (k.val:ℝ) < 1000000 := by exact_mod_cast k.isLt
  unfold slope
  linarith

lemma slope_sep {k k' : Fin 1000000} (h : k ≠ k') : (1:ℝ)/1000000 ≤ |slope k - slope k'| := by
  unfold slope
  rcases lt_or_gt_of_ne h with hl|hl
  · have he : (k.val:ℝ)+1 ≤ k'.val := by exact_mod_cast (show k.val+1 ≤ k'.val from hl)
    exact le_trans (by linarith) (neg_le_abs _)
  · have he : (k'.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show k'.val+1 ≤ k.val from hl)
    exact le_trans (by linarith) (le_abs_self _)

def payment (a d : ℝ) : ℝ := if 10^16*a ≤ d then d else 0
lemma payment_nn {a d : ℝ} (hd : 0 ≤ d) : 0 ≤ payment a d := by
  unfold payment
  split <;> first | exact hd | exact le_rfl

lemma payment_le (a : ℝ) {d : ℝ} (hd : 0 ≤ d) : payment a d ≤ d := by
  unfold payment
  split <;> first | exact hd | exact le_rfl

lemma payment_lo (a d : ℝ) (ha : 0 ≤ a) : d - 10^16*a ≤ payment a d := by
  unfold payment
  split <;> linarith

def paid (g : ℝ) (i j : Fin b) (x : Space b) := payment (height g i x) (height g j x)
lemma paid_nn (g : ℝ) (i j : Fin b) (x : Space b) : 0 ≤ paid g i j x :=
  payment_nn (height_nonneg _ _ _)

lemma measurable_paid (g : ℝ) (i j : Fin b) : Measurable (paid g i j) := by
  exact Measurable.ite (measurableSet_le (measurable_const.mul (measurable_height _ _))
    (measurable_height _ _)) (measurable_height _ _) measurable_const

lemma paid_int (g : ℝ) (i j : Fin b) : Integrable (paid g i j) (γ b) := by
  refine Integrable.of_bound (measurable_paid _ _ _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (paid_nn _ _ _ _)]
  exact (payment_le _ (height_nonneg g j x)).trans (height_le _ _ _)

lemma num_right (x y : ℂ) (k : Fin 1000000) : ‖y-(slope k : ℂ)*x‖ ≤ ‖y‖ + ‖x‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (slope_nn k)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (slope_le k))

private lemma near (x y : ℂ) (k : Fin 1000000) (h : payment ((‖x+(slope k:ℂ)*y‖/den (slope k))^2)
      ((‖y-(slope k:ℂ)*x‖/den (slope k))^2) ≠ 0) :
    0 < ‖y‖ ∧ 10^8 * ‖x+(slope k:ℂ)*y‖ ≤ 3*‖y‖ := by
  let t := slope k
  have hd := den_pos t
  unfold payment at h
  split at h
  next hsmall =>
    have h₁ : 10^8 * (‖x+(t:ℂ)*y‖/den t) ≤ ‖y-(t:ℂ)*x‖/den t := by
      have hn : 0 ≤ ‖y-(t:ℂ)*x‖/den t := div_nonneg (norm_nonneg _) hd.le
      change 10^16 * (‖x+(t:ℂ)*y‖/den t)^2 ≤ (‖y-(t:ℂ)*x‖/den t)^2 at hsmall
      nlinarith only [hsmall,hn]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hd] at h₁
    have h₂ : ‖x‖ ≤ ‖x+(t:ℂ)*y‖ + ‖y‖ := by
      have ht := norm_sub_le (x+(t:ℂ)*y) ((t:ℂ)*y)
      rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg (slope_nn _)] at ht
      exact ht.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (slope_le _)))
    have h₃ : 10^8 * ‖x+(t:ℂ)*y‖ ≤ 3*‖y‖ := by
      linarith only [h₁,h₂,num_right x y k,norm_nonneg y]
    refine ⟨?_,h₃⟩
    by_contra! hzero
    have hy : y = 0 := norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
    have hx : x = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))
    simp [hx,hy] at h
  next => contradiction

lemma paid_near (h : i ≠ j) (g : ℝ) (x : Space b) (k : Fin 1000000)
    (hs : paid g i j (rotate (plane i j (slope k)) x) ≠ 0) :
    0 < ‖topVec g x j‖ ∧
    10^8 * ‖topVec g x i+(slope k:ℂ)*topVec g x j‖ ≤ 3*‖topVec g x j‖ := by
  unfold paid at hs
  rw [height_rotate (plane_unitary h _),height_rotate (plane_unitary h _),
    plane_left h, plane_right h] at hs
  exact near _ _ _ hs

lemma paid_unique (h : i ≠ j) (g : ℝ) (x : Space b) (k k' : Fin 1000000)
    (hs : paid g i j (rotate (plane i j (slope k)) x) ≠ 0)
    (hs' : paid g i j (rotate (plane i j (slope k')) x) ≠ 0) : k=k' := by
  obtain ⟨hn,h₁⟩ := paid_near h g x k hs
  have h₂ := (paid_near h g x k' hs').2
  by_contra hn'
  let a := topVec g x i
  let z := topVec g x j
  have e := norm_sub_le (a+(slope k:ℂ)*z) (a+(slope k':ℂ)*z)
  rw [add_sub_add_left_eq_sub,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs] at e
  have he := (mul_le_mul_of_nonneg_right (slope_sep hn') hn.le).trans e
  linarith only [hn,h₁,h₂,he]

/-! Average the separated slopes and sum all pairs. -/
lemma paid_bound (h : i ≠ j) (g : ℝ) (x : Space b) (k : Fin 1000000) :
    paid g i j (rotate (plane i j (slope k)) x) ≤
      2 * (height g i x + height g j x) := by
  apply (payment_le _ (height_nonneg g j _)).trans
  rw [height_rotate (plane_unitary h _), plane_right h]
  have he : 1 ≤ den (slope k) := by
    nlinarith [den_sq (slope k), den_pos (slope k), sq_nonneg (slope k)]
  have h₁ := (div_le_self (norm_nonneg _) he).trans
    (num_right (topVec g x i) (topVec g x j) k)
  apply (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (den_pos _).le) h₁ 2).trans
  unfold height
  nlinarith [sq_nonneg (‖topVec g x i‖-‖topVec g x j‖)]

lemma paid_slopes (h : i ≠ j) (g : ℝ) (x : Space b) :
    ∑ k : Fin 1000000, paid g i j (rotate (plane i j (slope k)) x) ≤
      2 * (height g i x + height g j x) := by
  by_cases h0 : ∀ k, paid g i j (rotate (plane i j (slope k)) x) = 0
  · simp only [h0, sum_const_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (height_nonneg _ _ _) (height_nonneg _ _ _))
  push Not at h0
  obtain ⟨k,hk⟩ := h0
  rw [sum_eq_single k]
  · exact paid_bound h g x k
  · intro k' _ hn; exact by_contra fun hp => hn (paid_unique h g x k' k hp hk)
  · simp

lemma height_int (g : ℝ) (i : Fin b) : Integrable (height g i) (γ b) := by
  simpa using heightPow_int g 1 i

lemma paid_average (g : ℝ) (i j : Fin b) :
    1000000 * (∫ x, paid g i j x ∂γ b) ≤
      2 * ((∫ x, height g i x ∂γ b) + (∫ x, height g j x ∂γ b)) := by
  by_cases hij : i=j
  · subst j
    have e : (fun x => paid g i i x) = fun _ => (0:ℝ) := by
      funext x
      unfold paid payment
      split <;> linarith [height_nonneg g i x]
    rw [e,integral_zero]
    have hn : 0 ≤ ∫ x, height g i x ∂γ b := integral_nonneg (height_nonneg _ _)
    linarith
  let f := fun (k : Fin 1000000) (x : Space b) => paid g i j (rotate (plane i j (slope k)) x)
  have hf (k : Fin 1000000) : Integrable (f k) (γ b) :=
    ((rotate_preserving _ (plane_unitary hij (slope k))).integrable_comp
      (measurable_paid g i j).aestronglyMeasurable).mpr (paid_int _ _ _)
  have he (k : Fin 1000000) : (∫ x, f k x ∂γ b) = ∫ x, paid g i j x ∂γ b :=
    integral_rotate (plane_unitary hij _) _ (measurable_paid g i j)
  have hs : (∫ x, ∑ k, f k x ∂γ b) ≤ ∫ x, 2 * (height g i x + height g j x) ∂γ b :=
    integral_mono (integrable_finsetSum _ (fun k _ => hf k))
      (((height_int g i).add (height_int g j)).const_mul 2) (paid_slopes hij g)
  rw [integral_finsetSum _ (fun k _ => hf k),integral_const_mul,
    integral_add (height_int g i) (height_int g j)] at hs
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  exact hs

def total (g : ℝ) (x : Space b) := ∑ i, ∑ j, paid g i j x
lemma total_nn (g : ℝ) (x : Space b) : 0 ≤ total g x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => paid_nn _ _ _ _

lemma total_int (g : ℝ) : Integrable (total g) (γ b) :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => paid_int _ _ _

theorem total_bound (b : ℕ) (g : ℝ) : 1000000 * (∫ x, total g x ∂γ b) ≤ 4*b := by
  have he : (∫ x, total g x ∂γ b) = ∑ i : Fin b, ∑ j : Fin b, ∫ x, paid g i j x ∂γ b := by
    unfold total
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      fun j _ => paid_int g i j)]
    exact sum_congr rfl fun _ _ => integral_finsetSum _ fun _ _ => paid_int _ _ _
  have hm := sum_le_sum (s:=univ) fun (i : Fin b) _ =>
    sum_le_sum (s:=univ) fun j _ => paid_average g i j
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  rw [he]
  apply hm.trans
  have h₀ : ∑ i : Fin b, (∫ x, height g i x ∂γ b) ≤ 1 := by
    simpa [moment] using moment_total (b:=b) g (by decide : 0 < 200)
  linarith [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) b)]

/-! Few very small coordinates, with the constants used by the rounding proof. -/
open SpectrumCheck ModFrege.Sampling
variable {L : ℕ}

def Small (g : ℝ) (L : ℕ) (x : Space b) := Eligible g x ∧ ¬ Delocalized L (topVec g x)
lemma small_numeric (hL : 10^60 ≤ L) (hb : b < (L+1)^100) :
    (b:ℝ) * (10^16 * (((L:ℝ)^52)⁻¹)^2) ≤ 1/2 := by
  have hl : (10:ℝ)^60 ≤ L := by exact_mod_cast hL
  have hl' : 0 < (L:ℝ) := by linarith
  have h : (b:ℝ) ≤ (L+1:ℝ)^100 := by exact_mod_cast hb.le
  apply (mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by positivity)
    (show (L+1:ℝ) ≤ (2:ℝ)*L by linarith) _)) (by positivity : 0 ≤ 10^16 *
      (((L:ℝ)^52)⁻¹)^2)).trans
  rw [mul_pow,inv_pow,← pow_mul, show 52*2 = 100 + 4 by decide,pow_add]
  have e : (2:ℝ)^100 * 10^16 * 2 ≤ (L:ℝ)^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 4)
  field_simp
  linarith

lemma small_row (hL : 10^60 ≤ L) (hb : b < (L+1)^100) {x : Space b} {g : ℝ}
    (he : Eligible g x) (i : Fin b) (hi : ‖topVec g x i‖ ≤ ((L:ℝ)^52)⁻¹) :
    1/2 ≤ ∑ j, paid g i j x := by
  obtain ⟨_,hg⟩ := topVec_good he
  have hmass : ∑ j, height g j x = 1 := hg.unit
  have hm := sum_le_sum (s:=univ) fun (j : Fin b) _ =>
    payment_lo _ (height g j x) (height_nonneg g i x)
  rw [sum_sub_distrib,hmass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  apply le_trans _ hm
  have hs : height g i x ≤ (((L:ℝ)^52)⁻¹)^2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
  have h := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 10^16))
    (Nat.cast_nonneg (α:=ℝ) b)).trans (small_numeric hL hb)
  linarith

lemma small_total (hL : 10^60 ≤ L) (hb : b < (L+1)^100) {x : Space b} {g : ℝ}
    (h : Small g L x) : (b:ℝ)/1024 ≤ total g x := by
  let S := univ.filter fun i => ‖topVec g x i‖ ≤ ((L:ℝ)^52)⁻¹
  have hs : b < 512*S.card := lt_of_not_ge h.2
  have hc : (b:ℝ) < 512*S.card := by exact_mod_cast hs
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ)/2 := by rw [sum_const,nsmul_eq_mul]; linarith
    _ ≤ ∑ i ∈ S, ∑ j, paid g i j x :=
      sum_le_sum fun i hi => small_row hL hb h.1 i (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ =>
      sum_nonneg fun j _ => paid_nn _ _ _ _

theorem small_bound (g : ℝ) (hL : 10^60 ≤ L) (hlo : L^100 ≤ b) (hb : b < (L+1)^100) :
    (γ b).real {x | Small g L x} ≤ 1/64 := by
  have hbp : 0 < b := lt_of_lt_of_le (pow_pos (show 0 < L by omega) _) hlo
  have sub : {x : Space b | Small g L x} ⊆ {x | (b:ℝ)/1024 ≤ total g x} :=
    fun _ h => small_total hL hb h
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (total_nn (b:=b) g)) (total_int g) ((b:ℝ)/1024)
  apply (measureReal_mono sub).trans
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ)/1024 by positivity)
  linarith only [hm,total_bound b g, show (0:ℝ) < b by positivity]
end GUEModel
