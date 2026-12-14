import GUEModel.Height

noncomputable section
/-! Two-coordinate real rotations of a complex vector. -/
namespace GUEModel
open Matrix SpectrumCheck MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate Classical
variable {b : ℕ} {i j : Fin b}

def den (t : ℝ) := Real.sqrt (1+t^2)
lemma den_pos (t : ℝ) : 0 < den t := by unfold den; positivity
lemma den_sq (t : ℝ) : den t ^ 2 = 1 + t^2 := Real.sq_sqrt (by positivity)
def plane (i j : Fin b) (t : ℝ) : Mat b :=
  Matrix.of fun k l =>
    if k=i then ((if i=l then 1 else 0) + (if j=l then (t:ℂ) else 0)) / (den t : ℂ)
    else if k=j then ((if j=l then 1 else 0) - (if i=l then (t:ℂ) else 0)) / (den t : ℂ)
    else if k=l then 1 else 0

lemma plane_apply (h : i ≠ j) (t : ℝ) (u : V b) (k : Fin b) : (plane i j t *ᵥ u) k =
      if k=i then (u i + (t:ℂ)*u j)/(den t : ℂ)
      else if k=j then (u j - (t:ℂ)*u i)/(den t : ℂ)
      else u k := by
  by_cases hi : k=i
  · subst k
    simp [plane, Matrix.mulVec, dotProduct, div_mul_eq_mul_div, add_mul,
      ← Finset.sum_div, Finset.sum_add_distrib, ite_mul]
  by_cases hj : k=j
  · subst k
    simp [plane, Matrix.mulVec, dotProduct, h.symm, div_mul_eq_mul_div, sub_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, ite_mul]
  simp [plane, Matrix.mulVec, dotProduct, hi, hj]

lemma plane_unitary (h : i ≠ j) (t : ℝ) : (plane i j t)ᴴ * plane i j t = 1 := by
  rw [mul_eq_one_comm]
  ext k l
  change (plane i j t *ᵥ (fun m => conj (plane i j t l m))) k = _
  rw [plane_apply h]
  -- Only the two rotation coordinates differ from the identity.
  have split (r : Fin b) : r = i ∨ r = j ∨ (r ≠ i ∧ r ≠ j) := by tauto
  rcases split k with hk | hk | ⟨ki,kj⟩ <;> rcases split l with hl | hl | ⟨li,lj⟩
  all_goals subst_vars
  all_goals simp_all [plane, Matrix.one_apply, eq_comm]
  all_goals
    first
    | left; ring
    | have e : (den t : ℂ)^2 = 1+(t:ℂ)^2 := by exact_mod_cast den_sq t
      have hn : (den t : ℂ) ≠ 0 := by exact_mod_cast (den_pos t).ne'
      field_simp
      linear_combination -e

lemma plane_left (h : i ≠ j) (t : ℝ) (u : V b) :
    ‖(plane i j t *ᵥ u) i‖ = ‖u i + (t:ℂ)*u j‖ / den t := by
  rw [plane_apply h, ite_eq_left rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg (den_pos _).le]

lemma plane_right (h : i ≠ j) (t : ℝ) (u : V b) :
    ‖(plane i j t *ᵥ u) j‖ = ‖u j - (t:ℂ)*u i‖ / den t := by
  rw [plane_apply h, ite_eq_right h.symm, ite_eq_left rfl, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (den_pos _).le]

/-! A small fixed rotation gains a uniform fraction of a large power
of one coordinate, except for an error controlled by a mixed moment. -/
private lemma mix_one (x y a : ℝ) (ha : 0 ≤ a) (hu : a ≤ (x+(1/16)*y)/den (1/16)) (z c : ℝ)
    (hr : (x+(1/16)*y)^2 ≤ (1 + (1/16:ℝ)^2) * (c * z^2)) :
    a^2 ≤ c * z^2 := by
  have ht := (le_div_iff₀ (den_pos _)).mp hu
  have e := pow_le_pow_left₀ (mul_nonneg ha (den_pos _).le) ht 2
  rw [mul_pow, den_sq] at e
  nlinarith only [e,hr]

private lemma pair_ordered {k : ℕ} (hk : 1 ≤ k) (hk' : k < 200)
    (x y a d : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hu : a ≤ (x+(1/16)*y)/den (1/16)) (hv : d ≤ (y+(1/16)*x)/den (1/16)) (hxy : y ≤ x) :
    (a^2)^(k+1) + (d^2)^(k+1) ≤
      (999/1000)*((x^2)^(k+1)+(y^2)^(k+1)) +
      10^17*((x^2)^k*y^2+(y^2)^k*x^2) := by
  have hbase : 2 ≤ k+1 := by omega
  have hpos : 0 ≤ (x^2)^(k+1) := by positivity
  by_cases hs : 100*y ≤ x
  · have h₁ : a^2 ≤ 998/1000 * x^2 := by
      apply mix_one x y a ha hu x _
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hs),
        mul_nonneg hy (sub_nonneg.mpr hs)]
    have h₂ : d^2 ≤ 2/100 * x^2 := by
      apply mix_one y x d hd hv x _
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hs),
        mul_nonneg hy (sub_nonneg.mpr hs)]
    have hb (u c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (he : u^2 ≤ c * x^2) :
        (u^2)^(k+1) ≤ c^2 * (x^2)^(k+1) := by
      apply (pow_le_pow_left₀ (sq_nonneg _) he (k+1)).trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hc hc' hbase) hpos
    linarith only [hb a _ (by norm_num) (by norm_num) h₁,
      hb d _ (by norm_num) (by norm_num) h₂, hpos,
      show 0 ≤ (y^2)^(k+1) by positivity,
      show 0 ≤ (x^2)^k*y^2+(y^2)^k*x^2 by positivity]
  · have h₁ : a^2 ≤ (113/100)*x^2 := by
      apply mix_one x y a ha hu x _
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy),
        mul_nonneg hy (sub_nonneg.mpr hxy)]
    have h₂ : d^2 ≤ (113/100)*x^2 := by
      apply mix_one y x d hd hv x _
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy),
        mul_nonneg hy (sub_nonneg.mpr hxy)]
    have hb (u : ℝ) (he : u^2 ≤ (113/100)*x^2) :
        (u^2)^(k+1) ≤ 10^12 * (x^2)^(k+1) := by
      apply (pow_le_pow_left₀ (sq_nonneg _) he (k+1)).trans
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ hpos
      exact (pow_le_pow_right₀ (by norm_num) (show k+1 ≤ 200 by omega)).trans (by norm_num)
    have hc : x^2 ≤ 10000*y^2 := by nlinarith
    have hd' := mul_le_mul_of_nonneg_left hc (show 0 ≤ (x^2)^k by positivity)
    rw [← pow_succ] at hd'
    linarith only [hb a h₁, hb d h₂, hpos, hd',
      show 0 ≤ (y^2)^(k+1) by positivity, show 0 ≤ (y^2)^k*x^2 by positivity,
      show 0 ≤ (x^2)^k*y^2 by positivity]

theorem pair_bound (h : i ≠ j) {k : ℕ} (hk : 1 ≤ k) (hk' : k < 200) (u : V b) :
    (‖(plane i j (1/16) *ᵥ u) i‖^2)^(k+1) + (‖(plane i j (1/16) *ᵥ u) j‖^2)^(k+1) ≤
      (999/1000)*((‖u i‖^2)^(k+1)+(‖u j‖^2)^(k+1)) +
      10^17*((‖u i‖^2)^k*‖u j‖^2+(‖u j‖^2)^k*‖u i‖^2) := by
  have h₁ : ‖(plane i j (1/16) *ᵥ u) i‖ ≤ (‖u i‖+(1/16)*‖u j‖)/den (1/16) := by
    rw [plane_left h]
    apply div_le_div_of_nonneg_right _ (den_pos _).le
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h₂ : ‖(plane i j (1/16) *ᵥ u) j‖ ≤ (‖u j‖+(1/16)*‖u i‖)/den (1/16) := by
    rw [plane_right h]
    apply div_le_div_of_nonneg_right _ (den_pos _).le
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rcases le_total ‖u j‖ ‖u i‖ with hji | hij
  · exact pair_ordered hk hk' _ _ _ _ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) h₁ h₂ hji
  · have H := pair_ordered hk hk' _ _ _ _ (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) h₂ h₁ hij
    linarith only [H]

/-! Bounds for coordinate moments by finite rotations. -/
abbrev γ (b : ℕ) := stdGaussian (Space b)
def moment (g : ℝ) (k : ℕ) (i : Fin b) := ∫ x, height g i x ^ k ∂γ b
def mixed (g : ℝ) (k : ℕ) (i j : Fin b) := ∫ x, height g i x ^ k * height g j x ∂γ b
lemma heightPow_int (g : ℝ) (k : ℕ) (i : Fin b) :
    Integrable (fun x => height g i x ^ k) (γ b) := by
  refine Integrable.of_bound ((measurable_height g i).pow_const _).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (height_nonneg _ _ _) _)]
  exact pow_le_one₀ (height_nonneg _ _ _) (height_le _ _ _)

lemma mixed_int (g : ℝ) (k : ℕ) (i j : Fin b) :
    Integrable (fun x => height g i x ^ k * height g j x) (γ b) := by
  refine Integrable.of_bound (((measurable_height g i).pow_const _).mul
    (measurable_height g j)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  have hn := height_nonneg g i x
  have hn' := height_nonneg g j x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (pow_nonneg hn _) (height_le _ _ _)).trans
    (pow_le_one₀ hn (height_le _ _ _))

lemma sum_mixed (g : ℝ) (k : ℕ) (i : Fin b) : ∑ j, mixed g k i j ≤ moment g k i := by
  unfold mixed moment
  rw [← integral_finsetSum _ (fun j _ => mixed_int g k i j)]
  apply integral_mono (integrable_finsetSum _ (fun j _ => mixed_int g k i j)) (heightPow_int g k i)
  intro x
  dsimp only
  rw [← mul_sum]
  exact mul_le_of_le_one_right (pow_nonneg (height_nonneg _ _ _) _) (sum_height g x)

lemma pair_moment (g : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk' : k < 200) (i j : Fin b) :
    moment g (k+1) i + moment g (k+1) j ≤
      (999/1000)*(moment g (k+1) i + moment g (k+1) j) +
      10^17*(mixed g k i j + mixed g k j i) := by
  by_cases hij : i=j
  · subst j
    have e : mixed g k i i = moment g (k+1) i := by simp [mixed,moment,pow_succ]
    have nn : 0 ≤ moment g (k+1) i := integral_nonneg fun _ => pow_nonneg (height_nonneg _ _ _) _
    rw [e]
    linarith
  let U := plane i j (1/16)
  have hU := plane_unitary hij (1/16)
  let F := fun x => height g i x ^ (k+1) + height g j x ^ (k+1)
  have hf : Measurable F := ((measurable_height _ _).pow_const _).add
    ((measurable_height _ _).pow_const _)
  have hfi : Integrable F (γ b) := (heightPow_int _ _ _).add (heightPow_int _ _ _)
  have hrot : Integrable (fun x => F (rotate U x)) (γ b) :=
    ((rotate_preserving U hU).integrable_comp hf.aestronglyMeasurable).mpr hfi
  let C := fun x => height g i x ^ k * height g j x + height g j x ^ k * height g i x
  have hci : Integrable C (γ b) := (mixed_int _ _ _ _).add (mixed_int _ _ _ _)
  have hbound : (∫ x, F (rotate U x) ∂γ b) ≤
      ∫ x, (999/1000)*F x + 10^17*C x ∂γ b := by
    apply integral_mono hrot ((hfi.const_mul _).add (hci.const_mul _))
    intro x
    dsimp only [F,C,U]
    rw [height_rotate hU, height_rotate hU]
    exact pair_bound hij hk hk' (topVec g x)
  have hEF : (∫ x, F x ∂γ b) = moment g (k+1) i + moment g (k+1) j :=
    integral_add (heightPow_int _ _ _) (heightPow_int _ _ _)
  have hEC : (∫ x, C x ∂γ b) = mixed g k i j + mixed g k j i :=
    integral_add (mixed_int _ _ _ _) (mixed_int _ _ _ _)
  rw [integral_rotate hU _ hf, integral_add (hfi.const_mul _) (hci.const_mul _),
    integral_const_mul, integral_const_mul, hEF,hEC] at hbound
  exact hbound

lemma moment_step (g : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk' : k < 200) :
    (b:ℝ) * ∑ i : Fin b, moment g (k+1) i ≤ 10^20 * ∑ i : Fin b, moment g k i := by
  have he := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair_moment g hk hk' (i : Fin b) j
  have hmix : ∑ i : Fin b, ∑ j : Fin b, mixed g k i j ≤ ∑ i : Fin b, moment g k i :=
    sum_le_sum fun _ _ => sum_mixed g k _
  have hm' : ∑ i : Fin b, ∑ j : Fin b, mixed g k j i ≤ ∑ i : Fin b, moment g k i := by
    rw [sum_comm]
    exact hmix
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith only [he,hmix,hm']

lemma moment_total (g : ℝ) {k : ℕ} (hk : k < 200) :
    (b:ℝ)^k * ∑ i : Fin b, moment g (k+1) i ≤ (10^20:ℝ)^k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    unfold moment
    rw [← integral_finsetSum _ (fun i _ => heightPow_int g 1 i)]
    have h := integral_mono (integrable_finsetSum _ (fun i _ => heightPow_int g 1 (i : Fin b)))
      (integrable_const (1:ℝ)) (fun x => by simp only [pow_one]; exact sum_height g x)
    simpa only [integral_const, probReal_univ,one_smul] using h
  | succ k ih =>
    have h := moment_step (b:=b) g (show 1 ≤ k+1 by omega) hk
    rw [pow_succ, pow_succ (10^20:ℝ),mul_assoc]
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b:ℝ)^k)).trans
    rw [mul_left_comm, mul_comm _ (10^20:ℝ)]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)

/-! Markov's inequality for the 200th moment of the squared modulus. -/
variable {L : ℕ}

def Large (g : ℝ) (L : ℕ) (x : Space b) := ∃ i, ((L:ℝ)^99)⁻¹ < height g i x
lemma large_numeric (hL : 10^60 ≤ L) (hb : L^100 ≤ b) :
    (10^20:ℝ)^199 ≤ (b:ℝ)^199 * (((L:ℝ)^99)⁻¹)^200 * (1/64) := by
  have hl : (10:ℝ)^60 ≤ L := by exact_mod_cast hL
  have hl' : 0 < (L:ℝ) := by linarith
  have h : (L:ℝ)^100 ≤ b := by exact_mod_cast hb
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 199)
      (by positivity : 0 ≤ (((L:ℝ)^99)⁻¹)^200)) (by norm_num : (0:ℝ) ≤ 1/64))
  have e : ((L:ℝ)^100)^199 * (((L:ℝ)^99)⁻¹)^200 = (L:ℝ)^100 := by
    rw [inv_pow, ← pow_mul, ← pow_mul, show 100*199=100+99*200 by decide, pow_add,
      mul_assoc, mul_inv_cancel₀ (by positivity),mul_one]
  rw [e]
  exact le_trans (by norm_num)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 100)
      (by norm_num : (0:ℝ) ≤ 1/64))

theorem large_bound (g : ℝ) (hL : 10^60 ≤ L) (hb : L^100 ≤ b) :
    (γ b).real {x | Large g L x} ≤ 1/64 := by
  have hbp : 0 < b := lt_of_lt_of_le (pow_pos (show 0 < L by omega) _) hb
  have hl : 0 < L := by omega
  let M (x : Space b) := ∑ i, height g i x ^ 200
  let t := (((L:ℝ)^99)⁻¹)^200
  have ht : 0 < t := by unfold t; positivity
  have sub : {x : Space b | Large g L x} ⊆ {x | t ≤ M x} := by
    rintro x ⟨i,hi⟩
    exact (pow_le_pow_left₀ (by positivity) hi.le 200).trans
      (single_le_sum (f:=fun j => height g j x ^ 200)
        (fun j _ => pow_nonneg (height_nonneg _ _ _) _) (mem_univ i))
  have hM : Integrable M (γ b) := integrable_finsetSum _ fun i _ => heightPow_int g 200 i
  have hn : 0 ≤ᵐ[γ b] M := Filter.Eventually.of_forall fun x =>
    sum_nonneg fun i _ => pow_nonneg (height_nonneg _ _ _) _
  have hm := mul_meas_ge_le_integral_of_nonneg hn hM t
  have he : (∫ x, M x ∂γ b) = ∑ i : Fin b, moment g 200 i :=
    integral_finsetSum _ fun i _ => heightPow_int g 200 i
  rw [he] at hm
  apply (measureReal_mono sub).trans
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ)^199 * t by positivity)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (b:ℝ)^199)).trans
    ((moment_total g (by decide : 199 < 200)).trans (large_numeric hL hb))
end GUEModel
