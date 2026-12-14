import GUEWindow.Form
import GUEBarrier.Definitions

noncomputable section
/-! Scalar consequences of the trace equations. All estimates are pointwise,
with no ordering, simplicity or measurability hypothesis on the eigenvalues. -/
namespace GUEWindow
open GUEModel GUEBarrier Finset
variable {b : ℕ} {K η : ℝ}

def scale (b : ℕ) : ℝ := (b:ℝ)^4
def mean (K η : ℝ) (x : Space b) := s K η 1 x / b
def correction (K η : ℝ) (t : ℕ) (x : Space b) := joint K η t x / s K 0 2 x / (b:ℝ)^2
theorem mean_zero (hb : 0<b) (hK : 0<K) (x : Space b) : mean K 0 x=K := by
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [mean,s_one hb hK]
  field_simp

theorem correction_pos (hb : 0<b) (hK : 0<K) (hη : 0≤η) (t : ℕ) (x : Space b) :
    0 ≤ correction K η t x :=
  div_nonneg (div_nonneg (joint_nonneg hb hK hη _ _) (s_pos hb hK le_rfl _ _).le)
    (sq_nonneg _)

theorem correction_le (hb : 0<b) (hK : 0<K) (t : ℕ) (x : Space b) (M : ℝ)
    (hle : ∀ i, r K η x i ^ t ≤ M) :
    correction K η t x ≤ M / (b:ℝ)^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_iff₀ (s_pos hb hK le_rfl 2 x)]
  rw [s, joint, Finset.mul_sum]
  exact sum_le_sum fun i _ => (mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _))

theorem corr_one (hb : 0<b) (x : Space b) : correction 1 0 1 x ≤ (b:ℝ)⁻¹ := by
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  refine (correction_le hb one_pos 1 x b fun i => ?_).trans_eq ?_
  · simpa using r_le hb one_pos le_rfl x i
  · field_simp

theorem corr_two (hb : 0<b) (x : Space b) : correction 1 0 2 x ≤ 1 := by
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  refine (correction_le hb one_pos 2 x ((b:ℝ)^2) fun i => ?_).trans_eq (div_self (by positivity))
  apply pow_le_pow_left₀ (r_pos hb one_pos le_rfl x i).le
  simpa using r_le hb one_pos le_rfl x i

lemma r_shift_le (hb : 0<b) (hK : 0<K) (hη : 0<η) (x : Space b) (i) : r K η x i ≤ η⁻¹ := by
  unfold r
  exact inv_anti₀ hη (by linarith [z_upper hb hK x i])

theorem corr_shift (hb : 0<b) (hK : 0<K) (hη : 0<η) (x : Space b) (big : 1 ≤ b*η^2) :
    correction K η 2 x ≤ η^2 := by
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  refine (correction_le hb hK 2 x (η⁻¹^2) fun i =>
    pow_le_pow_left₀ (r_pos hb hK hη.le x i).le (r_shift_le hb hK hη x i) 2).trans ?_
  have h2 := pow_le_pow_left₀ zero_le_one big 2
  field_simp
  nlinarith only [h2]

theorem h_eq (hb : 0<b) (K η : ℝ) (x : Space b) :
    h K η x = (z K x+η)*mean K η x-1-(mean K η x)^2+correction K η 2 x := by
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  unfold h mean correction
  field_simp
  ring

theorem h_at (hb : 0<b) (hK : 0<K) (x : Space b) :
    h K 0 x = z K x*K-1-K^2+correction K 0 2 x := by
  rw [h_eq hb,mean_zero hb hK,add_zero]

theorem j_at (hb : 0<b) (x : Space b) :
    j 1 x=z 1 x^2-2*z 1 x+z 1 x*correction 1 0 2 x-correction 1 0 1 x := by
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [GUEBarrier.j,s_one hb one_pos]
  unfold correction
  field_simp
  ring

theorem z_mono (hb : 0<b) (hK : 1 ≤ K) (x : Space b) : z K x ≤ z 1 x := by
  have h₁ := z_spec hb one_pos x
  have h₂ := z_spec hb (zero_lt_one.trans_le hK) x
  by_contra! hh
  have bad := anti hb x h₁.1 hh
  rw [h₂.2,h₁.2] at bad
  exact not_lt.mpr (mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)) bad

theorem scale_ge (hb : 0<b) : 1 ≤ scale b := one_le_pow₀ (Nat.one_le_cast.mpr hb)
theorem scale_pos (hb : 0<b) : 0 < scale b := zero_lt_one.trans_le (scale_ge hb)

/-! A pointwise certificate using four Stein residuals. None of the
eigenvalue functions needs to be integrated in this argument. -/
variable {a : ℝ}

def Loss (k : Fin b) (η : ℝ) (x : Space b) :=
  -h (scale b) η x + j 1 x/2 + |(A x k k).re|/2 + η*h 1 0 x/2 + 3*η

def Risk (k : Fin b) (a : ℝ) (x : Space b) :=
  (h 1 0 x-h (scale b) 0 x/scale b)/2 + a/2 + 3*(a^2) +
  Loss k (a^2) x / a + Loss k (a^2) x + Loss k (a^2) (-x)

def Lit (η : ℝ) (x : Space b) :=
  (mean (scale b) η x-(z 1 x+η)/2)^2+(z 1 x-z (scale b) x)*mean (scale b) η x+
    (z 1 x-2)^2/4

lemma mean_pos (hb : 0<b) (hη : 0≤η) (x : Space b) : 0 < mean (scale b) η x :=
  div_pos (s_pos hb (scale_pos hb) hη 1 x) (Nat.cast_pos.mpr hb)

lemma lit_nonneg (hb : 0<b) (hη : 0≤η) (x : Space b) : 0 ≤ Lit η x := by
  have pos := mul_nonneg (sub_nonneg.mpr (z_mono hb (scale_ge hb) x))
    (mean_pos hb hη x).le
  unfold Lit
  exact add_nonneg (add_nonneg (sq_nonneg _) pos) (by positivity)

lemma diag_loss (hb : 0<b) (k : Fin b) (x : Space b) :
    -(z 1 x*correction 1 0 2 x) ≤ |(A x k k).re| := by
  have c := correction_pos hb one_pos (le_refl 0) 2 x
  rcases le_total 0 (z 1 x) with h|h
  · exact (neg_nonpos.mpr (mul_nonneg h c)).trans (abs_nonneg _)
  · have ha := diag_le x (z 1 x) (fun i => (z_upper hb one_pos x i).le) k
    linarith only [mul_le_mul_of_nonpos_left (corr_two hb x) h,ha,neg_le_abs (A x k k).re]

lemma loss_ge (hb : 0<b) (k : Fin b) (hη : 0<η) (small : η≤1) (big : 1 ≤ b*η^2)
    (x : Space b) : Lit η x ≤ Loss k η x := by
  have inv : (b:ℝ)⁻¹ ≤ η := by
    rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hb),mul_comm η]
    refine big.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg b))
    nlinarith only [hη,small]
  unfold Loss Lit
  rw [h_eq hb, j_at hb, h_at hb one_pos]
  have hc := corr_shift hb (scale_pos hb) hη x big
  have hx := (corr_one hb x).trans inv
  have hz := mul_nonneg hη.le (correction_pos hb one_pos (le_refl 0) 2 x)
  have sy : η^2 ≤ η := by nlinarith only [hη,small]
  linarith only [hc,hx,hz,diag_loss hb k x,sy,hη]

lemma loss_nonneg (hb : 0<b) (k : Fin b) (hη : 0<η) (small : η≤1)
    (big : 1 ≤ b*η^2) (x : Space b) : 0 ≤ Loss k η x :=
  (lit_nonneg hb hη.le x).trans (loss_ge hb k hη small big x)

lemma mean_lower (hb : 0<b) (k : Fin b) (ha : 0<a) (small : a^2≤1)
    (big : 1 ≤ b*(a^2)^2) (x : Space b) :
    1 - a/2 - Loss k (a^2) x/a ≤ mean (scale b) (a^2) x := by
  have e := loss_ge hb k (by positivity : (0:ℝ)<a^2) small big x
  have pos := mul_nonneg (sub_nonneg.mpr (z_mono hb (scale_ge hb) x))
    (mean_pos hb (sq_nonneg a) x).le
  unfold Lit at e
  have h₁ := sq_nonneg (mean (scale b) (a^2) x-(z 1 x+a^2)/2+a/2)
  have h₂ := sq_nonneg ((z 1 x-2)/2+a/2)
  rw [sub_le_comm,le_div_iff₀ ha]
  linarith only [h₁,h₂,e,pos,pow_pos ha 3]

lemma loss_small (hb : 2≤b) (k : Fin b) (hη : 0<η) (small : η≤1)
    (big : 1 ≤ b*η^2) (x : Space b) (good : Loss k η x < 1/1000) :
    (∀ i, eig x i ≤ 4) ∧ (∀ i, (∀ j, eig x j ≤ eig x i) → 1 ≤ eig x i) := by
  have bp : 0<b := by omega
  have e := lt_of_le_of_lt (loss_ge bp k hη small big x) good
  have pos := mul_nonneg (sub_nonneg.mpr (z_mono bp (scale_ge bp) x))
    (mean_pos bp hη.le x).le
  unfold Lit at e
  let m := mean (scale b) η x
  have low : 7/4 ≤ z 1 x ∧ z 1 x ≤ 9/4 := by
    have hz : (z 1 x-2)^2 < 1/16 := by
      linarith only [e,pos,sq_nonneg (mean (scale b) η x-(z 1 x+η)/2)]
    constructor
    · nlinarith only [hz]
    · nlinarith only [hz]
  have hm : 3/4 ≤ m := by
    have he : (m-(z 1 x+η)/2)^2 < 1/64 := by
      dsimp only [m]
      linarith only [e,pos,sq_nonneg (z 1 x-2)]
    nlinarith only [he,low.1,hη]
  constructor
  · intro i; exact (z_upper bp one_pos x i).le.trans (by linarith only [low.2])
  · intro i hi
    have hk : (scale b)⁻¹ ≤ 1/4 := by
      have h₂ : (2:ℝ) ≤ b := by exact_mod_cast hb
      rw [inv_le_iff_one_le_mul₀ (scale_pos bp)]
      unfold scale
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h₂ 4]
    have hz := (z_bound bp (scale_pos bp) x hi).2
    have t := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (z_mono bp (scale_ge bp) x))
    unfold m at t
    linarith only [e, t,hk,hz,low.1,sq_nonneg (z 1 x-2),
      sq_nonneg (mean (scale b) η x-(z 1 x+η)/2)]
end GUEWindow
