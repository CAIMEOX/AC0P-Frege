import GUEWindow.Score

noncomputable section
/-! The second trace level detects a small gap with a definite cost.
The regularized sums below are used only pointwise. -/
namespace GUEWindow
open GUEModel GUEBarrier Finset
variable {b : ℕ} {η a : ℝ}

def tail (x : Space b) (i : Fin b) := ∑ j ∈ univ.erase i, r (scale b) (b:ℝ)⁻¹ x j
lemma tail_bounds (hb : 0<b) (x : Space b) (i : Fin b) :
    0 ≤ tail x i ∧ tail x i ≤ (b:ℝ)^2 ∧
        tail x i ≤ (b:ℝ)*scale b - r (scale b) 0 x i := by
  have pb : 0<(b:ℝ) := by exact_mod_cast hb
  have hp := scale_pos hb
  have hδ : 0<(b:ℝ)⁻¹ := by positivity
  refine ⟨sum_nonneg (fun j _ => (r_pos hb hp hδ.le x j).le),?_,?_⟩
  · have he : ∑ j ∈ (univ:Finset (Fin b)).erase i, (b:ℝ) ≤ ∑ _ : Fin b, (b:ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      intro _ _ _
      exact pb.le
    refine (sum_le_sum (fun j _ => (r_shift_le hb hp hδ x j).trans_eq (inv_inv _))).trans
      (he.trans_eq ?_)
    simp [sq]
  · rw [← s_one hb hp x,s]
    simp only [pow_one]
    rw [← sum_erase_eq_sub (mem_univ i)]
    refine sum_le_sum fun j _ => ?_
    unfold r
    refine inv_anti₀ ?_ ?_ <;> linarith [z_upper hb hp x j]

lemma scalar_tail {n u T : ℝ} (hn : 0<n) (hu : 0 ≤ u) (hT : 0≤T)
    (htop : T ≤ n^2) (hlo : T ≤ n*n^4-u) :
    2*(T/n) ≤ n^4 - u^2/n^2/n^4 + (n⁻¹)^2 := by
  have hs := pow_le_pow_left₀ hu (show u ≤ n*n^4-T by linarith only [hlo]) 2
  have ht := pow_le_pow_left₀ hT htop 2
  field_simp
  linarith only [hs,ht]

lemma cap (hb : 0<b) (x : Space b) (i : Fin b) (hi : ∀ j, eig x j ≤ eig x i) :
    2*(tail x i/b) ≤ z 1 x - h (scale b) 0 x/scale b + ((b:ℝ)⁻¹)^2 := by
  have pb : 0<(b:ℝ) := by exact_mod_cast hb
  have hp := scale_pos hb
  have hm (j) : r (scale b) 0 x j ≤ r (scale b) 0 x i := by
    unfold r
    exact inv_anti₀ (by linarith [z_upper hb hp x i]) (by linarith [hi j])
  have hcorr := correction_le (η:=0) hb hp 2 x (r (scale b) 0 x i ^ 2)
    (fun j => pow_le_pow_left₀ (r_pos hb hp le_rfl x j).le (hm j) 2)
  obtain ⟨ht,hq,hu⟩ := tail_bounds hb x i
  have ht' := scalar_tail pb (r_pos hb hp le_rfl x i).le ht hq hu
  change _ ≤ scale b - _ / _ / scale b + _ at ht'
  have he : h (scale b) 0 x / scale b =
      z (scale b) x - 1/scale b - scale b + correction (scale b) 0 2 x / scale b := by
    rw [h_at hb hp]
    field_simp
  rw [he]
  linarith only [ht', div_le_div_of_nonneg_right hcorr hp.le,
    z_mono hb (scale_ge hb) x, one_div_pos.mpr hp]

lemma tail_lower (hb : 0<b) (hη : 0 < η) (small : η≤1) (big : 1≤b*η^2)
    (x : Space b) (i j : Fin b) (hji : j ≠ i) :
    mean (scale b) η x - 2*η + r (scale b) (b:ℝ)⁻¹ x j/b ≤ tail x i/b := by
  have pb : 0<(b:ℝ) := by exact_mod_cast hb
  have hp := scale_pos hb
  have he : η⁻¹ ≤ b * η := by
    rw [inv_le_iff_one_le_mul₀ hη]
    linarith only [big]
  have hl : (b:ℝ)⁻¹ ≤ η := by
    rw [inv_le_iff_one_le_mul₀ pb]
    nlinarith only [big, mul_le_mul_of_nonneg_left
      (show η^2 ≤ η by nlinarith) pb.le]
  let A := univ.erase i
  have h₀ : j ∈ A := mem_erase.mpr ⟨hji,mem_univ _⟩
  have lower : ∑ k ∈ A.erase j, r (scale b) η x k ≤
               ∑ k ∈ A.erase j, r (scale b) (b:ℝ)⁻¹ x k := by
    refine sum_le_sum fun k _ => ?_
    unfold r
    refine inv_anti₀ ?_ ?_
    · linarith [z_upper hb hp x k, inv_pos.mpr pb]
    · linarith only [hl]
  rw [sum_erase_eq_sub h₀,sum_erase_eq_sub h₀] at lower
  have hs : ∑ k ∈ A, r (scale b) η x k =
      s (scale b) η 1 x - r (scale b) η x i := by
    unfold A s
    simp only [pow_one,sum_erase_eq_sub (mem_univ i)]
  rw [hs] at lower
  change _ ≤ tail x i - _ at lower
  unfold mean
  field_simp
  simp only [one_div]
  linarith only [lower,(r_shift_le hb hp hη x i).trans he,(r_shift_le hb hp hη x j).trans he]

/-! The risk controls the two ends of the spectrum and every competitor for the
largest eigenvalue. Its expectation only uses four integration identities. -/
variable {g : ℝ}

theorem risk_large (hb : 0<b) (k : Fin b) (ha : 0<a) (small : a^2≤1)
    (big : 1 ≤ b*(a^2)^2) (x : Space b) (i j : Fin b) (hi : ∀ t, eig x t ≤ eig x i) (hj : j ≠ i) :
    r (scale b) (b:ℝ)⁻¹ x j/b + Loss k (a^2) x + Loss k (a^2) (-x) ≤ Risk k a x := by
  have pb : 0<(b:ℝ) := by exact_mod_cast hb
  have bl : ((b:ℝ)⁻¹)^2 ≤ a^2 := by
    have s : (b:ℝ)⁻¹ ≤ a^2 := by
      rw [inv_le_iff_one_le_mul₀ pb]
      nlinarith only [big,mul_le_mul_of_nonneg_left
        (show (a^2)^2 ≤ a^2 by nlinarith only [sq_nonneg a,small]) pb.le]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr pb.le) s 2).trans
      (by nlinarith only [sq_nonneg a,small])
  have hh : h 1 0 x ≥ z 1 x - 2 := by
    rw [h_at hb one_pos]
    linarith only [correction_pos hb one_pos (le_refl 0) 2 x]
  unfold Risk
  linarith only [bl,hh,sq_nonneg a,mean_lower hb k ha small big x, cap hb x i hi,
    tail_lower hb (by positivity : 0<a^2) small big x i j hj]

lemma max_exists (hb : 0<b) (x : Space b) : ∃ i, ∀ j, eig x j ≤ eig x i := by
  have hne : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (eig x) univ_nonempty
  exact ⟨i, fun j => hi _ (mem_univ _)⟩

lemma both_losses (hb : 2≤b) (k : Fin b) (ha : 0<a) (small : a^2≤1)
    (big : 1 ≤ b*(a^2)^2) (x : Space b) :
    Loss k (a^2) x + Loss k (a^2) (-x) ≤ Risk k a x := by
  have bp : 0<b := by omega
  have hn : Nontrivial (Fin b) := ⟨⟨⟨0,bp⟩,⟨1,hb⟩,fun e => zero_ne_one (congrArg Fin.val e)⟩⟩
  obtain ⟨i,hi⟩ := max_exists bp x
  obtain ⟨j,hj⟩ := exists_ne i
  have p : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have pp := div_pos (r_pos bp (scale_pos bp) (by positivity : 0 ≤ (b:ℝ)⁻¹) x j) p
  linarith only [risk_large bp k ha small big x i j hi hj,pp]

theorem risk_nonneg (hb : 2≤b) (k : Fin b) (ha : 0<a) (small : a^2≤1)
    (big : 1 ≤ b*(a^2)^2) (x : Space b) :
    0 ≤ Risk k a x := by
  have h := loss_nonneg (by omega : 0<b) k (by positivity : (0:ℝ)<a^2) small big
  exact (add_nonneg (h x) (h (-x))).trans (both_losses hb k ha small big x)

theorem detect (hb : 2≤b) (k : Fin b) (ha : 0<a) (small : a^2≤1)
    (big : 1 ≤ b*(a^2)^2) (x : Space b) (hg : 0<g) (gg : 1 ≤ b*g)
    (tiny : Risk k a x < 1/1000) (below : 3*b*g*Risk k a x < 1) :
    Regular x g := by
  have bp : 0<b := by omega
  have pp := scale_pos bp
  have p : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have hn := loss_nonneg bp k (by positivity : (0:ℝ)<a^2) small big
  have sum := both_losses hb k ha small big x
  have pos := loss_small hb k (by positivity : (0:ℝ)<a^2) small big x
    (by linarith only [tiny,sum,hn (-x)])
  have neg := loss_small hb k (by positivity : (0:ℝ)<a^2) small big (-x)
    (by linarith only [tiny,sum,hn x])
  obtain ⟨i,hi⟩ := max_exists bp x
  refine spectral x i g (pos.2 i hi) (pos.1 i) neg.1 hg ?_
  intro j hj
  by_contra! fail
  have h₁ : (b:ℝ)⁻¹ ≤ g := by rw [inv_le_iff_one_le_mul₀ p,mul_comm]; exact gg
  have h₂ : (scale b)⁻¹ ≤ g :=
    (inv_anti₀ p (le_self_pow₀ (Nat.one_le_cast.mpr bp) (by decide : 4≠0))).trans h₁
  have h₃ : z (scale b) x + (b:ℝ)⁻¹-eig x j ≤ 3*g := by
    linarith only [fail,h₁,h₂,(z_bound bp pp x hi).2]
  have p₁ := r_pos bp pp (by positivity : 0≤(b:ℝ)⁻¹) x j
  have h₄ : (3*g)⁻¹ ≤ r (scale b) (b:ℝ)⁻¹ x j := by
    apply inv_anti₀ _ h₃
    rwa [r,inv_pos] at p₁
  have h₅ := risk_large bp k ha small big x i j hi hj
  have h₆ : (3*g)⁻¹ / b ≤ Risk k a x := by
    linarith only [div_le_div_of_nonneg_right h₄ p.le,h₅,hn x,hn (-x)]
  rw [div_le_iff₀ p,inv_le_iff_one_le_mul₀ (by positivity)] at h₆
  linarith only [below,h₆]
end GUEWindow
