import GUEBarrier.Trace
import GUEWindow.Form

noncomputable section
/-! The barrier and spectral-window estimates use the same orthonormal basis. -/
namespace GUEBarrier
open Matrix GUEModel Finset
variable {b : ℕ} (x : Space b)

abbrev column := GUEWindow.col x
abbrev energy (M : Mat b) := SpectrumCheck.energy (I := Fin b) (fun e => M e.1 e.2)
lemma entry_le (i j : Fin b) : ‖basis x i j‖ ≤ 1 :=
  (PiLp.norm_apply_le (GUEWindow.basis x j) i).trans_eq
    ((GUEWindow.basis x).orthonormal.1 j)

/-! Coordinate growth and a comparison with the maximum of the spectrum.
This gives the needed open domain without differentiating eigenvalues. -/
open Filter Topology
open scoped ComplexConjugate
variable {K η t : ℝ}

theorem A_bound (hb : 0<b) (x : Space b) (i j) : ‖A x i j‖ ≤ ‖x‖ := by
  have hs : 1 ≤ Real.sqrt b := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hb)
  rw [A_apply,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ Real.sqrt b),Complex.norm_ofNat]
  rw [div_le_iff₀ (by linarith)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  calc
    _ ≤ ‖x‖+‖x‖ := add_le_add (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
    _ = ‖x‖*2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

lemma A_move (x u : Space b) (t : ℝ) : A (x+t • u)=A x+t • A u := by
  ext i j
  simp [Complex.real_smul]
  ring

lemma A_sub (x y : Space b) : A (x-y)=A x-A y := by
  ext i j
  simp
  ring

lemma energy_sub (X Y : Mat b) (v : Fin b → ℂ) : energy (X-Y) v=energy X v-energy Y v := by
  simp only [energy,SpectrumCheck.energy,Matrix.sub_apply,mul_sub,sub_mul,Complex.sub_re,sum_sub_distrib]

lemma energy_bound (hb : 0<b) (x : Space b) (v : Fin b → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |energy (A x) v| ≤ (b:ℝ)*((b:ℝ)*‖x‖) := by
  unfold energy SpectrumCheck.energy
  calc
    _ ≤ ∑ _i : Fin b, ∑ _j : Fin b, ‖x‖ := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_conj]
      simpa only [one_mul,mul_one] using mul_le_mul
        (mul_le_mul (hv i) (A_bound hb x i j) (norm_nonneg _) zero_le_one)
        (hv j) (norm_nonneg _) (by positivity)
    _ = _ := by simp [nsmul_eq_mul]

theorem eig_bound (hb : 0<b) (x : Space b) (i) : |eig x i| ≤ (b:ℝ)*(b*‖x‖) := by
  rw [← GUEWindow.energy_top]
  exact energy_bound hb x (column x i) fun j => entry_le x j i

theorem z_linear (hb : 0<b) (hK : 0<K) (x : Space b) :
    |z K x| ≤ (b:ℝ)*(b*‖x‖)+K⁻¹ := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (eig x) univ_nonempty
  obtain ⟨hl,hh⟩ := abs_le.mp (eig_bound hb x i)
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [z_upper hb hK x i,inv_pos.mpr hK]
  · exact (z_bound hb hK x (fun j => hi _ (mem_univ j))).2.trans (add_le_add_left hh _)

theorem z_growth (hb : 0<b) (hK : 0<K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space b, |z K x| ≤ C*(1+‖x‖) := by
  refine ⟨(b:ℝ)*b+K⁻¹,by positivity,fun x => (z_linear hb hK x).trans ?_⟩
  nlinarith [mul_nonneg (inv_pos.mpr hK).le (norm_nonneg x),sq_nonneg (b:ℝ)]

lemma eig_compare (hb : 0<b) (x y : Space b) {i} (hi : ∀ j, eig x j ≤ eig x i) (j : Fin b) :
    eig y j ≤ (b:ℝ)*(b*‖y-x‖)+eig x i := by
  have h₁ := (abs_le.mp (energy_bound hb (y-x) (column y j) fun k => entry_le y k j)).2
  rw [A_sub,energy_sub] at h₁
  change SpectrumCheck.energy (GUEModel.arr y) (column y j) -
    SpectrumCheck.energy (GUEModel.arr x) (column y j) ≤ _ at h₁
  have h₂ := GUEWindow.energy_le x (GUEWindow.col y j) _ hi
  rw [GUEWindow.unit_col, mul_one] at h₂
  rw [column, GUEWindow.energy_top] at h₁
  exact (sub_le_iff_le_add.mp h₁).trans (add_le_add le_rfl h₂)

lemma upper_near (hb : 0<b) {x : Space b} (h : upper x t) : ∀ᶠ y in 𝓝 x, upper y t := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (eig x) univ_nonempty
  have hc : Continuous (fun y => (b:ℝ)*(b*‖y-x‖)+eig x i) := by fun_prop
  have close := hc.continuousAt.eventually_lt (x₀:=x) (continuousAt_const (y:=t))
    (by simpa using h i)
  exact close.mono fun y hy j =>
    (eig_compare hb x y (fun k => hi _ (mem_univ k)) j).trans_lt hy

/-! Continuity at a moving barrier from strict monotonicity, local
invertibility and two-sided brackets inside the spectral domain. -/
lemma res_cont {X : Type} [TopologicalSpace X] {f : X → Space b} {z : X → ℝ} {a : X}
    (hf : ContinuousAt f a) (hz : ContinuousAt z a) (hu : upper (f a) (z a)) :
    ContinuousAt (fun x => res (f x) (z x)) a := by
  have hP : ContinuousAt (fun x => P (f x) (z x)) a :=
    (hz.smul continuousAt_const).sub (continuous_A.continuousAt.comp hf)
  have h : ContinuousAt Ring.inverse (P (f a) (z a)).det := by
    simp only [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext x; exact Ring.inverse_eq_inv x]
    exact continuousAt_inv₀ (det_nonzero hu)
  exact (continuousAt_matrix_inv _ h).comp (f:=fun x => P (f x) (z x)) hP

lemma cont_sumInv (hb : 0<b) {x : Space b} (h : upper x t) :
    ContinuousAt (fun y => sumInv y t) x := by
  have cr : ContinuousAt (fun y : Space b => res y t) x :=
    res_cont continuousAt_id continuousAt_const h
  have ct : Continuous (fun m : Mat b => (trace m).re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  refine (ct.continuousAt.comp cr).congr_of_eventuallyEq ?_
  filter_upwards [upper_near hb h] with y hy
  change sumInv y t=(trace (res y t)).re
  rw [res_trace hy,Complex.ofReal_re]

lemma z_above (hb : 0<b) (hK : 0<K) {x : Space b} {l : ℝ}
    (hl : l < z K x) : ∀ᶠ y in 𝓝 x, l < z K y := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (eig x) univ_nonempty
  obtain ⟨c,h₁,h₂⟩ := exists_between (max_lt hl (z_upper hb hK x i))
  have hu : upper x c := fun j =>
    (hi j (mem_univ _)).trans_lt ((le_max_right _ _).trans_lt h₁)
  have hv : (b:ℝ)*K < sumInv x c := (z_spec hb hK x).2.symm.trans_lt (anti hb x hu h₂)
  filter_upwards [continuousAt_const.eventually_lt (cont_sumInv hb hu) hv] with y hy
  by_contra! hn
  have hcy : z K y < c := hn.trans_lt ((le_max_left _ _).trans_lt h₁)
  have le := anti hb y (z_spec hb hK y).1 hcy
  rw [(z_spec hb hK y).2] at le
  exact lt_asymm hy le

lemma z_below (hb : 0<b) (hK : 0<K) {x : Space b} {u : ℝ}
    (hu : z K x < u) : ∀ᶠ y in 𝓝 x, z K y < u := by
  have top : upper x u := fun i => (z_upper hb hK x i).trans hu
  have hv : sumInv x u < (b:ℝ)*K := (anti hb x (z_spec hb hK x).1 hu).trans_eq (z_spec hb hK x).2
  filter_upwards [upper_near hb top,(cont_sumInv hb top).eventually_lt continuousAt_const hv]
    with y hy hle
  change sumInv y u < (b:ℝ)*K at hle
  rw [← (z_spec hb hK y).2] at hle
  rcases lt_trichotomy u (z K y) with h|h|h
  · exact (lt_asymm hle (anti hb y hy h)).elim
  · exact (hle.ne (congrArg (sumInv y) h)).elim
  · exact h

theorem continuous_z (hb : 0<b) (hK : 0<K) : Continuous (z (b:=b) K) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_order.mpr
    ⟨fun _ => z_above hb hK,fun _ => z_below hb hK⟩

theorem continuous_R (hb : 0<b) (hK : 0<K) (hη : 0≤η) : Continuous (R (b:=b) K η) :=
  continuous_iff_continuousAt.mpr fun x =>
    res_cont continuousAt_id ((continuous_z hb hK).continuousAt.add continuousAt_const)
      (upper_shift hb hK hη x)

lemma continuous_reTrace {X : Type} [TopologicalSpace X] {f : X → Mat b} (h : Continuous f) :
    Continuous (fun x => (trace (f x)).re) :=
  Complex.continuous_re.comp h.matrix_trace

theorem continuous_slope (hb : 0<b) (hK : 0<K) (dir : Space b) :
    Continuous (fun x => slope K x dir) := by
  have h := (continuous_R hb hK (le_refl 0)).pow 2
  refine (continuous_reTrace (h.mul continuous_const)).div (continuous_reTrace h) ?_
  intro x
  rw [trace_real hb hK le_rfl]
  exact (s_pos hb hK le_rfl _ x).ne'

theorem continuous_dR (hb : 0<b) (hK : 0<K) (hη : 0≤η) (dir : Space b) :
    Continuous (fun x => dR K η x dir) := by
  have h := continuous_R hb hK hη
  exact ((h.mul continuous_const).mul h).sub ((continuous_slope hb hK dir).smul (h.pow 2))

theorem continuous_dZR (hb : 0<b) (hK : 0<K) (hη : 0≤η) (dir : Space b) :
    Continuous (fun x => dZR K η x dir) :=
  ((continuous_slope hb hK dir).smul (continuous_R hb hK hη)).add
    ((continuous_z hb hK).smul (continuous_dR hb hK hη dir))
end GUEBarrier
