import Mathlib.Analysis.Matrix.Spectrum
import GUEModel.Invariant

noncomputable section
/-! Adaptive barriers. The Hermitian eigenbasis need not be measurable. -/
namespace GUEBarrier
open Matrix GUEModel
variable {b : ℕ}

abbrev Mat (b : ℕ) := Matrix (Fin b) (Fin b) ℂ
def eig (x : Space b) := (A_isHermitian x).eigenvalues
def U (x : Space b) := (A_isHermitian x).eigenvectorUnitary
def upper (x : Space b) (z : ℝ) := ∀ i, eig x i < z
def sumInv (x : Space b) (z : ℝ) := ∑ i, (z-eig x i)⁻¹
def barrier (K : ℝ) (x : Space b) (z : ℝ) := upper x z ∧ sumInv x z=b*K
open Classical in
def z (K : ℝ) (x : Space b) : ℝ :=
  if h : ∃ t, barrier K x t then h.choose else 0

def P (x : Space b) (t : ℝ) : Mat b := t • (1:Mat b) - A x
def res (x : Space b) (t : ℝ) : Mat b := (P x t)⁻¹
def R (K η : ℝ) (x : Space b) : Mat b := res x (z K x+η)
def r (K η : ℝ) (x : Space b) (i : Fin b) := (z K x+η-eig x i)⁻¹
def s (K η : ℝ) (j : ℕ) (x : Space b) := ∑ i, (r K η x i)^j
def joint (K η : ℝ) (j : ℕ) (x : Space b) := ∑ i, (r K 0 x i)^2 * (r K η x i)^j
def slope (K : ℝ) (x dir : Space b) := (trace ((R K 0 x)^2*A dir)).re / (trace ((R K 0 x)^2)).re
def dR (K η : ℝ) (x dir : Space b) := R K η x * A dir * R K η x - slope K x dir • (R K η x)^2
def dZR (K η : ℝ) (x dir : Space b) := slope K x dir • R K η x + z K x • dR K η x dir
def h (K η : ℝ) (x : Space b) :=
  ((z K x+η)*s K η 1 x - b - ((s K η 1 x)^2-joint K η 2 x/s K 0 2 x)/b)/b

def j (K : ℝ) (x : Space b) :=
  (z K x*(z K x*s K 0 1 x-b) -
    (joint K 0 1 x/s K 0 2 x + z K x*((s K 0 1 x)^2-joint K 0 2 x/s K 0 2 x))/b)/b

/-! The trace equation has one and only one solution above the spectrum. -/
open Finset
variable {K η u v : ℝ}

theorem anti (hb : 0<b) (x : Space b) (hu : upper x u) (hlt : u<v) : sumInv x v < sumInv x u := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    inv_strictAnti₀ (sub_pos.mpr (hu i)) (sub_lt_sub_right hlt _)

theorem bracket (hb : 0<b) (hK : 0<K) (x : Space b) {i} (hi : ∀ j, eig x j ≤ eig x i) :
    ∃ t ∈ Set.Icc (eig x i+((b:ℝ)*K)⁻¹) (eig x i+K⁻¹), barrier K x t := by
  let l := eig x i + ((b:ℝ)*K)⁻¹
  let h := eig x i + K⁻¹
  have hl : upper x l := fun j => (hi j).trans_lt (lt_add_of_pos_right _ (by positivity))
  have le : l ≤ h :=
    add_le_add_right (inv_anti₀ hK (le_mul_of_one_le_left hK.le (Nat.one_le_cast.mpr hb))) _
  have cont : ContinuousOn (sumInv x) (Set.Icc l h) := by
    apply continuousOn_finsetSum
    intro j _
    exact (continuousOn_id.sub continuousOn_const).inv₀
      fun t ht => (sub_pos.mpr ((hl j).trans_le ht.1)).ne'
  have atLeft : (b:ℝ)*K ≤ sumInv x l := by
    have eq : (l-eig x i)⁻¹ = (b:ℝ)*K := by unfold l; rw [add_sub_cancel_left,inv_inv]
    exact eq.ge.trans (single_le_sum (f:=fun j => (l-eig x j)⁻¹)
      (fun j _ => (inv_pos.mpr (sub_pos.mpr (hl j))).le) (mem_univ i))
  have atRight : sumInv x h ≤ (b:ℝ)*K := by
    refine (sum_le_card_nsmul univ _ K ?_).trans (by simp [nsmul_eq_mul])
    intro j _
    have h₀ : K⁻¹ ≤ h-eig x j := by unfold h; linarith [hi j]
    exact (inv_anti₀ (by positivity) h₀).trans_eq (inv_inv _)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' le cont (show (b:ℝ)*K ∈ _ from ⟨atRight,atLeft⟩)
  exact ⟨t,ht,fun j => (hl j).trans_le ht.1,eq⟩

theorem z_spec (hb : 0<b) (hK : 0<K) (x : Space b) : barrier K x (z K x) := by
  let _ : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (eig x) univ_nonempty
  obtain ⟨t,_,ht⟩ := bracket hb hK x (i:=i) (fun j => hi _ (mem_univ j))
  unfold z
  split
  · next h => exact h.choose_spec
  · next h => exact (h ⟨t,ht⟩).elim

theorem z_upper (hb : 0<b) (hK : 0<K) (x : Space b) (i) : eig x i < z K x := (z_spec hb hK x).1 i
theorem z_bound (hb : 0<b) (hK : 0<K) (x : Space b) {i} (hi : ∀ j, eig x j ≤ eig x i) :
    eig x i+((b:ℝ)*K)⁻¹ ≤ z K x ∧ z K x ≤ eig x i+K⁻¹ := by
  obtain ⟨t,ht,hu,he⟩ := bracket hb hK x hi
  have hv := z_spec hb hK x
  have eq : z K x=t := by
    rcases lt_trichotomy (z K x) t with h|h|h
    · exact (ne_of_lt (anti hb x hv.1 h) (he.trans hv.2.symm)).elim
    · exact h
    · exact (ne_of_lt (anti hb x hu h) (hv.2.trans he.symm)).elim
  rw [eq]
  exact ht

theorem upper_shift (hb : 0<b) (hK : 0<K) (hη : 0≤η) (x : Space b) : upper x (z K x+η) :=
  fun i => (z_upper hb hK x i).trans_le (le_add_of_nonneg_right hη)

theorem r_pos (hb : 0<b) (hK : 0<K) (hη : 0≤η) (x : Space b) (i) :
    0 < r K η x i := inv_pos.mpr (sub_pos.mpr (upper_shift hb hK hη x i))

theorem s_pos (hb : 0<b) (hK : 0<K) (hη : 0≤η) (j : ℕ) (x : Space b) :
    0 < s K η j x := sum_pos (fun i _ => pow_pos (r_pos hb hK hη x i) _)
      ⟨⟨0,hb⟩,mem_univ _⟩

theorem joint_nonneg (hb : 0<b) (hK : 0<K) (hη : 0≤η) (j : ℕ) (x : Space b) :
    0 ≤ joint K η j x := sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _)
      (pow_nonneg (r_pos hb hK hη x i).le _))

theorem s_one (hb : 0<b) (hK : 0<K) (x : Space b) : s K 0 1 x=b*K := by
  simpa only [s,r,sumInv,pow_one,add_zero] using (show sumInv x (z K x)=b*K from (z_spec hb hK x).2)

theorem r_le (hb : 0<b) (hK : 0<K) (hη : 0≤η) (x : Space b) (i) : r K η x i ≤ b*K := by
  have h : r K η x i ≤ r K 0 x i := by
    refine inv_anti₀ ?_ ?_ <;> have := z_upper hb hK x i <;> linarith
  rw [← s_one hb hK x]
  unfold s
  simp only [pow_one]
  exact h.trans (single_le_sum (fun j _ => (r_pos hb hK le_rfl x j).le) (mem_univ i))
end GUEBarrier
