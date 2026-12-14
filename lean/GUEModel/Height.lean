import GUEModel.Invariant
import SpectrumCheck.Optimize

noncomputable section
/-! A spectral window determines the squared moduli of the top vector.
Compact projection proves measurability without choosing a measurable phase. -/
namespace GUEModel
open Finset MeasureTheory ProbabilityTheory SpectrumCheck
open scoped Classical ComplexConjugate
variable {b : ℕ} {g l : ℝ}

theorem continuous_arr : Continuous (arr (b := b)) := by
  exact continuous_pi fun i => (continuous_A.matrix_elem i.1 i.2)

def Eligible (g : ℝ) (x : Space b) := ∃ v l, Good (arr x) v l g 1
def topVec (g : ℝ) (x : Space b) : V b :=
  if h : Eligible g x then Classical.choose h else 0

def height (g : ℝ) (i : Fin b) (x : Space b) := ‖topVec g x i‖^2
variable {x : Space b} {v : V b}

lemma topVec_good (h : Eligible g x) : ∃ l, Good (arr x) (topVec g x) l g 1 := by
  rw [topVec, dite_eq_left h]
  exact Classical.choose_spec h

lemma height_of_not (h : ¬ Eligible g x) (i : Fin b) : height g i x = 0 := by
  simp [height, topVec, h]

lemma height_nonneg (g : ℝ) (i : Fin b) (x : Space b) : 0 ≤ height g i x := sq_nonneg _
lemma sum_height (g : ℝ) (x : Space b) : ∑ i, height g i x ≤ 1 := by
  by_cases h : Eligible g x
  · obtain ⟨_, hv⟩ := topVec_good h
    exact hv.unit.le
  · simp [height_of_not h]

lemma height_le (g : ℝ) (i : Fin b) (x : Space b) : height g i x ≤ 1 :=
  (single_le_sum (f := fun j => height g j x) (fun _ _ => height_nonneg _ _ _)
    (mem_univ i)).trans (sum_height g x)

lemma height_good (h : Good (arr x) v l g 1) (i : Fin b) : height g i x = ‖v i‖^2 := by
  obtain ⟨k, hk⟩ := topVec_good (show Eligible g x from ⟨v,l,h⟩)
  let u := topVec g x
  have hu : mass u = 1 := hk.unit
  have e := h.upper u
  have f := hk.upper v
  rw [hk.top, hk.unit, mul_one] at e
  rw [h.top, h.unit, mul_one] at f
  have f' : l ≤ k := f.trans (sub_le_self _ (mul_nonneg hk.gap.le
    (sub_nonneg.mpr ((cauchy hu v).trans h.unit.le))))
  obtain ⟨c,hc,hd⟩ := distance_of_overlap h.unit hu.le
  have ha : 1 - ‖overlap v u‖^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ h.gap
    change k ≤ l - g * (1 - ‖overlap v u‖ ^ 2) at e
    linarith
  have hi : ‖(scale c u-v) i‖^2 ≤ mass (scale c u-v) :=
    single_le_sum (f:=fun j => ‖(scale c u-v) j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have eq : c * u i - v i = 0 := norm_eq_zero.mp (by
    change ‖(scale c u-v) i‖=0
    nlinarith)
  rw [← sub_eq_zero.mp eq, norm_mul, hc, one_mul]
  rfl

lemma window_closed (g m : ℝ) (S : Set (V b)) (hS : IsClosed S) :
    IsClosed {x : Arr (Fin b) ℂ | ∃ v l, Good x v l g m ∧ v ∈ S} := by
  let T := {v : V b | mass v=1}
  have : CompactSpace T := isCompact_iff_compactSpace.mp compact_sphere
  let Y := T × Set.Icc (1:ℝ) 4
  let w := fun t : Arr (Fin b) ℂ × Y => t.2.1.val
  let a := fun t : Arr (Fin b) ℂ × Y => t.2.2.val
  let B := fun t : Arr (Fin b) ℂ × Y => t.1
  have cw : Continuous w := continuous_subtype_val.comp continuous_snd.fst
  have ca : Continuous a := continuous_subtype_val.comp continuous_snd.snd
  have cB : Continuous B := continuous_fst
  have cE (z : Arr (Fin b) ℂ × Y → V b) (cz : Continuous z) :
      Continuous (fun t => energy (B t) (z t)) := by
    unfold energy
    fun_prop
  have cO (u : V b) : Continuous (fun t => overlap (w t) u) := by
    unfold overlap
    fun_prop
  let R := {t : Arr (Fin b) ℂ × Y | 0 < g ∧ 0 ≤ m ∧ (∀ i, ‖w t i‖^2 ≤ m) ∧
    energy (B t) (w t) = a t ∧ (∀ u, -4*mass u ≤ energy (B t) u) ∧
    (∀ u, energy (B t) u ≤ a t * mass u - g*(mass u-‖overlap (w t) u‖^2)) ∧ w t ∈ S}
  have hR : IsClosed R := by
    simp only [R, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter isClosed_const (IsClosed.inter isClosed_const (IsClosed.inter ?_ (IsClosed.inter
      (isClosed_eq (cE _ cw) ca) (IsClosed.inter ?_ (IsClosed.inter ?_ (hS.preimage cw))))))
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun u => isClosed_le continuous_const (cE _ continuous_const)
    · exact isClosed_iInter fun u => isClosed_le (cE _ continuous_const)
        ((ca.mul continuous_const).sub (continuous_const.mul
          (continuous_const.sub ((cO u).norm.pow 2))))
  have he : {x : Arr (Fin b) ℂ | ∃ v l, Good x v l g m ∧ v ∈ S} = Prod.fst '' R := by
    ext y
    constructor
    · rintro ⟨v,l,h,hv⟩
      exact ⟨(y, ⟨v,h.unit⟩, ⟨l,h.lo,h.hi⟩), ⟨h.gap,h.bound,h.flat,h.top,h.lower,h.upper,hv⟩,rfl⟩
    · rintro ⟨⟨x,v,l⟩, ⟨hg,hm,hf,ht,hd,hu,hv⟩,rfl⟩
      exact ⟨v.val,l.val,⟨v.property,l.property.1,l.property.2,hg,hm,hf,ht,hd,hu⟩,hv⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hR

lemma eligible_closed_aux (g : ℝ) (S : Set (V b)) (hS : IsClosed S) :
    IsClosed {x : Space b | ∃ v l, Good (arr x) v l g 1 ∧ v ∈ S} :=
  (window_closed g 1 S hS).preimage continuous_arr

theorem measurable_height (g : ℝ) (i : Fin b) : Measurable (height g i) := by
  apply measurable_of_Ici
  intro t
  by_cases ht : t ≤ 0
  · have e : height g i ⁻¹' Set.Ici t = Set.univ := Set.eq_univ_of_forall
      fun x => ht.trans (height_nonneg _ _ _)
    rw [e]
    exact MeasurableSet.univ
  let S : Set (V b) := {v | t ≤ ‖v i‖^2}
  have hs : IsClosed S := isClosed_le continuous_const ((continuous_apply i).norm.pow 2)
  have e : height g i ⁻¹' Set.Ici t = {x | ∃ v l, Good (arr x) v l g 1 ∧ v ∈ S} := by
    ext y
    constructor
    · intro h
      change t ≤ height g i y at h
      by_cases hy : Eligible g y
      · obtain ⟨k,hk⟩ := topVec_good hy
        exact ⟨_,_,hk,h⟩
      · exact (ht (h.trans_eq (height_of_not hy i))).elim
    · rintro ⟨v,l,h,hv⟩
      exact (show t ≤ ‖v i‖^2 from hv).trans_eq (height_good h i).symm
  rw [e]
  exact (eligible_closed_aux g S hs).measurableSet
end GUEModel

/-! Transport of the whole spectral window by unitary conjugation. -/
namespace GUEModel
open Matrix SpectrumCheck MeasureTheory ProbabilityTheory Finset
open scoped ComplexConjugate Classical
variable {b : ℕ} {g l : ℝ} {x : Space b} {v : V b} {U : Mat b}

lemma overlap_rotate (U : Mat b) (w u : V b) : overlap (U *ᵥ w) u = overlap w (Uᴴ *ᵥ u) := by
  rw [overlap_mat, overlap_mat, star_mulVec, dotProduct_mulVec]

lemma mass_mat (w : V b) : mass w = (overlap w w).re := by
  rw [← norm_sq, ← inner_overlap (WithLp.toLp 2 w), ← RCLike.re_eq_complex_re,
    inner_self_eq_norm_sq]

lemma mass_rotate (hU : Uᴴ * U = 1) (u : V b) : mass (U *ᵥ u) = mass u := by
  rw [mass_mat, overlap_rotate, mulVec_mulVec, hU, Matrix.one_mulVec, ← mass_mat]

lemma energy_rotate (U : Mat b) (x : Space b) (u : V b) :
    energy (arr (rotate U x)) u = energy (arr x) (Uᴴ *ᵥ u) := by
  rw [energy_mat, energy_mat, A_rotate, ← mulVec_mulVec, ← mulVec_mulVec,
    overlap_rotate Uᴴ, conjTranspose_conjTranspose]

lemma good_rotate (hU : Uᴴ * U = 1) (h : Good (arr x) v l g 1) :
    Good (arr (rotate U x)) (U *ᵥ v) l g 1 := by
  have ht : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, mul_eq_one_comm]; exact hU
  have hu : mass (U *ᵥ v) = 1 := (mass_rotate hU v).trans h.unit
  refine ⟨hu,h.lo,h.hi,h.gap,zero_le_one,?_,?_,?_,?_⟩
  · intro i
    exact (single_le_sum (f:=fun j => ‖(U *ᵥ v) j‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans hu.le
  · rw [energy_rotate, mulVec_mulVec, hU, one_mulVec, h.top]
  · intro u
    rw [energy_rotate]
    simpa only [mass_rotate ht] using h.lower (Uᴴ *ᵥ u)
  · intro u
    rw [energy_rotate, overlap_rotate]
    simpa only [mass_rotate ht] using h.upper (Uᴴ *ᵥ u)

lemma eligible_rotate (hU : Uᴴ * U = 1) : Eligible g (rotate U x) ↔ Eligible g x := by
  constructor
  · rintro ⟨u,k,hk⟩
    have ht : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose, mul_eq_one_comm]; exact hU
    have h := good_rotate ht hk
    have he : rotate Uᴴ (rotate U x) = x := by
      unfold rotate
      rw [raw_pack, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
      rfl
    rw [he] at h
    exact ⟨_,_,h⟩
  · rintro ⟨u,k,hk⟩
    exact ⟨_,_,good_rotate hU hk⟩

lemma height_rotate (hU : Uᴴ * U = 1) (g : ℝ) (i : Fin b) (x : Space b) :
    height g i (rotate U x) = ‖(U *ᵥ topVec g x) i‖^2 := by
  by_cases h : Eligible g x
  · obtain ⟨k,hk⟩ := topVec_good h
    exact height_good (good_rotate hU hk) _
  · rw [height_of_not (mt (eligible_rotate hU).mp h)]; simp [topVec,h]

lemma integral_rotate (hU : Uᴴ * U = 1) (f : Space b → ℝ) (hf : Measurable f) :
    (∫ x, f (rotate U x) ∂stdGaussian (Space b)) = ∫ x, f x ∂stdGaussian (Space b) := by
  rw [← integral_map (rotate_preserving _ hU).measurable.aemeasurable hf.aestronglyMeasurable,
    (rotate_preserving _ hU).map_eq]
end GUEModel
