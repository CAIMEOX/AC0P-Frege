import GUEModel.Moments
import GUEModel.Small

noncomputable section
/-! The single remaining input is a probability bound for a spectral
window with no coordinate restrictions. -/
namespace GUEModel
open MeasureTheory ProbabilityTheory Finset SpectrumCheck ModFrege ModFrege.Sampling PhaseCheck
open scoped Classical ComplexConjugate
variable {b L : ℕ} {Z : Type} [Field Z] [Fintype Z]

lemma open_delocalized (b L : ℕ) : IsOpen {v : V b | Delocalized L v} := by
  let O (S : Finset (Fin b)) := {v : V b | 512*S.card ≤ b ∧ ∀ i, i ∈ S ∨ ((L:ℝ)^52)⁻¹ < ‖v i‖}
  have he : {v : V b | Delocalized L v} = ⋃ S, O S := by
    ext v
    rw [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨univ.filter fun i => ‖v i‖ ≤ ((L:ℝ)^52)⁻¹,h,fun i => ?_⟩
      exact (le_or_gt ‖v i‖ _).imp_left fun hi => mem_filter.mpr ⟨mem_univ _,hi⟩
    · rintro ⟨S,hc,hs⟩
      apply le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) hc
      intro i hi
      exact (hs i).resolve_right (not_lt.mpr (mem_filter.mp hi).2)
  rw [he]
  apply isOpen_iUnion
  intro S
  simp only [O, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  exact isOpen_const.inter (isOpen_iInter_of_finite fun i =>
    isOpen_const.union (isOpen_lt continuous_const (continuous_apply i).norm))

lemma measurable_spectrum (b L : ℕ) : MeasurableSet {x : CArr b | Spectrum L x} := by
  obtain ⟨f,hf,he⟩ := isGδ_iff_eq_iInter_nat.mp (open_delocalized b L).isClosed_compl.isGδ
  have he' : {v : V b | Delocalized L v} = ⋃ n, (f n)ᶜ := by
    rw [← Set.compl_iInter, ← he, compl_compl]
  have e : {x : CArr b | Spectrum L x} = ⋃ n,
      {x | ∃ v l, Good x v l ((L:ℝ)^78)⁻¹ ((L:ℝ)^99)⁻¹ ∧ v ∈ (f n)ᶜ} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨v,l,h,hv⟩
      have hv' : v ∈ {v : V b | Delocalized L v} := hv
      rw [he',Set.mem_iUnion] at hv'
      obtain ⟨n,hn⟩ := hv'
      exact ⟨n,v,l,h,hn⟩
    · rintro ⟨n,v,l,h,hv⟩
      refine ⟨v,l,h,?_⟩
      change v ∈ {v : V b | Delocalized L v}
      rw [he',Set.mem_iUnion]
      exact ⟨n,hv⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (window_closed _ _ _ (hf n).isClosed_compl).measurableSet

def lawMeasure (b : ℕ) : Measure (CArr b) := (γ b).map arr

instance law_probability (b : ℕ) : IsProbabilityMeasure (lawMeasure b) where
  measure_univ := by rw [lawMeasure,Measure.map_apply continuous_arr.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem twist_preserving (r : Roots Z) (x : Bell b → Z) (hx : Skew x) :
    MeasurePreserving (fun M => matrix M r.ζ x) (lawMeasure b) (lawMeasure b) := by
  let z := fun e => r.ζ (x e)
  have hz : ∀ e, ‖z e‖ = 1 := fun e => r.unit _
  have hs (i j : Fin b) : conj (z (j,i)) = z (i,j) := by
    apply mul_left_cancel₀ (unit_ne (hz (j,i)))
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp only [z, hx.2 i j, r.inv,one_pow,Complex.ofReal_one]
  have he : (fun M => matrix M r.ζ x) ∘ arr = arr ∘ phase z := by
    funext X e
    exact (A_phase _ hs X e.1 e.2).symm
  have hm : Measurable (fun M : CArr b => matrix M r.ζ x) := by
    apply Measurable.of_eval
    intro e
    exact (measurable_pi_apply e).mul measurable_const
  refine ⟨hm,?_⟩
  have hp := phase_preserving z hz
  rw [lawMeasure,Measure.map_map hm continuous_arr.measurable,he,
    ← Measure.map_map continuous_arr.measurable hp.measurable,hp.map_eq]

lemma spectrum_failure (hL : 10^60 ≤ L) (hlo : L^100 ≤ b) (hb : b < (L+1)^100)
    (hw : (γ b).real {x | ¬ Eligible ((L:ℝ)^78)⁻¹ x} ≤ 1/32) :
    (lawMeasure b).real {M | ¬Spectrum L M} ≤ 1/16 := by
  let g := ((L:ℝ)^78)⁻¹
  have hsub : arr ⁻¹' {M : CArr b | ¬Spectrum L M} ⊆
      {x | ¬ Eligible g x} ∪ {x | Large g L x} ∪ {x | Small g L x} := by
    intro x hx
    by_cases he : Eligible g x
    · by_cases hi : Large g L x
      · exact Or.inl (Or.inr hi)
      · refine Or.inr ⟨he,fun hd => ?_⟩
        obtain ⟨l,h⟩ := topVec_good he
        exact hx ⟨topVec g x, l, ⟨h.unit,h.lo,h.hi,h.gap,by positivity,
          fun i => le_of_not_gt fun e => hi ⟨i,e⟩, h.top,h.lower,h.upper⟩,hd⟩
    · exact Or.inl (Or.inl he)
  have hm : MeasurableSet {M : CArr b | ¬Spectrum L M} := (measurable_spectrum b L).compl
  rw [lawMeasure, Measure.real, Measure.map_apply continuous_arr.measurable hm]
  apply (measureReal_mono (μ:=γ b) hsub).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add hw (large_bound g hL hlo))) (small_bound g hL hlo hb)).trans (by norm_num)

theorem law (r : Roots Z) (hL : 10^60 ≤ L) (hlo : L^100 ≤ b) (hb : b < (L+1)^100)
    (hw : (stdGaussian (Space b)).real {x | ¬ ∃ v l,
        Good (fun e => A x e.1 e.2) v l ((L:ℝ)^78)⁻¹ 1} ≤ 1/32) : Law b L r :=
  ⟨lawMeasure b,inferInstance,spectrum_failure hL hlo hb hw,twist_preserving r⟩
end GUEModel
