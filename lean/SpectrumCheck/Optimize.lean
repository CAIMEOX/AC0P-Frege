import Mathlib.Analysis.Normed.Module.FiniteDimension
import SpectrumCheck.Core

noncomputable section
/-! Coordinates in a deleted set are zeroed, without renormalizing the
test vector. Only the initial competitor v outside the exceptional rows
is normalized. -/
namespace SpectrumCheck
open Finset Classical
variable {I Z : Type}

def trim (S : Finset I) (x : Vec I) : Vec I :=
  fun i => if i ∈ S then 0 else x i

lemma trim_scale (S : Finset I) (c : ℂ) (x : Vec I) : trim S (scale c x)=scale c (trim S x) := by
  funext i
  by_cases h : i ∈ S <;> simp [trim,scale,h]

lemma trim_union (S J : Finset I) (x : Vec I) : trim J (trim S x)=trim (S∪J) x := by
  funext i
  by_cases h : i ∈ S <;> by_cases g : i ∈ J <;> simp [trim,h,g]
variable [Fintype I]

lemma mass_trim (S : Finset I) (x : Vec I) : mass (trim S x)+mass (x-trim S x)=mass x := by
  simp only [mass,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [trim,h]

lemma trim_le (S : Finset I) (x : Vec I) : mass (trim S x) ≤ mass x := by
  have hn := mass_nonneg (x-trim S x)
  linarith [mass_trim S x]

lemma mass_lost (S : Finset I) {x : Vec I} {m : ℝ} (hx : ∀ i, ‖x i‖^2 ≤ m) :
    mass (x-trim S x) ≤ (S.card:ℝ)*m := by
  have eq : mass (x-trim S x)=∑ i ∈ S, ‖x i‖^2 := by
    calc
      _ = ∑ i : I, if i ∈ S then ‖x i‖^2 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : i ∈ S <;> simp [trim,h]
      _ = _ := by simp
  rw [eq]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S (fun i => ‖x i‖^2) m
    (fun i _ => hx i)

lemma energy_same {A A' : Arr I ℂ} {S : Finset I} (he : ∀ i ∉ S, ∀ j ∉ S, A (i,j)=A' (i,j))
    (J : Finset I) (hs : S ⊆ J) (x : Vec I) :
    energy A' (trim J x)=energy A (trim J x) := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ J
  · simp [trim,hi]
  by_cases hj : j ∈ J
  · simp [trim,hj]
  rw [he _ (mt (@hs i) hi) _ (mt (@hs j) hj)]

def normalize (x : Vec I) := scale (((√(mass x))⁻¹ : ℝ) : ℂ) x
lemma norm_scales {x : Vec I} (hx : 0 < mass x) : ‖(((√(mass x))⁻¹ : ℝ) : ℂ)‖^2=(mass x)⁻¹ := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hx.le]

lemma norm_unit {x : Vec I} (hx : 0 < mass x) : mass (normalize x)=1 := by
  rw [normalize,scale_mass,norm_scales hx,inv_mul_cancel₀ hx.ne']

lemma norm_trim {x : Vec I} (hx : 0 < mass x) (hu : mass x ≤ 1)
    (A : Arr I ℂ) (J : Finset I) (h : 0 ≤ energy A (trim J x)) :
    energy A (trim J x) ≤ energy A (trim J (normalize x)) := by
  rw [normalize,trim_scale,scale_energy,norm_scales hx]
  exact le_mul_of_one_le_left h (one_le_inv₀ hx |>.mpr hu)
namespace Good
variable {A A' : Arr I ℂ} {v : Vec I} {l g m : ℝ} {L : ℕ} (h : Good A v l g m)
include h

lemma kept (S : Finset I) : l-12*((S.card:ℝ)*m) ≤ energy A (trim S v) := by
  have he := h.deletion (v-trim S v) (by rw [sub_sub_cancel,mass_trim,h.unit])
  rw [sub_sub_cancel] at he
  linarith [mass_lost S h.flat]

lemma competitor {S : Finset I} (hs : S.card ≤ L) (he : ∀ i ∉ S, ∀ j ∉ S, A (i,j)=A' (i,j))
    (small : 24*(L:ℝ)*m < 1) :
    ∃ x : Vec I, mass x=1 ∧
      ∀ J : Finset I, J.card ≤ L → l-24*(L:ℝ)*m ≤ energy A' (trim J x) := by
  have lost : mass (v-trim S v) ≤ (L:ℝ)*m :=
    (mass_lost S h.flat).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) h.bound)
  have hx : 0 < mass (trim S v) := by linarith [mass_trim S v,h.unit]
  refine ⟨normalize (trim S v),norm_unit hx,?_⟩
  intro J hj
  have hc : ((S ∪ J).card : ℝ) ≤ 2*(L:ℝ) := by
    exact_mod_cast (card_union_le S J).trans (by omega : S.card+J.card ≤ 2*L)
  have hb : l-24*(L:ℝ)*m ≤ energy A' (trim J (trim S v)) := by
    rw [trim_union,energy_same he _ (subset_union_left)]
    linarith [h.kept (S∪J),mul_le_mul_of_nonneg_right hc h.bound]
  exact hb.trans (norm_trim hx ((trim_le _ _).trans h.unit.le) _ _ (by linarith [h.lo]))
end Good

/-! Optimize a finite minimum on the compact unit sphere, allowing
the optimizing line to be nonunique. -/
open scoped ComplexConjugate

structure Best (A : Arr I ℂ) (L : ℕ) (w : Vec I) : Prop where
  unit : mass w=1
  best : ∀ x : Vec I, mass x=1 → ∀ r : ℝ,
    (∀ J : Finset I, J.card ≤ L → r ≤ energy A (trim J x)) →
    ∀ S : Finset I, S.card ≤ L → r ≤ energy A (trim S w)

lemma mass_continuous : Continuous (mass (I:=I)) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).norm.pow 2)

omit [Fintype I] in
lemma trim_continuous (S : Finset I) : Continuous (trim S) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S <;> simp [trim, hi, continuous_apply, continuous_const]

lemma energy_continuous (A : Arr I ℂ) : Continuous (energy A) := by
  unfold energy
  fun_prop

lemma compact_sphere : IsCompact {x : Vec I | mass x=1} := by
  refine (isCompact_closedBall (0 : Vec I) 1).of_isClosed_subset
    (isClosed_eq mass_continuous continuous_const) ?_
  intro x hx
  change mass x=1 at hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : ‖x i‖^2 ≤ mass x := single_le_sum (f:=fun j => ‖x j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

theorem best_exists (o : I) (A : Arr I ℂ) (L : ℕ) : ∃ w, Best A L w := by
  let s := (univ : Finset (Finset I)).filter fun J => J.card ≤ L
  have ne : s.Nonempty := ⟨∅,by simp [s]⟩
  let obj := fun x : Vec I => s.inf' ne (fun J => energy A (trim J x))
  have hc : Continuous obj :=
    Continuous.finset_inf'_apply (f:=fun J x => energy A (trim J x)) ne
      (fun J _ => (energy_continuous A).comp (trim_continuous J))
  have hs : {x : Vec I | mass x=1}.Nonempty := by
    refine ⟨fun i => if i=o then 1 else 0,?_⟩
    simp [mass,apply_ite norm,ite_pow]
  obtain ⟨w,hw,hm⟩ := compact_sphere.exists_isMaxOn hs hc.continuousOn
  refine ⟨w,hw,?_⟩
  intro x hx r hr S hS
  have hx' : r ≤ obj x := (le_inf'_iff _ _).mpr fun J hj => hr J (mem_filter.mp hj).2
  have hw' : obj w ≤ energy A (trim S w) := inf'_le _
    (show S ∈ s from mem_filter.mpr ⟨mem_univ _,hS⟩)
  exact hx'.trans ((hm hx).trans hw')

/-! All maximizers for every perturbed array are close to the original
spectral line. Nothing is required of the perturbed spectrum. -/
variable {A A' : Arr I ℂ} {v w : Vec I} {l g m E R : ℝ} {L : ℕ}

lemma gap_bounds (h : Good A v l g m) {x : Vec I} (hx : mass x ≤ 1) (near : l-E ≤ energy A x) :
    1-mass x ≤ E ∧ 1-‖overlap v x‖^2 ≤ E + E/g := by
  have h₀ := h.maximum x
  have h₁ : 1-mass x ≤ E := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h.lo) (sub_nonneg.mpr hx)]
  have h₂ : mass x - ‖overlap v x‖^2 ≤ E/g := by
    rw [le_div_iff₀ h.gap]
    nlinarith [h.upper x, mul_le_mul_of_nonneg_left hx (zero_le_one.trans h.lo)]
  exact ⟨h₁,by linarith⟩

lemma close_of_trim (h : Good A v l g m) (hw : mass w=1)
    (S : Finset I) (he : l-E ≤ energy A (trim S w)) (hr : (6+4/g)*E ≤ R) : close v w R := by
  have ht := (trim_le S w).trans hw.le
  obtain ⟨hs,hx⟩ := gap_bounds h ht he
  obtain ⟨c,hc,hc'⟩ := distance_of_overlap h.unit ht
  refine ⟨c,hc,?_⟩
  change mass (scale c w-v) ≤ R
  have heq := squared_triangle (scale c w) (scale c (trim S w)) v
  rw [scale_sub,scale_mass,hc,one_pow,one_mul] at heq
  have hr' : 6*E + 4*(E/g) ≤ R := by
    rw [add_mul,div_mul_eq_mul_div,mul_div_assoc] at hr
    exact hr
  linarith [mass_trim S w]

theorem robust (h : Good A v l g m) (hw : Best A' L w) (ha : agrees L A A')
    (small : 24*(L:ℝ)*m < 1) (hr : (6+4/g)*(24*(L:ℝ)*m) ≤ R) :
    close v w R := by
  obtain ⟨S,hs,he⟩ := ha
  obtain ⟨x,hx,hq⟩ := h.competitor hs he small
  have ht := hw.best x hx _ hq S hs
  rw [energy_same he _ (Subset.refl _)] at ht
  exact close_of_trim h hw.unit S ht hr
end SpectrumCheck
