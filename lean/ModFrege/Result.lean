import Mathlib.MeasureTheory.Integral.Bochner.Set
import ModFrege.Sampling
import SpectrumCheck.Select
import Rademacher.Core
import PhaseCheck.Angle
import Rademacher.Bounds

noncomputable section
/-! Explicit integer powers for the rounding and spectral estimates.
The parameter L satisfies L^100 ≤ b < (L+1)^100. -/
namespace ModFrege.Sampling
open Finset SpectrumCheck PhaseCheck
open scoped Classical
variable {b L : ℕ} {Z I : Type} [Field Z] [Fintype Z] [DecidableEq Z] [Fintype I]

def err (L : ℕ) := ((L:ℝ)^19)⁻¹
def margin (L : ℕ) := ((L:ℝ)^54)⁻¹
theorem parameters (hl : 10^16 ≤ L) (hb : L^100 ≤ b) :
    Tolerances b (err L) (margin L) (1/8) (1/(L:ℝ)^8) (1/(L:ℝ)^6) := by
  have big : 10^16 ≤ (L:ℝ) := by exact_mod_cast hl
  have h : (L:ℝ)^100 ≤ b := by exact_mod_cast hb
  have pos : 0<(L:ℝ) := by linarith
  have pow (k : ℕ) (hk : k ≠ 0) : 10^16 ≤ (L:ℝ)^k := big.trans (le_self_pow₀ (by linarith) hk)
  refine ⟨by positivity,?_,by positivity,?_,by unfold margin; positivity,?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [pow 8 (by decide)]
  · field_simp
    linarith [pow 2 (by decide)]
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg (margin L)))
    have h₁ : err L ≤ ((L:ℝ)^12)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by decide))
    have h₂ : (1 / (L:ℝ)^6)^2 = ((L:ℝ)^12)⁻¹ := by rw [one_div,inv_pow,← pow_mul]
    rw [h₂]
    calc
      _ ≤ 512*((L:ℝ)^12)⁻¹ := by linarith
      _ < margin L ^ 2 * (L:ℝ)^100 := by
        unfold margin
        field_simp
        linarith [pow 4 (by decide)]

omit [DecidableEq Z] [Field Z] in
theorem anchors_of_draw (h : Rademacher.Bounds (Fin b) L (Ports.count b) (q Z)) (hz : q Z ≤ 3) :
    Anchors b L (q Z) (err L) (1/8) (1/(L:ℝ)^8) Rademacher.amp := by
  constructor
  · intro v hv; exact h.small (fun i => phasePower (q Z) (v i)) ((power_mass _ v).trans hv)
  · intro v u he
    let U := fun i => phasePower (q Z) (u i)
    let V := fun i => phasePower (q Z) (v i)
    have bound : mass (U-V) ≤ 49 / (L:ℝ)^19 :=
      (power_close _ hz u v).trans ((mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq
        (by rw [err,div_eq_mul_inv]))
    have few := h.tail _ bound
    simp only [Rademacher.H_sub] at few
    rw [alternatives,Nat.mul_comm (Ports.count b)]
    exact few

def Delocalized (L : ℕ) (v : Column b) := 512*(univ.filter fun i => ‖v i‖ ≤ ((L:ℝ)^52)⁻¹).card ≤ b
def Spectrum (L : ℕ) (A : CArr b) := ∃ v l, Good A v l ((L:ℝ)^78)⁻¹ ((L:ℝ)^99)⁻¹ ∧ Delocalized L v
def Samples (r : Roots Z) (L : ℕ) (samples : I → CArr b) :=
  ∀ x : Bell b → Z, Skew x →
    8*(failures (fun i => Spectrum L (matrix (samples i) r.ζ x))).card ≤ Fintype.card I

lemma spectrum_regular (hl : 10^16 ≤ L) {A : CArr b} (h : Spectrum L A) :
    ∃ v, Regular L (err L) (margin L) A v := by
  obtain ⟨v,l,good,flat⟩ := h
  have bnd : 10^9 * margin L ≤ ((L:ℝ)^52)⁻¹ := by
    have hL : 10^16 ≤ (L:ℝ) := by exact_mod_cast hl
    have pos : 0<(L:ℝ) := by linarith
    unfold margin
    field_simp
    linarith [le_self_pow₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2≠0)]
  refine ⟨v,?_,l,_,_,good,SpectrumCheck.numeric (by omega) le_rfl le_rfl⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) flat
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans bnd⟩

omit [DecidableEq Z] in
theorem Samples.pointwise {r : Roots Z} {A : I → CArr b} (h : Samples r L A)
    (hl : 10^16 ≤ L) : Pointwise r L (err L) (margin L) A := by
  intro x hx
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (h _ hx)
  intro i hi
  simp only [failures,mem_filter,mem_univ,true_and] at hi ⊢
  exact fun g => hi (spectrum_regular hl g)
end ModFrege.Sampling

/-! The angular discretisation and amplitude bounds together turn a
good frequency of ordinary spectral data into a single centre selector. -/
namespace ModFrege.Sampling
open SpectrumCheck PhaseCheck
open scoped Classical
variable {b L p ℓ n : ℕ} {I ι : Type} [Fintype I] [Nonempty I]
  {Z : Type} [Field Z] [Fintype Z] [DecidableEq Z]

def Inputs (b L : ℕ) (r : Roots Z) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (A : I → CArr b), Samples r L A

theorem rounding (hl : 10^16 ≤ L) (hb : L^100 ≤ b) (hz : q Z ≤ 3) {r : Roots Z} (s : Inputs b L r)
    (amp : Rademacher.Bounds (Fin b) L (Ports.count b) (q Z)) :
    Nonempty (Ports.Round b L Z) := by
  obtain ⟨I,_,_,A,h⟩ := s
  have tol := parameters hl hb
  have angles : Angles r angle (margin L) := ⟨angle_unit,r.angle_count hz tol.gap⟩
  have pos : 0 < b := (Nat.pow_pos (by omega : 0<L)).trans_le hb
  exact simultaneous pos (h.pointwise hl) tol (anchors_of_draw amp hz) angles

theorem edge_upper (hu : b < (L+1)^100) : Ports.count b ≤ 2*(L+1)^200 := by
  rw [Ports.count,show (200:ℕ)=100*2 by decide,pow_mul]
  have eq : b.choose 2 ≤ b*b := by rw [← pow_two]; exact Nat.choose_le_pow _ _
  have h := Nat.mul_le_mul_left b (Nat.sub_le b 1)
  have hs := Nat.pow_le_pow_left hu.le 2
  rw [pow_two] at hs
  omega

theorem adequate (hl : 10^16 ≤ L) (hb : L^100 ≤ b) : 2 ≤ b ∧ 8*L ≤ b := by
  have h := (Nat.pow_le_pow_right (by omega : 0<L) (by decide : 2 ≤ 100)).trans hb
  rw [pow_two] at h
  have := (Nat.mul_le_mul_right L (by omega : 8 ≤ L)).trans h
  omega
variable [Fact n.Prime] [Fact p.Prime] [Fintype ι]

theorem at_prime (hl : 10^16 ≤ L) (hb : L^100 ≤ b) (hu : b < (L+1)^100) (hne : p ≠ n) (hq : n≤3)
    (s : Inputs b L (Roots.standard n)) (amp : Rademacher.Bounds (Fin b) L (Ports.count b) n)
    {G : Net p (Ports.Edge b × ZMod n) ι ℓ} (depth : 1 ≤ ℓ)
    (refute : Refutation G (Ports.formula (ZMod n) (adequate hl hb).1))
    {size : ℕ} (hs : Fintype.card ι ≤ size) :
    b < (48*(p-1)*(size.log2+2))^(ℓ*100) := by
  have eq : q (ZMod n) = n := ZMod.card n
  obtain ⟨h⟩ := rounding hl hb (eq.trans_le hq) s (by rwa [eq])
  exact Ports.logarithmic h _ (adequate hl hb).2 hne hq depth hs hu refute
end ModFrege.Sampling

/-! Alternative probability input. Outer probabilities suffice, so
maximizers and their selected eigenvectors need not be measurable. -/
namespace ModFrege.Sampling
open MeasureTheory PhaseCheck SpectrumCheck Finset
open scoped Classical
variable {I Ω : Type} [Fintype Ω] [Nonempty Ω] [MeasurableSpace I]

theorem retain_mass (μ : Measure I) [IsProbabilityMeasure μ] (good : Ω → I → Prop)
    (h : ∀ i, μ.real {x | ¬ good i x} ≤ 1/16) :
    ∃ x, ∃ t : Finset Ω, 7*Fintype.card Ω ≤ 8*t.card ∧ ∀ i ∈ t, good i x := by
  let bad := fun i => toMeasurable μ {x | ¬good i x}
  let f := fun i => (bad i).indicator (fun _ => (1:ℝ))
  have meas (i) : MeasurableSet (bad i) := measurableSet_toMeasurable _ _
  have integ (i : Ω) (_ : i ∈ (univ : Finset Ω)) : Integrable (f i) μ :=
    (integrable_const _).indicator (meas _)
  have hi : (∫ x, ∑ i, f i x ∂μ) ≤ (Fintype.card Ω : ℝ) / 16 := by
    rw [integral_finsetSum univ integ]
    calc
      _ ≤ ∑ _i : Ω, (1:ℝ)/16 := by
        apply sum_le_sum
        intro i _
        rw [show (∫ x, f i x ∂μ) = μ.real (bad i) • (1:ℝ) from
          integral_indicator_const _ (meas i),smul_eq_mul,mul_one]
        unfold bad
        rw [measureReal_def,measure_toMeasurable]
        exact h _
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]; ring
  have some : ∃ x, ∑ i, f i x < (Fintype.card Ω:ℝ) / 8 := by
    by_contra! low
    have aux := integral_mono (integrable_const ((Fintype.card Ω:ℝ) / 8))
      (integrable_finsetSum univ integ) low
    rw [integral_const,probReal_univ,one_smul] at aux
    have pos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    linarith
  obtain ⟨x,hx⟩ := some
  let t := univ.filter fun i => x ∉ bad i
  have count : ∑ i, f i x = ((univ.filter fun i => x ∈ bad i).card : ℝ) := by
    simp only [f,Set.indicator_apply,sum_boole]
  rw [count] at hx
  have small : 8 * (univ.filter fun i => x ∈ bad i).card < Fintype.card Ω := by
    rw [lt_div_iff₀ (by norm_num),mul_comm] at hx
    exact_mod_cast hx
  have total : (univ.filter fun i => x ∈ bad i).card + t.card=Fintype.card Ω :=
    (card_filter_add_card_filter_not (s:=univ) (fun i => x ∈ bad i)).trans card_univ
  refine ⟨x,t,by omega,?_⟩
  intro i hi
  by_contra h'
  exact (mem_filter.mp hi).2 (subset_toMeasurable μ {x | ¬good i x} h')
end ModFrege.Sampling

/-! A rotation-invariant probability law with a one-matrix spectral
estimate gives a finite test family, by taking one entire finite orbit.
No empirical approximation and no simultaneous random-matrix event
over all twists is needed. -/
namespace ModFrege.Sampling
open MeasureTheory PhaseCheck SpectrumCheck Finset
open scoped Classical
variable {b L : ℕ} {Z : Type} [Field Z] [Fintype Z] {r : Roots Z}

def Law (b L : ℕ) (r : Roots Z) :=
  ∃ μ : Measure (CArr b), IsProbabilityMeasure μ ∧
    μ.real {A | ¬Spectrum L A} ≤ 1/16 ∧
    ∀ x : Bell b → Z, Skew x →
      MeasurePreserving (fun A => matrix A r.ζ x) μ μ

/-- Finite skew labellings of the complete graph, including in
characteristic two. -/
abbrev Twists (b : ℕ) (Z : Type) [Field Z] := {x : Bell b → Z // Skew x}

omit [Fintype Z] in
lemma skew_add {x y : Bell b → Z} (h : Skew x) (g : Skew y) : Skew (x+y) := by
  constructor
  · intro i; rw [Pi.add_apply,h.1,g.1,zero_add]
  · intro i j; rw [Pi.add_apply,h.2 i j,g.2 i j,Pi.add_apply,neg_add]

lemma twice (A : CArr b) (r : Roots Z) (x y : Bell b → Z) :
    matrix (matrix A r.ζ x) r.ζ y=matrix A r.ζ (x+y) := by
  funext e
  simp only [matrix,Pi.add_apply,r.add,mul_assoc]

theorem finite_orbit (h : Law b L r) : Inputs b L r := by
  obtain ⟨μ,hp,hbad,inv⟩ := h
  let T := Twists b Z
  have zero : Skew (0 : Bell b → Z) := by constructor <;> simp
  have hT : Nonempty T := ⟨⟨0,zero⟩⟩
  let good := fun x : T => fun A : CArr b => Spectrum L (matrix A r.ζ x.val)
  have hx (x : T) : μ.real {A | ¬good x A} ≤ 1/16 := by
    have bound := (inv _ x.property).measure_preimage_le {A | ¬ Spectrum L A}
    exact (ENNReal.toReal_mono (measure_ne_top μ _) bound).trans hbad
  obtain ⟨A,s,hs,ok⟩ := retain_mass μ good hx
  refine ⟨T,inferInstance,hT,fun x => matrix A r.ζ x.val,?_⟩
  intro y hy
  let permute : T → T := fun x => ⟨x.val+y,skew_add x.property hy⟩
  have hi : Function.Injective permute := by
    intro x z e
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val e))
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn permute
    (t:=univ \ s) ?_ hi.injOn)) ?_
  swap
  · rw [card_sdiff_of_subset (subset_univ s),card_univ]; omega
  · intro x h
    have he := (mem_filter.mp h).2
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro ht
    apply he
    change Spectrum L (matrix (matrix A r.ζ x.val) r.ζ y)
    rw [twice]
    exact ok (permute x) ht
end ModFrege.Sampling

/-! All quantifiers beyond the spectral input. The exponent uses the
integer hundredth root and the binary logarithm. -/
namespace ModFrege
open PhaseCheck Sampling Ports
variable {b p q : ℕ}

def level (b : ℕ) := Nat.findGreatest (fun L => L^100 ≤ b) b
lemma level_low (b : ℕ) : (level b)^100 ≤ b :=
  Nat.findGreatest_spec (P:=fun L => L^100 ≤ b) (Nat.zero_le _) (by simp)

lemma level_high (b : ℕ) : b < (level b+1)^100 := by
  by_contra! h
  have he : level b + 1 ≤ level b := Nat.le_findGreatest
    (P:=fun L => L^100 ≤ b) ((Nat.le_self_pow (by decide : 100≠0) _).trans h) h
  omega

lemma level_large (h : (10^16)^100 ≤ b) : 10^16 ≤ level b :=
  Nat.le_findGreatest (P:=fun L => L^100 ≤ b)
    ((Nat.le_self_pow (by decide : 100≠0) _).trans h) h

structure Bound (p q : ℕ) [Fact q.Prime] {b : ℕ} (hb : 2 ≤ b) : Prop where
  variables_eq : Fintype.card (Edge b × ZMod q)=q*(b*(b-1)+b.choose 2)
  size : b*b ≤ Fintype.card (Edge b × ZMod q) ∧ Fintype.card (Edge b × ZMod q) ≤ 6*(b*b)
  count : (clauses (ZMod q) hb).card ≤ 32*Fintype.card (Edge b × ZMod q)
  width : Width (formula (ZMod q) hb) 3
  impossible : ∀ v : Edge b × ZMod q → Bool,
    ∃ C ∈ formula (ZMod q) hb, ∀ l ∈ C, v l.1 ≠ l.2
  proof : ∀ {ℓ S : ℕ} {ι : Type} [Fintype ι] {G : Net p (Edge b × ZMod q) ι ℓ},
    1 ≤ ℓ → Fintype.card ι ≤ S → Refutation G (formula (ZMod q) hb) →
      b < (48*(p-1)*(S.log2+2))^(ℓ*100)
variable [Fact p.Prime] [Fact q.Prime]

theorem finite_input (different : p ≠ q) (few : q ≤ 3)
    (large : (10^16)^100 ≤ b) (s : Inputs b (level b) (Roots.standard q))
    (hb : 2 ≤ b) : Bound p q hb := by
  have hl := level_large large
  have hu := level_high b
  have amp := Rademacher.bounds (Fin b) hl (edge_upper hu) few
  refine ⟨variable_count b q,order hb few,linear_clauses hb few,
    Ports.width hb (by rw [ZMod.card]; exact few),Ports.unsat hb,?_⟩
  intro ℓ S ι _ G hd hs refute
  exact at_prime hl (level_low b) hu different few s amp hd refute hs

theorem probability_input (different : p ≠ q) (few : q ≤ 3)
    (large : (10^16)^100 ≤ b) (h : Law b (level b) (Roots.standard q))
    (hb : 2 ≤ b) : Bound p q hb :=
  finite_input different few large (finite_orbit h) hb
end ModFrege
