import ModFrege.Ports
import ModFrege.Graph
import PhaseCheck.Rounding
import SpectrumCheck.Select

noncomputable section
/-! Finite averaging. A draw is chosen only after the good event for
every starting point has been specified. -/
namespace ModFrege
open Finset
open scoped Classical
variable {I Ω : Type} [Fintype I] [Nonempty I]

def failures (test : I → Prop) := univ.filter (fun i => ¬ test i)
theorem retain (s : Finset Ω) (good : Ω → I → Prop)
    (h : ∀ x ∈ s, 8*(failures (good x)).card ≤ Fintype.card I) :
    ∃ i, ∃ t ⊆ s, 7*s.card ≤ 8*t.card ∧ ∀ x ∈ t, good x i := by
  let n := fun i => (s.filter fun x => ¬good x i).card
  obtain ⟨i,hi,least⟩ := exists_min_image univ n univ_nonempty
  have bound : 8*n i ≤ s.card := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=I))
    calc
      _ = ∑ _j : I, 8*n i := by simp
      _ ≤ ∑ j : I, 8*n j := sum_le_sum fun _ hj => Nat.mul_le_mul_left _ (least _ hj)
      _ = ∑ x ∈ s, 8*(failures (good x)).card := by
        rw [← mul_sum,← mul_sum]
        congr 1
        simp only [n,failures,Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ s, Fintype.card I := sum_le_sum h
      _ = _ := by simp [mul_comm]
  refine ⟨i,s.filter (fun x => good x i),filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have ht := card_filter_add_card_filter_not (s:=s) (fun x => good x i)
  unfold n at bound
  omega
end ModFrege

/-! Deterministic finite interfaces. The spectral input is pointwise in
the original matrix. The anchor tail bound is pointwise in an aligned
pair of vectors. Neither input needs to supply a simultaneous choice. -/
namespace ModFrege.Sampling
open Finset SpectrumCheck PhaseCheck
open scoped Classical
variable {b D : ℕ} {Z J : Type} [Field Z] [Fintype Z] [DecidableEq Z] {R δ κ ε t : ℝ}

abbrev Base (b : ℕ) (Z : Type) := Ports.Edge b → Z
abbrev CArr (b : ℕ) := Arr (Fin b) ℂ
abbrev Column (b : ℕ) := Vec (Fin b)
def alternatives (b D q : ℕ) := (1+Ports.count b*q)^D
def Flat (δ : ℝ) (v : Column b) := 512*(univ.filter fun i => ‖v i‖ ≤ 10^9*δ).card ≤ b
def Regular (D : ℕ) (R δ : ℝ) (A : CArr b) (v : Column b) :=
  Flat δ v ∧ ∃ l g m, Good A v l g m ∧ 24*(D:ℝ)*m < 1 ∧
    (6+4/g)*(24*(D:ℝ)*m) ≤ R

structure Anchors [Fintype J] (b D q : ℕ) (R t ε : ℝ) (α : J → Column b) : Prop where
  lower : ∀ v : Column b, mass v=1 →
    16 * (univ.filter fun j => ‖anchor q (α j) v‖ < t).card ≤ Fintype.card J
  tail : ∀ v u : Column b, (∑ i, ‖u i-v i‖^2) ≤ R →
    16 * alternatives b D q *
      (univ.filter fun j => ε < ‖anchor q (α j) u - anchor q (α j) v‖).card ≤ Fintype.card J

structure Angles (r : Roots Z) (θ : Fin 2048 → ℂ) (δ : ℝ) : Prop where
  unit : ∀ i, ‖θ i‖=1
  count : ∀ x : ℂ, 10^9*δ < ‖x‖ →
    (univ.filter fun k => ¬r.Separated δ (θ k) x).card ≤ 9
variable {r : Roots Z} {θ : Fin 2048 → ℂ}

omit [DecidableEq Z] in
theorem Angles.loss (h : Angles r θ δ) (v : Column b) (hf : Flat δ v) :
    ∑ k, (r.damaged δ (fun _ => θ k) v).card ≤ 13*b := by
  let bad := fun i => ‖v i‖ ≤ 10^9*δ
  have sum : (∑ i, (if bad i then 2048 else 0 : ℕ)) = 2048*(univ.filter bad).card := by
    rw [← sum_filter]
    simp [mul_comm]
  have eq : ∑ k, (r.damaged δ (fun _ => θ k) v).card =
      ∑ i, (univ.filter fun k => ¬r.Separated δ (θ k) (v i)).card := by
    simp only [Roots.damaged,card_filter]
    rw [sum_comm]
  rw [eq]
  calc
    _ ≤ ∑ i, ((if bad i then 2048 else 0) + 9) := by
      apply sum_le_sum
      intro i _
      split
      · exact (card_le_univ _).trans (by rw [Fintype.card_fin]; decide)
      · next hn => exact h.count _ (lt_of_not_ge hn)
    _ ≤ _ := by
      rw [sum_add_distrib,sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      change 512*(univ.filter bad).card ≤ b at hf
      omega

omit [DecidableEq Z] in
theorem Angles.bad (h : Angles r θ δ) (v : Column b) (hf : Flat δ v) (hb : 0<b) :
    8*(failures (fun k => 16*(r.damaged δ (fun _ => θ k) v).card ≤ b)).card ≤
      Fintype.card (Fin 2048) := by
  let loss := fun k => (r.damaged δ (fun _ => θ k) v).card
  let F := failures (fun k => 16*loss k ≤ b)
  have bd : F.card*b ≤ 16*(13*b) := by
    calc
      _ = ∑ _i ∈ F, b := by simp
      _ ≤ ∑ k ∈ F, 16*loss k := by
        refine sum_le_sum fun k hk => le_of_not_ge ?_
        simpa only [F,failures,mem_filter,mem_univ,true_and] using hk
      _ ≤ 16*(13*b) := by
        rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans (h.loss v hf))
  have lim : F.card ≤ 16*13 := Nat.le_of_mul_le_mul_right (by rwa [mul_assoc]) hb
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul_left 8 lim).trans (by decide)

omit [DecidableEq Z] in
lemma turned {v : Column b} (h : Flat δ v) (Z : Type) [Fintype Z] (α : Column b) :
    Flat δ (Roots.rotated Z α v) := by
  simpa only [Flat,Roots.rotated,norm_mul,turn_unit,one_mul] using h
end ModFrege.Sampling

/-! Bound the anchor error over the actual perturbations. One aligned
representative can be fixed separately for every perturbed matrix; the
sample must work for all of them at once. -/
namespace ModFrege.Sampling
open PhaseCheck SpectrumCheck Finset
open scoped Classical
variable {b D : ℕ} {Z J : Type} [Field Z] [Fintype Z] [DecidableEq Z] [Fintype J]
  {R ε t : ℝ} {α : J → Column b} {w : Roots.Family b Z}

abbrev q (Z : Type) [Fintype Z] := Fintype.card Z
def Accept (t R ε : ℝ) (D : ℕ) (w : Roots.Family b Z) (c : Base b Z) (v a : Column b) :=
  t ≤ ‖anchor (q Z) a v‖ ∧ ∀ y ∈ Ports.nearby D c, Roots.Bound a v w y R ε

omit [Field Z] [DecidableEq Z] in
lemma Anchors.one (h : Anchors b D (q Z) R t ε α)
    {v : Column b} {y : Roots.Table b Z} (he : close v (w y) R) :
    16 * alternatives b D (q Z) *
      (univ.filter (fun j => ¬Roots.Bound (α j) v w y R ε)).card ≤ Fintype.card J := by
  obtain ⟨u,unit,dist⟩ := he
  have lt := h.tail v (fun i => u*w y i) dist
  refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans lt
  intro i hi
  have bad := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun ha => bad ⟨u,unit,dist,ha⟩⟩

lemma Anchors.all (h : Anchors b D (q Z) R t ε α) {v : Column b} (hv : mass v=1) (c : Base b Z)
    (hs : ∀ y ∈ Ports.nearby D c, close v (w y) R) :
    8*(failures (fun j => Accept t R ε D w c v (α j))).card ≤ Fintype.card J := by
  let L := alternatives b D (q Z)
  let near := Ports.nearby D c
  let low := univ.filter (fun j => ‖anchor (q Z) (α j) v‖ < t)
  let bad := fun y => univ.filter (fun j => ¬Roots.Bound (α j) v w y R ε)
  have small : 16*(near.biUnion bad).card ≤ Fintype.card J := by
    have pos : 0 < L := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ L*(16*∑ y ∈ near, (bad y).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)
      _ = ∑ y ∈ near, (16*L)*(bad y).card := by rw [← mul_sum,← mul_assoc,mul_comm L]
      _ ≤ ∑ _y ∈ near, Fintype.card J := sum_le_sum fun y hy => h.one (hs _ hy)
      _ ≤ _ := by
        rw [sum_const_nat (fun _ _ => rfl)]
        exact Nat.mul_le_mul_right _ (Ports.nearby_card D c)
  have hs' : failures (fun j => Accept t R ε D w c v (α j)) ⊆ low ∪ near.biUnion bad := by
    intro i hi
    have he : ¬Accept t R ε D w c v (α i) := (mem_filter.mp hi).2
    by_cases hl : t ≤ ‖anchor (q Z) (α i) v‖
    · have hh : ¬∀ y ∈ near, Roots.Bound (α i) v w y R ε := fun h => he ⟨hl,h⟩
      push Not at hh
      obtain ⟨y,hy,hb⟩ := hh
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hb⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hl⟩)
  have size := (card_le_card hs').trans (card_union_le _ _)
  have few : 16*low.card ≤ Fintype.card J := h.lower v hv
  omega

lemma self_near (D : ℕ) (c : Base b Z) : Ports.centre c ∈ Ports.nearby D c :=
  mem_image.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,by simp⟩,by simp⟩
end ModFrege.Sampling

/-! All simultaneous choices, from fixed-input spectral frequencies
through a single rounding rule. No measurable line selector is needed. -/
namespace ModFrege.Sampling
open PhaseCheck SpectrumCheck Finset
open scoped Classical
variable {b D : ℕ} {Z I J : Type} [Field Z] [Fintype Z] [DecidableEq Z]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {R δ t ε κ : ℝ} {r : Roots Z} {α : J → Column b} {θ : Fin 2048 → ℂ}

structure Tolerances (b : ℕ) (R δ t ε κ : ℝ) : Prop where
  nonneg : 0 ≤ ε
  small : ε < t
  kpos : 0 ≤ κ
  ratio : 2*ε ≤ κ*t
  gap : 0 < δ
  room : 256*(R+κ^2) < δ^2*(b:ℝ)

lemma Tolerances.enough (H : Tolerances b R δ t ε κ) (n : ℕ) (few : 16*n ≤ b) :
    8*(δ^2*(n:ℝ)+8*(2*R+2*κ^2)) < δ^2*(b:ℝ) := by
  have le : 16*(n:ℝ) ≤ b := by exact_mod_cast few
  linarith [H.room,mul_le_mul_of_nonneg_left le (sq_nonneg δ)]

def Pointwise (r : Roots Z) (D : ℕ) (R δ : ℝ) (A : I → CArr b) :=
  ∀ x : Bell b → Z, Skew x →
    8*(failures (fun i => ∃ v, Regular D R δ (matrix (A i) r.ζ x) v)).card ≤ Fintype.card I

theorem from_matrix (A : CArr b) (hb : 0<b) (s : Finset (Base b Z))
    (hs : 7*Fintype.card (Base b Z) ≤ 8*s.card)
    (reg : ∀ c ∈ s, ∃ v, Regular D R δ (matrix A r.ζ (Ports.centre c)) v)
    (limits : Tolerances b R δ t ε κ) (amplitude : Anchors b D (q Z) R t ε α)
    (angles : Angles r θ δ) : Nonempty (Ports.Round b D Z) := by
  let v := fun c => if h : c ∈ s then (reg c h).choose else 0
  have info (c) (hc : c ∈ s) :
      Regular D R δ (matrix A r.ζ (Ports.centre c)) (v c) := by
    simp only [v,dite_eq_left hc]
    exact (reg c hc).choose_spec
  let o : Fin b := ⟨0,hb⟩
  obtain ⟨w,lines,robust⟩ := SpectrumCheck.select o A r.ζ r.add r.unit D
  have unit (c) (hc : c ∈ s) : mass (v c)=1 := by
    obtain ⟨_,_,_,h,_,_⟩ := (info c hc).2
    exact h.unit
  have close (c) (hc : c ∈ s) (y) (hy : y ∈ Ports.nearby D c) :
      SpectrumCheck.close (v c) (w y) R := by
    obtain ⟨l,g,m,h,h₁,h₂⟩ := (info c hc).2
    obtain ⟨T,hT,eq⟩ := Ports.nearby_agrees c hy
    exact robust _ _ _ _ _ _ _ h ⟨T,hT,fun a ha j hj => eq a j ha hj⟩ h₁ h₂
  let anchorGood := fun c j => Accept t R ε D w c (v c) (α j)
  obtain ⟨j,u,us,hu,ok⟩ := retain s anchorGood (fun c hc =>
    amplitude.all (unit c hc) c (close c hc))
  let angleGood := fun c k =>
    16*(r.damaged δ (fun _ => θ k) (Roots.rotated Z (α j) (v c))).card ≤ b
  obtain ⟨k,F,Fu,hF,sep⟩ := retain u angleGood (fun c hc =>
    angles.bad _ (turned (info c (us hc)).1 Z (α j)) hb)
  have many : Fintype.card (Base b Z) ≤ 2*F.card := by
    omega
  apply r.round o (α j) (fun _ => θ k) w lines Ports.centre (Ports.nearby D)
  exact {
    R := R
    κ := κ
    ε := ε
    t := t
    δ := δ
    nonneg := limits.nonneg
    small := limits.small
    kpos := limits.kpos
    ratio := limits.ratio
    gap := limits.gap
    angles := fun _ => angles.unit _
    good := F
    many := many
    reference := v
    unit := fun c hc => unit c (us (Fu hc))
    lower := fun c hc => (ok c (Fu hc)).1
    room := fun c hc => limits.enough _ (sep c hc)
    atBase := fun c hc => (ok c (Fu hc)).2 _ (self_near D c)
    around := fun c hc => (ok c (Fu hc)).2 }

theorem simultaneous {A : I → CArr b} (hb : 0<b) (data : Pointwise r D R δ A)
    (limits : Tolerances b R δ t ε κ) (amplitude : Anchors b D (q Z) R t ε α)
    (angles : Angles r θ δ) : Nonempty (Ports.Round b D Z) := by
  let good := fun (c : Base b Z) i => ∃ v, Regular D R δ (matrix (A i) r.ζ (Ports.centre c)) v
  obtain ⟨i,s,_,hs,reg⟩ := retain univ good (fun c _ => data _ (Ports.skew c))
  rw [card_univ] at hs
  exact from_matrix (A i) hb s hs reg limits amplitude angles
end ModFrege.Sampling
