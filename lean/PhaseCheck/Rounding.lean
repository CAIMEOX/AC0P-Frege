import PhaseCheck.Angle

noncomputable section
/-! A canonical orbit representative eliminates tie-breaking assumptions,
including the case of zero coordinates. -/
namespace PhaseCheck.Roots
open Finset SpectrumCheck ModFrege
open scoped Classical
variable {b : ℕ} {Z : Type} [Field Z] [Fintype Z] [DecidableEq Z]

local notation "q" => Fintype.card Z

abbrev Table (b : ℕ) (Z : Type) := Bell b → Z
abbrev Family (b : ℕ) (Z : Type) := Table b Z → Vec (Fin b)
def offset (o : Fin b) (x : Table b Z) (i : Fin b) := x (o,i)
def canonical (o : Fin b) (x : Table b Z) := adjust x (offset o x)

omit [Fintype Z] [DecidableEq Z] in
lemma canon_adjust (o : Fin b) (x : Table b Z) (g : Fin b → Z) :
    canonical o (adjust x g) = canonical o x := by
  funext i
  simp only [canonical,adjust,offset]
  abel
variable (r : Roots Z) (o : Fin b) (α θ : Vec (Fin b)) (w : Family b Z)

def atRep (o : Fin b) (α : Vec (Fin b)) (w : Family b Z) (x : Table b Z) :=
  rotated Z α (w (canonical o x))

def output (x : Table b Z) (i : Fin b) := r.choose (θ i) (atRep o α w x i) - offset o x i

omit [DecidableEq Z] in
lemma equivariant (x : Table b Z) (g : Fin b → Z) :
    ∃ z, ∀ i, r.output o α θ w (adjust x g) i =
        r.output o α θ w x i + g i + z := by
  refine ⟨-g o,?_⟩
  intro i
  simp only [output,atRep,canon_adjust,offset,adjust]
  abel

structure Bound (α v : Vec (Fin b)) (w : Family b Z) (x : Table b Z) (R ε : ℝ) : Prop where
  align : ∃ c : ℂ, ‖c‖=1 ∧ (∑ i, ‖c*w x i-v i‖^2 ≤ R) ∧
    ‖anchor q α (fun i => c*w x i)-anchor q α v‖ ≤ ε

omit [DecidableEq Z] in
lemma prepared (hw : Lines r.ζ w) {R κ ε t : ℝ} (v : Vec (Fin b)) (hv : mass v = 1)
    (hbase : t ≤ ‖anchor q α v‖) (hpos : 0 ≤ ε) (hsmall : ε < t) (hk : 0 ≤ κ) (hκ : 2*ε ≤ κ*t)
    (x : Table b Z) (hx : Bound α v w x R ε) :
    ∃ j, ∑ i, ‖atRep o α w x i -
      r.ζ (offset o x i+j) * rotated Z α v i‖^2 ≤ 2*R+2*κ^2 := by
  obtain ⟨c,hc,hv₁,hv₂⟩ := hx.align
  let u := fun i => c*w x i
  have h0 : anchor q α v ≠ 0 := norm_pos_iff.mp ((hpos.trans_lt hsmall).trans_le hbase)
  have h1 : anchor q α u ≠ 0 := by
    intro e
    change ‖anchor q α u - anchor q α v‖ ≤ ε at hv₂
    rw [e,zero_sub,norm_neg] at hv₂
    linarith
  have h2 : 2*‖anchor q α u - anchor q α v‖ ≤ κ*‖anchor q α v‖ :=
    (mul_le_mul_of_nonneg_left hv₂ (by norm_num : (0:ℝ) ≤ 2)).trans
      (hκ.trans (mul_le_mul_of_nonneg_left hbase hk))
  obtain ⟨a,ha,hrel⟩ := hw.equiv x (offset o x)
  have h3 : ‖a/c‖=1 := by rw [norm_div,ha,hc,div_one]
  have h4 : ∀ i, w (canonical o x) i=a/c*(r.ζ (offset o x i)*u i) := by
    intro i
    change w (shift x (offset o x)) i = _
    rw [hrel]
    unfold u
    field_simp [unit_ne hc]
  exact r.estimate α u v (w (canonical o x)) (offset o x) h3 h4 hv h0 h1 h2 hv₁

variable {Ω : Type} [Fintype Ω]

lemma two_points (hw : Lines r.ζ w) {R κ ε t δ : ℝ} (v : Vec (Fin b)) (hv : mass v = 1)
    (hbase : t ≤ ‖anchor q α v‖) (hpos : 0 ≤ ε) (hsmall : ε < t) (hk : 0 ≤ κ) (hκ : 2*ε ≤ κ*t)
    (hδ : 0 < δ) (hθ : ∀ i, ‖θ i‖=1)
    (room : 8*(δ^2*((r.damaged δ θ (rotated Z α v)).card:ℝ)+8*(2*R+2*κ^2)) <
      δ^2*(b:ℝ))
    (x y : Table b Z) (hx : Bound α v w x R ε) (hy : Bound α v w y R ε) :
    ∃ z, 8*(univ.filter fun i =>
      r.output o α θ w y i ≠ r.output o α θ w x i + z).card < b := by
  obtain ⟨j,hj⟩ := r.prepared o α w hw v hv hbase hpos hsmall hk hκ x hx
  obtain ⟨k,hk'⟩ := r.prepared o α w hw v hv hbase hpos hsmall hk hκ y hy
  refine ⟨k-j,?_⟩
  let A (i : Fin b) := r.output o α θ w y i ≠ r.output o α θ w x i + (k-j)
  have h := r.compare_counts hδ hθ (rotated Z α v)
    (atRep o α w x) (atRep o α w y) (fun i => offset o x i+j)
    (fun i => offset o y i+k) hj hk' A (by
      intro i hi
      by_contra! h
      apply hi
      unfold output
      rw [h.2.1,h.2.2]
      abel)
  have he : (8:ℝ)*((univ.filter A).card:ℝ) < (b:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg δ)
    linarith
  exact_mod_cast he

/-- Quantitative finite inputs for rounding. The same alpha, theta and
choice of lines apply to every centre array and every perturbation. -/
structure Margins (h : Ω → Table b Z) (near : Ω → Finset (Table b Z)) where
  R : ℝ
  κ : ℝ
  ε : ℝ
  t : ℝ
  δ : ℝ
  nonneg : 0 ≤ ε
  small : ε < t
  kpos : 0 ≤ κ
  ratio : 2*ε ≤ κ*t
  gap : 0 < δ
  angles : ∀ i, ‖θ i‖=1
  good : Finset Ω
  many : Fintype.card Ω ≤ 2*good.card
  reference : Ω → Vec (Fin b)
  unit : ∀ c ∈ good, mass (reference c)=1
  lower : ∀ c ∈ good, t ≤ ‖anchor q α (reference c)‖
  room : ∀ c ∈ good, 8*(δ^2*((r.damaged δ θ (rotated Z α (reference c))).card:ℝ)
    +8*(2*R+2*κ^2)) < δ^2*(b:ℝ)
  atBase : ∀ c ∈ good, Bound α (reference c) w (h c) R ε
  around : ∀ c ∈ good, ∀ y ∈ near c, Bound α (reference c) w y R ε
include o in
theorem round (hw : Lines r.ζ w) (h : Ω → Table b Z)
    (near : Ω → Finset (Table b Z)) (m : r.Margins α θ w h near) :
    Nonempty (ModFrege.Rounding h near) := by
  refine ⟨⟨r.output o α θ w,r.equivariant o α θ w,m.good,m.many,?_⟩⟩
  intro c hc y hy
  exact r.two_points o α θ w hw _ (m.unit c hc) (m.lower c hc) m.nonneg
    m.small m.kpos m.ratio m.gap m.angles (m.room c hc) _ _
    (m.atBase c hc) (m.around c hc y hy)
end PhaseCheck.Roots
