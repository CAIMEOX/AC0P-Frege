import ModFrege.Ports
import ModFrege.Lower
import PhaseCheck.Clauses

noncomputable section
/-! The bad-centre set uses a single endpoint for each changed edge.
The actual perturbations can be counted before their matrix images
are taken. -/
namespace ModFrege.Ports
open PhaseCheck Finset
variable {b D : ℕ} {Z E : Type} [Field Z] [DecidableEq Z] [Fintype E]

def support (c : E → Z) := univ.filter (fun i => c i ≠ 0)
def code (D : ℕ) (c : E → Z) (j : Fin D) : Option (E × Z) :=
  ((support c).toList[j.val]?).map (fun i => (i,c i))

lemma recorded {c d : E → Z} (hc : wt c ≤ D) (eq : code D c=code D d)
    {i : E} (hi : c i ≠ 0) : c i=d i := by
  have hm : i ∈ (support c).toList := mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hi⟩)
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hm
  have hs : j < D := hj.trans_le ((length_toList _).trans_le hc)
  have h : code D d ⟨j,hs⟩=some (i,c i) := by
    rw [← eq]
    simp [code,List.getElem?_eq_getElem hj,ej]
  rw [code,Option.map_eq_some_iff] at h
  obtain ⟨a,_,eq⟩ := h
  obtain ⟨rfl,hv⟩ := Prod.mk.inj eq
  exact hv.symm
variable [Fintype Z]
theorem count_sparse [DecidableEq E] (D : ℕ) : (univ.filter (fun a : E → Z => wt a ≤ D)).card ≤
      (1+Fintype.card E*Fintype.card Z)^D := by
  classical
  have inj : Set.InjOn (code (E:=E) (Z:=Z) D) (↑(univ.filter (fun a : E → Z => wt a ≤ D)) : Set (E → Z)) := by
    intro x hx y hy h
    funext i
    by_cases hx₀ : x i=0
    · by_cases hy₀ : y i=0
      · rw [hx₀,hy₀]
      exact (recorded (mem_filter.mp hy).2 h.symm hy₀).symm
    · exact recorded (mem_filter.mp hx).2 h hx₀
  refine (card_le_card_of_injOn (code D) (t:=univ) (fun _ _ => mem_univ _) inj).trans ?_
  rw [card_univ,Fintype.card_pi_const,Fintype.card_option,Fintype.card_prod,Nat.add_comm]

def damaged (a : Edge b → Z) := (support a).image (fun e => (tail e).1)

omit [Fintype Z] in
lemma damaged_le (a : Edge b → Z) : (damaged a).card ≤ wt a := card_image_le

omit [Fintype Z] in
lemma unchanged {a : Edge b → Z} (e : Edge b) (h : (tail e).1 ∉ damaged a) : a e=0 := by
  by_contra he
  exact h (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,he⟩))

omit [Fintype Z] in
lemma integral_fixed (c a : Edge b → Z) (i j : Fin b) (h : i ∉ damaged a) :
    integral (c+a) (i,j)=integral c (i,j) := by
  have hu (k : Fin (b-1)) : a (.inl (i,k))=0 := unchanged _ h
  simp [integral,hu]

omit [Fintype Z] in
lemma ext_fixed (c a : Edge b → Z) (i j : Fin b) (hi : i ∉ damaged a) (hj : j ∉ damaged a) :
    extLabel (c+a) (i,j)=extLabel c (i,j) := by
  simp only [extLabel]
  split
  · next h => rw [Pi.add_apply,unchanged (.inr (between h)) hi,add_zero]
  · split
    · next h => rw [Pi.add_apply,unchanged (.inr (between h)) hj,add_zero]
    · rfl

def nearby (D : ℕ) (c : Edge b → Z) :=
  (univ.filter (fun a : Edge b → Z => wt a ≤ D)).image (fun a => centre (c+a))

theorem nearby_card (D : ℕ) (c : Edge b → Z) :
    (nearby D c).card ≤ (1+count b*Fintype.card Z)^D := by
  rw [← edges]
  exact card_image_le.trans (count_sparse _)

theorem nearby_agrees (c : Edge b → Z) {y} (hy : y ∈ nearby D c) : AgreeOff D (centre c) y := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  refine ⟨damaged a,(damaged_le a).trans (mem_filter.mp ha).2,?_⟩
  intro i j hi hj
  simp only [centre,Prod.swap_prod_mk,ext_fixed c a i j hi hj,integral_fixed c a i j hi,
    integral_fixed c a j i hj]

/-! Lift one selector, simultaneously for every allowed perturbation. -/
abbrev Round (b D : ℕ) (Z : Type) [Field Z] [DecidableEq Z] [Fintype Z] :=
  Rounding (centre (b:=b) (Z:=Z)) (nearby D)

def potential (R : Round b D Z) (c : Edge b → Z) (v : Vertex b) :=
  integral c v + R.pick (centre c) v.1

theorem equivariant (R : Round b D Z) (c : Edge b → Z) (g : Vertex b → Z) :
    ∃ z, ∀ i, potential R (c+grad g) i=potential R c i + g i + z := by
  obtain ⟨z,hz⟩ := R.cov (centre c) (root g)
  refine ⟨z,?_⟩
  rintro ⟨i,j⟩
  rw [potential,potential,gauge,hz,integrated]
  abel

theorem robust (R : Round b D Z) (small : 8*D ≤ b) (c : Edge b → Z)
    (hc : c ∈ R.good) (a : Edge b → Z) (ha : wt a ≤ D) :
    ∃ u : Vertex b → Z, 4*wt u < Fintype.card (Vertex b) ∧
      ∃ z, ∀ v, potential R (c+a) v=potential R c v+u v+z := by
  have mem : centre (c+a) ∈ nearby D c := mem_image_of_mem
    (fun y => centre (c+y)) (mem_filter.mpr ⟨mem_univ a,ha⟩)
  obtain ⟨z,hz⟩ := R.stable _ hc _ mem
  let bad := univ.filter fun i => R.pick (centre (c+a)) i ≠ R.pick (centre c) i + z
  let u := fun v => potential R (c+a) v - potential R c v - z
  refine ⟨u,?_,z,fun v => by unfold u; abel⟩
  have sub : (support u) ⊆ (damaged a ∪ bad) ×ˢ (univ : Finset (Fin b)) := by
    rintro ⟨i,j⟩ hv
    refine mem_product.mpr ⟨?_,mem_univ _⟩
    by_contra hn
    have hi : i ∉ damaged a := fun h => hn (mem_union_left _ h)
    have hbad : i ∉ bad := fun h => hn (mem_union_right _ h)
    have hfix : R.pick (centre (c+a)) i=R.pick (centre c) i + z :=
      by_contra fun he => hbad (mem_filter.mpr ⟨mem_univ _,he⟩)
    apply (mem_filter.mp hv).2
    simp only [u,potential,integral_fixed c a _ _ hi,hfix]
    abel
  have hd := (damaged_le a).trans ha
  have hl : 8*bad.card < b := hz
  have bound : 4*(damaged a ∪ bad).card < b := by
    have := card_union_le (damaged a) bad
    omega
  have size := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fin] at size
  rw [vertices]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ size)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right bound (by omega))

def instanceOf (R : Round b D Z) (hb : 2 ≤ b) (small : 8*D ≤ b) :
    Stable (Vertex b) (Edge b) Z D where
  grad := grad
  charge := charge hb
  pot := potential R
  cov := equivariant R
  size := by rw [vertices]; exact lt_of_lt_of_le (by decide : 2 < 2*2) (Nat.mul_le_mul hb hb)
  good := R.good
  many := R.many
  near := robust R small
end ModFrege.Ports

/-! Combining the three components. The stability hypothesis and the
bound on the number of incident edges are stated on the source data. -/
namespace ModFrege
open PhaseCheck RankApprox Module
variable {V E Z K ι : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
  [Field Z] [Fintype Z] [DecidableEq Z] [Field K] {p D ℓ r : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K] [FiniteDimensional (ZMod p) K]
  [Fintype ι]

theorem stable (s : Stable V E Z D) (phase : Phase Z K) (narrow : s.Narrow)
    (few : Fintype.card Z ≤ 3) (room : 16*(3*(r+1)*(p-1))^ℓ ≤ D)
    {G : Net p (E × Z) ι ℓ} (refute : Refutation G s.formula) : 2^r < Fintype.card ι := by
  have pos : 1 ≤ (3*(r+1)*(p-1))^ℓ := budget_one (t:=3*(r+1)) (by omega) p ℓ
  have dim := s.dimension p K
  have ne : (s.U K).restrictScalars (ZMod p) ≠ ⊥ := by
    intro h
    have hp : 0 < finrank (ZMod p) (Space E Z K) := finrank_pos
    rw [h,finrank_bot,mul_zero] at dim
    omega
  exact exponential (s.action phase p) ne dim (s.satisfies phase p narrow (by omega))
    (s.width narrow few) room refute
end ModFrege

/-! One explicit CNF for each graph and flow modulus. Its definition,
width, size of the variable set and unsatisfiability are independent of
the spectral and rounding assumptions in the size lower bound. -/
namespace ModFrege.Ports
open PhaseCheck Finset
variable {b D p q ℓ r : ℕ} {Z ι : Type} [Field Z] [DecidableEq Z] [Fintype Z]

/-- At radius zero the gauge can be fixed using the first column. -/
def initial (Z : Type) [Field Z] [DecidableEq Z] [Fintype Z] (hb : 2 ≤ b) :
    Round b 0 Z where
  pick x i := x (i,⟨0,by omega⟩)
  cov x r := ⟨-r ⟨0,by omega⟩,fun i => by simp [adjust,sub_eq_add_neg]⟩
  good := univ
  many := by rw [card_univ]; omega
  stable := by
    intro c _ y hy
    obtain ⟨a,h,rfl⟩ := mem_image.mp hy
    have hz : a=0 := by
      have he : support a=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_filter.mp h).2)
      funext i
      by_contra hi
      have hi' : i ∈ support a := mem_filter.mpr ⟨mem_univ _,hi⟩
      rw [he] at hi'
      exact notMem_empty _ hi'
    refine ⟨0,?_⟩
    simp [hz]
    omega

def formula (Z : Type) [Field Z] [DecidableEq Z] [Fintype Z] (hb : 2 ≤ b) : CNF (Edge b × Z) :=
  (instanceOf (initial Z hb) hb (by omega)).formula

theorem formula_eq (h : Round b D Z) (hb : 2 ≤ b) (small : 8*D ≤ b) :
    (instanceOf h hb small).formula=formula Z hb := rfl

theorem unsat (hb : 2 ≤ b) (v : Edge b × Z → Bool) : ∃ C ∈ formula Z hb, ∀ l ∈ C, v l.1 ≠ l.2 :=
  (instanceOf (initial Z hb) hb (by omega)).unsat grad_const (charge_one hb) v

theorem width (hb : 2 ≤ b) (small : Fintype.card Z ≤ 3) : Width (formula Z hb) 3 :=
  (instanceOf (initial Z hb) hb (by omega)).width narrow small
variable [Fact p.Prime] [Fact q.Prime] [Fintype ι]
theorem variable_count (b q : ℕ) [Fact q.Prime] :
    Fintype.card (Edge b × ZMod q)=q*(b*(b-1)+b.choose 2) := by
  rw [Fintype.card_prod,edges,ZMod.card,count,mul_comm]

theorem lower (h : Round b D (ZMod q)) (hb : 2 ≤ b) (small : 8*D ≤ b)
    (different : p ≠ q) (few : q ≤ 3) (room : 16*(3*(r+1)*(p-1))^ℓ ≤ D)
    {G : Net p (Edge b × ZMod q) ι ℓ}
    (refute : Refutation G (formula (ZMod q) hb)) : 2^r < Fintype.card ι := by
  have pos : 1 ≤ (3*(r+1)*(p-1))^ℓ := budget_one (t:=3*(r+1)) (by omega) p ℓ
  obtain ⟨hw,hn,hd,A,ha⟩ := (instanceOf h hb small).package different few narrow (by omega)
  exact exponential A hn hd ha hw room refute
end ModFrege.Ports

/-! A direct count of the explicit initial clauses, and a bound in
integer arithmetic with no rounding convention for logarithms left open. -/
namespace ModFrege.Ports
open PhaseCheck Finset Classical
variable {b D p q ℓ : ℕ} {Z ι : Type} [Field Z] [DecidableEq Z] [Fintype Z]

def violations (hb : 2 ≤ b) (i : Vertex b) :=
  let a : Edge b → Z := grad (axis i 1)
  (univ.filter fun x => dot a x ≠ charge hb (axis i 1)).image (reject a)

lemma violations_bound (hb : 2 ≤ b) (i : Vertex b) :
    (violations (Z:=Z) hb i).card ≤ (Fintype.card Z)^3 := by
  let a : Edge b → Z := grad (axis i 1)
  let S := support a
  let extend (f : ↥S → Z) := fun j : Edge b => if h : j ∈ S then f ⟨j,h⟩ else 0
  let L := univ.image (fun f : ↥S → Z => reject a (extend f))
  have sub : violations (Z:=Z) hb i ⊆ L := by
    intro C hC
    obtain ⟨x,_,rfl⟩ := mem_image.mp hC
    refine mem_image.mpr ⟨fun i => x i.val,mem_univ _,?_⟩
    change reject a _ = reject a x
    apply Finset.image_congr
    intro j hj
    dsimp only
    rw [show extend (fun i => x i.val) j=x j from dite_eq_left (show j ∈ S from hj)]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_coe]
  exact Nat.pow_le_pow_right Fintype.card_pos (narrow i)

def clauses (Z : Type) [Field Z] [DecidableEq Z] [Fintype Z] (hb : 2 ≤ b) :=
  univ.image (someValue Z (E:=Edge b)) ∪
    ((univ : Finset (Edge b × Z × Z)).filter (fun x => x.2.1≠x.2.2)).image
      (fun x => uniqueValue x.1 x.2.1 x.2.2) ∪
    univ.biUnion (violations (Z:=Z) hb)

lemma clauses_eq (hb : 2 ≤ b) : ↑(clauses Z hb)=formula Z hb := by
  ext C
  change C ∈ clauses Z hb ↔ C ∈ (instanceOf (initial Z hb) hb _).formula
  simp only [clauses,mem_union,mem_image,mem_filter,mem_univ,true_and,mem_biUnion,
    Stable.formula,Set.mem_ofPred_eq,violations,Prod.exists]
  simp only [or_assoc,eq_comm]
  all_goals rfl

theorem clauses_bound (hb : 2 ≤ b) :
    (clauses Z hb).card ≤ count b + count b * (Fintype.card Z)^2 +
      b*b*(Fintype.card Z)^3 := by
  unfold clauses
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans ?_)
      (card_image_le.trans ((card_filter_le _ _).trans ?_))))
    ((card_biUnion_le_card_mul _ _ _ (fun i _ => violations_bound (Z:=Z) hb i)).trans ?_))
  · rw [card_univ,edges]
  · rw [card_univ,Fintype.card_prod,Fintype.card_prod,edges,pow_two]
  · rw [card_univ,vertices]
variable [Fact q.Prime]

lemma order (hb : 2 ≤ b) (hq : q ≤ 3) :
    b*b ≤ Fintype.card (Edge b × ZMod q) ∧
    Fintype.card (Edge b × ZMod q) ≤ 6*(b*b) := by
  rw [variable_count]
  have lo := (Fact.out : Nat.Prime q).two_le
  have u₁ : b.choose 2 ≤ b*b := by rw [← pow_two]; exact Nat.choose_le_pow _ _
  have u₂ : b*(b-1) ≤ b*b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have u₃ : b*b ≤ 2*(b*(b-1)) := by
    rw [mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨u₃.trans (Nat.mul_le_mul lo (Nat.le_add_right _ _)),
    (Nat.mul_le_mul hq (Nat.add_le_add u₂ u₁)).trans (by omega)⟩

lemma linear_clauses (hb : 2 ≤ b) (hq : q ≤ 3) :
    (clauses (ZMod q) hb).card ≤ 32 * Fintype.card (Edge b × ZMod q) := by
  apply (clauses_bound _).trans
  rw [ZMod.card]
  have lo := (order hb hq).1
  have e : 2*count b ≤ Fintype.card (Edge b × ZMod q) :=
    (Nat.mul_le_mul_right _ (Fact.out : Nat.Prime q).two_le).trans_eq (variable_count b q).symm
  have u := Nat.mul_le_mul_left (count b) (Nat.pow_le_pow_left hq 2)
  have v := Nat.mul_le_mul_left (b*b) (Nat.pow_le_pow_left hq 3)
  omega
variable [Fact p.Prime] [Fintype ι]

theorem logarithmic (h : Round b D (ZMod q)) (hb : 2 ≤ b) (small : 8*D ≤ b)
    (different : p ≠ q) (few : q ≤ 3) (positive : 1 ≤ ℓ) {S k : ℕ}
    (size : Fintype.card ι ≤ S) (scale : b < (D+1)^k)
    {G : Net p (Edge b × ZMod q) ι ℓ} (refute : Refutation G (formula (ZMod q) hb)) :
    b < (48*(p-1)*(S.log2+2))^(ℓ*k) := by
  have low : S < 2^(S.log2+1) := by
    by_cases hz : S=0
    · subst S; decide
    exact (Nat.log2_lt hz).mp (by omega)
  have high : D < 16*(3*(S.log2+2)*(p-1))^ℓ := by
    by_contra! he
    have ht := lower (r:=S.log2+1) h hb small different few he refute
    exact (not_lt_of_ge (ht.le.trans size)) low
  apply scale.trans_le
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  calc
    D+1 ≤ 16*(3*(S.log2+2)*(p-1))^ℓ := high
    _ ≤ 16^ℓ*(3*(S.log2+2)*(p-1))^ℓ :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
    _ = _ := by rw [← mul_pow]; congr 1; ring
end ModFrege.Ports
