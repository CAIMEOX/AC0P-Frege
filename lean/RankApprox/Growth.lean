import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Basic
import RankApprox.Core

noncomputable section
/-! Elementary dimension inequalities. All ranks below refer to the
image of the indicated subspace, not to an invariant restriction. -/
namespace RankApprox
open Module Submodule LinearMap Finset
variable {p : ℕ} [Fact p.Prime] {V T : Type}
  [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  [AddCommGroup T] [Module (ZMod p) T]

def rk (W : Submodule (ZMod p) V) (F : V →ₗ[ZMod p] T) := finrank (ZMod p) (W.map F)
lemma rk_as_gap (W : Submodule (ZMod p) V) (F : V →ₗ[ZMod p] T) : rk W F = gap W (ker F) := by
  have h := finrank_range_add_finrank_ker (F.comp W.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← finrank_map_subtype_eq W,Submodule.map_comap_eq,Submodule.range_subtype] at h
  unfold rk gap
  omega

lemma gap_mono {W Z B : Submodule (ZMod p) V} (h : W ≤ Z) : gap W B ≤ gap Z B := by
  have r := finrank_sup_add_finrank_inf_eq W (Z ⊓ B)
  rw [← inf_assoc, inf_eq_left.mpr h] at r
  have le := Submodule.finrank_mono (show W ⊔ (Z ⊓ B) ≤ Z from sup_le h inf_le_left)
  unfold gap
  omega

lemma gap_step {W B C : Submodule (ZMod p) V} : gap W (B ⊓ C) = gap W B + gap (W ⊓ B) C := by
  have h := Submodule.finrank_mono (show W ⊓ B ≤ W from inf_le_left)
  have g := Submodule.finrank_mono (show (W ⊓ B) ⊓ C ≤ W ⊓ B from inf_le_left)
  unfold gap
  rw [← inf_assoc]
  omega

lemma gap_inf_le (W B C : Submodule (ZMod p) V) : gap W (B ⊓ C) ≤ gap W B + gap W C := by
  rw [gap_step]
  exact Nat.add_le_add_left (gap_mono inf_le_left) _

omit [FiniteDimensional (ZMod p) V] in
lemma gap_bound (W B : Submodule (ZMod p) V) : gap W B ≤ finrank (ZMod p) W := Nat.sub_le _ _
lemma kernel_gain (F : V →ₗ[ZMod p] T) (Y Z B : Submodule (ZMod p) V)
    (hy : Y ≤ Z) (hold : Z ⊓ ker F ≤ B) (hnew : Y ≤ B) :
    gap Z B + rk Y F ≤ rk Z F := by
  have h := finrank_sup_add_finrank_inf_eq Y (Z ⊓ ker F)
  rw [← inf_assoc,inf_eq_left.mpr hy] at h
  have hle : Y ⊔ Z ⊓ ker F ≤ Z ⊓ B := sup_le (le_inf hy hnew) (le_inf inf_le_left hold)
  have b := Submodule.finrank_mono hle
  have c := Submodule.finrank_mono (show Z ⊓ B ≤ Z from inf_le_left)
  have d := Submodule.finrank_mono (show Y ⊓ ker F ≤ Y from inf_le_left)
  rw [rk_as_gap,rk_as_gap]
  unfold gap
  omega

lemma gap_sum_le {ι : Type} (W : Submodule (ZMod p) V) (s : Finset ι)
    (fam : ι → Submodule (ZMod p) V) :
    gap W (⨅ i ∈ s, fam i) ≤ ∑ i ∈ s, gap W (fam i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (⨅ i ∈ (∅ : Finset ι), fam i) = ⊤ := by
      exact top_unique (le_iInf fun i => le_iInf fun h => (notMem_empty i h).elim)
    rw [he,gap,inf_top_eq,Nat.sub_self,sum_empty]
  | insert a s ha ih =>
    rw [Finset.iInf_insert,sum_insert ha]
    exact (gap_inf_le _ _ _).trans (Nat.add_le_add_left ih _)

theorem common {ι : Type} (W : Submodule (ZMod p) V) (hne : W ≠ ⊥)
    (s : Finset ι) (fam : ι → Submodule (ZMod p) V) {t : ℕ}
    (good : ∀ i ∈ s, Small W (fam i) t) (budget : 2*3^t*s.card < 4^t) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ s, v ∈ fam i := by
  have pos : 0 < finrank (ZMod p) W :=
    Nat.pos_of_ne_zero fun h => hne (Submodule.finrank_eq_zero.mp h)
  have le := Nat.mul_le_mul_left (4^t) (gap_sum_le W s fam)
  rw [mul_sum] at le
  have total := le.trans (sum_le_sum good)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_assoc,mul_comm s.card] at total
  have lt := total.trans_lt (Nat.mul_lt_mul_of_pos_right budget pos)
  have ht : W ⊓ (⨅ i ∈ s, fam i) ≠ ⊥ := by
    intro h
    rw [gap,Submodule.finrank_eq_zero.mpr h,Nat.sub_zero] at lt
    exact (lt_irrefl _ lt)
  obtain ⟨v,⟨hv,hmem⟩,hn⟩ := exists_mem_ne_zero_of_ne_bot ht
  exact ⟨v,hv,hn,fun i hi => (mem_iInf _).mp ((mem_iInf _).mp hmem i) hi⟩
end RankApprox

/-! Fix the expansion budget before any gate polynomials are chosen.
The minimizer controls every subsequent local error map. -/
namespace RankApprox
open Module Submodule MvPolynomial Finset Classical
variable {p : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V] [Module (ZMod p) V]
  {U W : Submodule (ZMod p) V} {D Δ : ℕ}

def expand (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : Submodule (ZMod p) V :=
  ⨆ f : {f : MvPolynomial σ (ZMod p) // totalDegree f ≤ Δ}, W.map (X.ev f.val)

lemma expand_le {X : Action σ U D} {Z : Submodule (ZMod p) V}
    (h : ∀ f, totalDegree f ≤ Δ → ∀ v ∈ W, X.ev f v ∈ Z) :
    expand X Δ W ≤ Z := by
  refine iSup_le ?_
  rintro ⟨f,hf⟩ _ ⟨v,hv,rfl⟩
  exact h _ hf _ hv

lemma map_le_expand (X : Action σ U D) {f : MvPolynomial σ (ZMod p)}
    (hf : totalDegree f ≤ Δ) : W.map (X.ev f) ≤ expand X Δ W :=
  le_iSup (fun a : {a // totalDegree a ≤ Δ} => W.map (X.ev a.val)) ⟨f,hf⟩

lemma expand_mono (X : Action σ U D) (Δ : ℕ) {Y : Submodule (ZMod p) V}
    (h : Y ≤ W) : expand X Δ Y ≤ expand X Δ W := by
  refine expand_le fun f hf v hv => (map_le_expand X hf) ?_
  exact mem_map.mpr ⟨v,h hv,rfl⟩

lemma le_expand (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : W ≤ expand X Δ W := by
  intro v hv
  apply map_le_expand X (f:=1) (show totalDegree (1:MvPolynomial σ (ZMod p)) ≤ Δ by simp)
  exact mem_map.mpr ⟨v,hv,by rw [X.one,Module.End.one_apply]⟩

structure Minimum (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : Prop where
  sub : W ≤ U
  ne : W ≠ ⊥
  upper : finrank (ZMod p) (expand X Δ W) ≤ 2*finrank (ZMod p) W
  lower : ∀ Y ≤ U, finrank (ZMod p) (expand X Δ W)*finrank (ZMod p) Y ≤
    finrank (ZMod p) (expand X Δ Y)*finrank (ZMod p) W
variable [FiniteDimensional (ZMod p) V]

lemma positive_dim {W : Submodule (ZMod p) V} (h : W ≠ ⊥) : 0 < finrank (ZMod p) W :=
  Nat.pos_of_ne_zero fun e => h (Submodule.finrank_eq_zero.mp e)

theorem minimum_exists (X : Action σ U D) (Δ : ℕ) (hne : U≠⊥)
    (hd : finrank (ZMod p) V ≤ 2*finrank (ZMod p) U) : ∃ W, Minimum X Δ W := by
  let _ : Finite V := Module.finite_of_finite (ZMod p)
  let _ : Finite (Submodule (ZMod p) V) :=
    Finite.of_injective (SetLike.coe : Submodule (ZMod p) V → Set V) SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule (ZMod p) V)
  let candidates := (univ : Finset (Submodule (ZMod p) V)).filter fun W => W ≤ U ∧ W ≠ ⊥
  let ratio := fun W : Submodule (ZMod p) V =>
    (finrank (ZMod p) (expand X Δ W) : ℚ) / (finrank (ZMod p) W : ℚ)
  have mem (Y : Submodule (ZMod p) V) (h : Y ≤ U) (hn : Y ≠ ⊥) : Y ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _,h,hn⟩
  obtain ⟨W,hw,hmin⟩ := exists_min_image candidates ratio ⟨U,mem _ le_rfl hne⟩
  obtain ⟨hsub,hneq⟩ := (mem_filter.mp hw).2
  have lower : ∀ Y ≤ U, finrank (ZMod p) (expand X Δ W)*finrank (ZMod p) Y ≤
      finrank (ZMod p) (expand X Δ Y)*finrank (ZMod p) W := by
    intro Y hY
    by_cases hn : Y=⊥
    · rw [Submodule.finrank_eq_zero.mpr hn,mul_zero]; exact Nat.zero_le _
    have hwpos : 0 < (finrank (ZMod p) W : ℚ) := by exact_mod_cast positive_dim hneq
    have hypos : 0 < (finrank (ZMod p) Y : ℚ) := by exact_mod_cast positive_dim hn
    have he := (div_le_div_iff₀ hwpos hypos).mp (hmin Y (mem _ hY hn))
    exact_mod_cast he
  refine ⟨W,hsub,hneq,?_,lower⟩
  apply Nat.le_of_mul_le_mul_right _ (positive_dim hne)
  refine (lower U le_rfl).trans ?_
  rw [mul_right_comm 2]
  exact Nat.mul_le_mul_right _ ((expand X Δ U).finrank_le.trans hd)

theorem Minimum.compare {X : Action σ U D} (h : Minimum X Δ W)
    (B : Submodule (ZMod p) V) (hstable : expand X Δ (W ⊓ B) ≤ B) :
    gap (expand X Δ W) B ≤ 2*gap W B := by
  have hl := h.lower (W ⊓ B) (inf_le_left.trans h.sub)
  have hs := Submodule.finrank_mono
    (le_inf (expand_mono X Δ (show W ⊓ B ≤ W from inf_le_left)) hstable)
  have he := hl.trans (Nat.mul_le_mul_right (finrank (ZMod p) W) hs)
  apply Nat.le_of_mul_le_mul_right _ (positive_dim h.ne)
  rw [gap,gap,Nat.sub_mul]
  refine le_trans (Nat.sub_le_sub_left he _) ?_
  rw [← Nat.mul_sub]
  refine le_trans (Nat.mul_le_mul_right _ h.upper) ?_
  rw [mul_right_comm 2]
end RankApprox

/-! Binary selection of a linear combination. On the current space,
each image has a linear retraction killing the image of the kernel under
the other operators. This substitutes for generic-rank specialization. -/
namespace RankApprox
open Module Submodule LinearMap Finset
variable {p : ℕ} [Fact p.Prime] {V : Type}
  [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]

/-- The old image is common to both coefficient choices. It is
disjoint from the contribution of the newly offered operator. -/
lemma two_choices (Y : Submodule (ZMod p) V) (A G T : Module.End (ZMod p) V)
    (fix : ∀ v ∈ Y, T (G v) = G v) (kill : ∀ v ∈ Y, G v=0 → T (A v)=0) :
    2*rk (Y ⊓ ker G) A + rk Y G ≤ rk Y A + rk Y (G+A) := by
  let B := (Y ⊓ ker G).map A
  have hB : B ≤ Y.map A ⊓ Y.map (G+A) := by
    refine le_inf (map_mono inf_le_left) ?_
    rintro _ ⟨v,⟨hv,hg⟩,rfl⟩
    refine ⟨v,hv,?_⟩
    rw [LinearMap.add_apply,show G v=0 from hg,zero_add]
  have hG : Y.map G ≤ Y.map A ⊔ Y.map (G+A) := by
    rintro _ ⟨v,hv,rfl⟩
    refine Submodule.mem_sup.mpr ⟨-(A v),neg_mem (mem_map.mpr ⟨v,hv,rfl⟩), (G+A) v,
      mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [LinearMap.add_apply]
    abel
  have hlo : Y.map G ⊔ B ≤ Y.map A ⊔ Y.map (G+A) :=
    sup_le hG ((hB.trans inf_le_left).trans le_sup_left)
  have disjoint : Disjoint (Y.map G) B := by
    refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨v,hv,rfl⟩ ⟨w,⟨hw,hg⟩,he⟩
    rw [← fix v hv,← he]
    exact kill w hw hg
  have h := finrank_sup_add_finrank_inf_eq (Y.map G) B
  rw [Submodule.finrank_eq_zero.mpr disjoint.eq_bot,add_zero] at h
  have hi := Nat.add_le_add (Submodule.finrank_mono hlo) (Submodule.finrank_mono hB)
  rw [finrank_sup_add_finrank_inf_eq,h] at hi
  unfold rk
  unfold B at hi
  omega
variable {J : Type}

/-- No invariance under the input operators is assumed. -/
theorem select_subset (s : Finset J) (Y : Submodule (ZMod p) V) (G T : J → Module.End (ZMod p) V)
    (fix : ∀ i, ∀ v ∈ Y, T i (G i v) = G i v) (kill : ∀ i j, ∀ v ∈ Y, G i v=0 → T i (G j v)=0) :
    ∃ t ⊆ s, gap Y (⨅ i ∈ s, ker (G i)) ≤ 2*rk Y (∑ i ∈ t, G i) := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    have he : (⨅ i ∈ (∅ : Finset J), ker (G i)) = ⊤ :=
      top_unique (le_iInf fun i => le_iInf fun h => (notMem_empty i h).elim)
    refine ⟨∅,empty_subset _,?_⟩
    rw [he,gap,inf_top_eq,Nat.sub_self]
    exact Nat.zero_le _
  | insert i s hi ih =>
    obtain ⟨t,ht,hr⟩ := ih (Y ⊓ ker (G i)) (fun j v hv => fix j v hv.1)
      (fun j k v hv => kill j k v hv.1)
    let A := ∑ j ∈ t, G j
    have hkill : ∀ v ∈ Y, G i v=0 → T i (A v)=0 := by
      intro v hv hz
      rw [show A = ∑ j ∈ t, G j from rfl,LinearMap.sum_apply,map_sum]
      exact sum_eq_zero fun j _ => kill i j v hv hz
    have h := two_choices Y A (G i) (T i) (fix i) hkill
    rw [Finset.iInf_insert,gap_step,← rk_as_gap]
    by_cases hl : rk Y A ≤ rk Y (G i + A)
    · refine ⟨insert i t,insert_subset_insert i ht,?_⟩
      rw [sum_insert (fun hit => hi (ht hit))]
      unfold A at h hl
      omega
    · refine ⟨t,ht.trans (subset_insert _ _),?_⟩
      unfold A at h hl
      omega

theorem retain [Fintype J] (Y : Submodule (ZMod p) V) (G T : J → Module.End (ZMod p) V)
    (fix : ∀ i, ∀ v ∈ Y, T i (G i v) = G i v) (kill : ∀ i j, ∀ v ∈ Y, G i v=0 → T i (G j v)=0)
    (sep : ∀ v ∈ Y, (∀ i, G i v=0) → v=0) :
    ∃ t : Finset J, finrank (ZMod p) Y ≤ 2*rk Y (∑ i ∈ t, G i) := by
  obtain ⟨t,_,ht⟩ := select_subset univ Y G T fix kill
  have hz : Y ⊓ (⨅ i ∈ (univ : Finset J), ker (G i)) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro v hv
    exact sep v hv.1 fun i => (mem_iInf _).mp ((mem_iInf _).mp hv.2 i) (mem_univ i)
  rw [gap,Submodule.finrank_eq_zero.mpr hz,Nat.sub_zero] at ht
  exact ⟨t,ht⟩
end RankApprox

/-! Polynomial identities applied at one vector. Every use of the
multiplication law includes all factors to the right of the cut. -/
namespace RankApprox
open MvPolynomial Module Submodule Finset

abbrev RPoly (σ : Type) (p : ℕ) := MvPolynomial σ (ZMod p)
variable {p : ℕ} [Fact p.Prime] {σ V : Type}
  [AddCommGroup V] [Module (ZMod p) V] {U : Submodule (ZMod p) V}
  {D a : ℕ} {v : V} (X : Action σ U D)

omit [Fact p.Prime] in
lemma degree_sum {J : Type} (g : J → RPoly σ p) (s : Finset J)
    (h : ∀ i, totalDegree (g i) ≤ a) : totalDegree (∑ j ∈ s, g j) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (h i) ih)

lemma degree_step (P q : RPoly σ p) (hq : totalDegree q ≤ a) :
    totalDegree (P * (1 - q^(p-1))) ≤ totalDegree P + (p-1)*a := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_one]; exact Nat.zero_le _
  · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq)

lemma Action.swap (A B : RPoly σ p) (h : totalDegree A + totalDegree B ≤ D)
    (hv : v ∈ U) : X.ev A (X.ev B v)=X.ev B (X.ev A v) := by
  rw [← X.mul _ _ h _ hv,mul_comm,X.mul _ _ (by omega) _ hv]

lemma Action.three (A B C : RPoly σ p)
    (h : totalDegree A + totalDegree B + totalDegree C ≤ D) (hv : v ∈ U) :
    X.ev A (X.ev B (X.ev C v)) = X.ev (A*B*C) v := by
  rw [← X.mul B C (by omega) _ hv,
    ← X.mul A (B*C) (by have := totalDegree_mul B C; omega) _ hv,mul_assoc]

lemma Action.retract (A B : RPoly σ p)
    (h : (p-1)*totalDegree A + totalDegree A + totalDegree B ≤ D) (hv : v ∈ U) :
    X.ev (A^(p-1)) (X.ev A (X.ev B v)) = X.ev A (X.ev B v) := by
  have hd : totalDegree (A^(p-1)) + totalDegree A + totalDegree B ≤ D := by
    have := totalDegree_pow A (p-1)
    omega
  rw [X.three _ _ _ hd hv,← X.mul A B (by omega) _ hv]
  have he := X.cube (A^(p-1)*A*B - A*B)
    ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_mul _ _) _ |>.trans hd))
      ((totalDegree_mul _ _).trans (by omega)))) (by
        intro x _
        have hp := (Fact.out (p:=p.Prime)).two_le
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p),map_sub,map_mul,map_pow,
          ZMod.pow_card,map_mul,sub_self]) v hv
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at he
  exact he

lemma Action.kill (A B C : RPoly σ p)
    (h : (p-1)*totalDegree A + totalDegree B + totalDegree C ≤ D)
    (hv : v ∈ U) (hz : X.ev A (X.ev C v)=0) :
    X.ev (A^(p-1)) (X.ev B (X.ev C v))=0 := by
  have hp := (Fact.out (p:=p.Prime)).two_le
  have ht : totalDegree (A^(p-1)) + totalDegree B + totalDegree C ≤ D := by
    have := totalDegree_pow A (p-1)
    omega
  have hp' : p-1=p-2+1 := by omega
  have hs : totalDegree (A^(p-2)*B) + totalDegree A + totalDegree C ≤ D := by
    rw [hp',Nat.add_mul,one_mul] at h
    have := totalDegree_pow A (p-2)
    have := totalDegree_mul (A^(p-2)) B
    omega
  rw [X.three _ _ _ ht hv,show A^(p-1)*B=(A^(p-2)*B)*A by
    rw [hp',pow_succ,mul_right_comm],← X.three _ _ _ hs hv,hz,map_zero]
end RankApprox
