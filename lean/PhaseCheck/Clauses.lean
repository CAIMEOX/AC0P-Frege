import Mathlib.FieldTheory.Finite.GaloisField
import PhaseCheck.Action
import ModFrege.Model

noncomputable section
/-! The statement uses exactly one Boolean indicator per value per edge,
and forbids each inconsistent incident tuple by one all-negative clause. -/
namespace PhaseCheck
open Module Finset MvPolynomial ModFrege
open scoped Classical
variable {E Z : Type} [Field Z] [Fintype Z] [DecidableEq E] [DecidableEq Z]

def someValue (Z : Type) [Field Z] [Fintype Z] [DecidableEq Z] (e : E) :
    Finset (Lit (E × Z)) := univ.image fun x => ((e,x),true)

def uniqueValue (e : E) (a b : Z) : Finset (Lit (E × Z)) := {((e,a),false),((e,b),false)}
variable [Fintype E]

def reject (a x : E → Z) : Finset (Lit (E × Z)) :=
  (univ.filter fun i => a i ≠ 0).image fun i => ((i,x i),false)
namespace Stable
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V] {D : ℕ}
    (s : Stable V E Z D) (φ : Phase Z K)

def formula : CNF (E × Z) :=
  {C | (∃ e, C=someValue Z e) ∨ (∃ e a b, a≠b ∧ C=uniqueValue e a b) ∨
      ∃ i x, dot (s.grad (axis i 1)) x ≠ s.charge (axis i 1) ∧
        C=reject (s.grad (axis i 1)) x}

def Narrow := ∀ i, wt (s.grad (axis i 1)) ≤ 3
theorem width (hn : s.Narrow) (hz : Fintype.card Z ≤ 3) : Width s.formula 3 := by
  rintro C (⟨e,rfl⟩|⟨e,a,b,_,rfl⟩|⟨i,x,_,rfl⟩)
  · exact card_image_le.trans (card_univ.trans_le hz)
  · exact (card_insert_le _ _).trans (by simp)
  · exact card_image_le.trans (hn i)
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

omit [Field Z] [Fintype Z] [DecidableEq E] [DecidableEq Z] [Fintype E] in
lemma vdeg (C : Finset (Lit (E × Z))) : (violation p C).totalDegree ≤ C.card := by
  have hl : ∀ i ∈ C, (1-litVal p i).totalDegree ≤ 1 := by
    intro i _
    apply deg_neg
    unfold litVal
    split
    · exact (totalDegree_X _).le
    · exact deg_neg (totalDegree_X _).le
  exact (deg_prod hl).trans (by simp)

omit [Field Z] [Fintype Z] [DecidableEq E] [Fintype E] in
lemma falsify {C : Finset (Lit (E × Z))} {x : E → Z} (l : Lit (E × Z)) (hl : l ∈ C)
    (he : eval (fun j => bit (ZMod p) j x) (litVal p l) = 1) :
    eval (fun j => bit (ZMod p) j x) (violation p C)=0 := by
  rw [violation,map_prod]
  apply Finset.prod_eq_zero hl
  rw [map_sub,map_one,he,sub_self]

omit [Fintype Z] in
lemma violates_reject {x y a : E → Z} (hx : dot a x ≠ dot a y) :
    eval (fun j => bit (ZMod p) j x) (violation p (reject a y))=0 := by
  obtain ⟨e,he,hne⟩ : ∃ e, a e ≠ 0 ∧ x e ≠ y e := by
    by_contra! hn
    apply hx
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : a e=0
    · rw [h,zero_mul,zero_mul]
    · rw [hn e h]
  refine falsify p ((e,y e),false) (mem_image.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩) ?_
  simp [litVal,bit,hne]

theorem satisfies (hn : s.Narrow) (hd : 6 ≤ D) : Satisfies (s.action φ p) s.formula := by
  rintro C (⟨e,rfl⟩|⟨e,a,b,hne,rfl⟩|⟨i,y,hy,rfl⟩) v hv
  · have h : ∀ x : E → Z,
        eval (fun j => bit (ZMod p) j x) (violation p (someValue Z e)) = 0 := by
      intro x
      refine falsify p ((e,x e),true) (mem_image.mpr ⟨_,mem_univ _,rfl⟩) ?_
      simp [litVal,bit]
    rw [s.action_zero φ p _ h]; rfl
  · have h : ∀ x : E → Z,
        eval (fun j => bit (ZMod p) j x) (violation p (uniqueValue e a b))=0 := by
      intro x
      by_cases hx : x e=a
      · refine falsify p ((e,b),false) (by simp [uniqueValue]) ?_
        simp [litVal,bit,hx,hne]
      · refine falsify p ((e,a),false) (by simp [uniqueValue]) ?_
        simp [litVal,bit,hx]
    rw [s.action_zero φ p _ h]; rfl
  · apply s.seed φ p i _ _ _ v hv
    · have hc : (reject (s.grad (axis i 1)) y).card ≤ 3 := card_image_le.trans (hn i)
      exact (Nat.add_le_add ((vdeg _ _).trans hc) (hn i)).trans hd
    · intro x hx; exact violates_reject p (hx ▸ hy.symm)

lemma sum_dots (x : E → Z) : (∑ i : V, dot (s.grad (axis i 1)) x) =
      dot (s.grad (fun _ => 1)) x := by
  have hs : (fun _ : V => (1 : Z)) = ∑ i, axis i 1 := by
    funext i
    simp [Finset.sum_apply,axis]
  rw [hs,map_sum]
  simp only [dot,dotProduct,Finset.sum_apply,sum_mul]
  exact Finset.sum_comm

/-- At least one initial clause is false for every Boolean valuation. -/
theorem unsat (hg : s.grad (fun _ => 1) = 0) (hb : s.charge (fun _ => 1) ≠ 0)
    (v : E × Z → Bool) : ∃ C ∈ s.formula, ∀ l ∈ C, v l.1 ≠ l.2 := by
  by_contra! ok
  have hex (e : E) : ∃ t, v (e,t) = true := by
    obtain ⟨l,h,e'⟩ := ok _ (show someValue Z e ∈ s.formula from Or.inl ⟨e,rfl⟩)
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact ⟨t,e'⟩
  choose x hx using hex
  have hv (i : V) : dot (s.grad (axis i 1)) x = s.charge (axis i 1) := by
    by_contra h
    obtain ⟨l,hl,hb⟩ := ok _ (show reject (s.grad (axis i 1)) x ∈ s.formula from
      Or.inr (Or.inr ⟨i,x,h,rfl⟩))
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    exact Bool.false_ne_true (hb.symm.trans (hx _))
  have he := s.sum_dots x
  simp_rw [hv] at he
  rw [← map_sum,hg] at he
  have hs : (∑ i : V, axis i (1 : Z)) = fun _ => 1 := by
    funext i
    simp [Finset.sum_apply,axis]
  rw [hs] at he
  exact hb (he.trans (by simp [dot]))
end Stable

/-! A concrete scalar extension for any two distinct primes. No
primitive-root assumption survives in the final package. -/
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

abbrev Extension (p q : ℕ) [Fact p.Prime] := GaloisField p (q-1)
theorem hasPhase (h : p ≠ q) : Nonempty (Phase (ZMod q) (Extension p q)) := by
  have hp := (Fact.out : Nat.Prime p)
  have hq := (Fact.out : Nat.Prime q)
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun e => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp e))
  have hm := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hq] at hm
  have hd : q ∣ Nat.card (Extension p q)ˣ := by
    rw [Nat.card_units,GaloisField.card p (q-1) (by have := hq.one_lt; omega)]
    exact (Nat.modEq_iff_dvd' (show 1 ≤ p^(q-1) from Nat.pow_pos hp.pos)).mp hm.symm
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' q hd
  have hc' (n : ℕ) : w^(n % q) = w^n := by simpa only [hw] using pow_mod_orderOf w n
  refine ⟨⟨fun x => ↑(w^x.val),by simp,?_,?_,?_⟩⟩
  · intro x y; rw [ZMod.val_add,hc',pow_add,Units.val_mul]
  · intro x y eq
    have e : w^x.val=w^y.val := Units.ext eq
    have t := pow_eq_pow_iff_modEq.mp e
    rw [hw] at t
    exact ZMod.val_injective q (t.eq_of_lt_of_lt x.val_lt y.val_lt)
  · rw [ZMod.card,Ne,CharP.cast_eq_zero_iff _ p,Nat.prime_dvd_prime_iff_eq hp hq]; exact h

def chosen (h : p ≠ q) : Phase (ZMod q) (Extension p q) := Classical.choice (hasPhase h)
namespace Stable
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {D : ℕ} (s : Stable V E (ZMod q) D)

def starting (p : ℕ) [Fact p.Prime] := (s.U (Extension p q)).restrictScalars (ZMod p)

omit [DecidableEq V] in
theorem starting_ne (p : ℕ) [Fact p.Prime] : s.starting p ≠ ⊥ := by
  have he := s.dimension p (Extension p q)
  have hpos : 0 < finrank (ZMod p) (Space E (ZMod q) (Extension p q)) := finrank_pos
  intro h
  rw [show (s.U (Extension p q)).restrictScalars (ZMod p) = ⊥ from h,
    finrank_bot,mul_zero] at he
  exact (not_lt.mpr he) hpos

theorem package (h : p ≠ q) (hq : q ≤ 3) (hn : s.Narrow) (hd : 6 ≤ D) :
    Width s.formula 3 ∧
    s.starting p ≠ ⊥ ∧
    finrank (ZMod p) (Space E (ZMod q) (Extension p q)) ≤
       2 * finrank (ZMod p) (s.starting p) ∧
    ∃ X : RankApprox.Action (E × ZMod q) (s.starting p) D, Satisfies X s.formula :=
  ⟨s.width hn (by rw [ZMod.card]; exact hq), s.starting_ne p, s.dimension p _,
     s.action (chosen h) p,s.satisfies (chosen h) p hn hd⟩
end Stable
end PhaseCheck
