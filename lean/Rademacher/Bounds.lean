import Mathlib.Tactic.FieldSimp
import Rademacher.Moments
import Rademacher.Core

noncomputable section
/-! If one sign sum has modulus at least one half, at most one value
of its independent integer coefficient can make the final sum small. -/
namespace Rademacher
open Finset Classical
open SpectrumCheck (mass)
variable {I : Type} [Fintype I] [DecidableEq I]

lemma bad_family (v : I → ℂ) (hv : mass v=1) :
    128*(univ.filter (fun s : Family I => ∀ i, ‖S (s i) v‖<1/2)).card ≤
      Fintype.card (Family I) := by
  let A := univ.filter (fun a : Sign I => ‖S a v‖<1/2)
  rw [repeated (fun a : Sign I => ‖S a v‖<1/2) 64]
  rw [show Fintype.card (Family I) = _ from Fintype.card_pi_const (Sign I) 64]
  have h : 32*A.card ≤ 29*Fintype.card (Sign I) := sign_small v hv
  have hp := Nat.pow_le_pow_left h 64
  rw [mul_pow,mul_pow] at hp
  apply Nat.le_of_mul_le_mul_left _ (show 0<32^64 by positivity)
  rw [mul_left_comm (32^64) 128]
  refine (Nat.mul_le_mul_left _ hp).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

lemma gap_lower {n m : ℕ} (h : n < m) : 1 ≤ ‖(m:ℂ)-n‖ := by
  rw [← Nat.cast_sub h.le,Complex.norm_natCast]
  exact_mod_cast (show 1 ≤ m-n by omega)

lemma distinct {n m : Fin 128} (h : n ≠ m) : 1 ≤ ‖(n.val:ℂ)-m.val‖ := by
  rcases lt_or_gt_of_ne h with hn|hn
  · rw [norm_sub_rev]; exact gap_lower hn
  · exact gap_lower hn

omit [DecidableEq I] in
lemma change_coeff (s : Family I) (v : I → ℂ) (j : Fin 64) (a b : Coeff)
    (h : ∀ i, i ≠ j → a i=b i) :
    H (s,a) v - H (s,b) v = (((a j).val:ℂ) - (b j).val) * S (s j) v := by
  rw [H_eq,H_eq,← sum_sub_distrib,sum_eq_single j]
  · dsimp only
    ring
  · intro i _ hi; simp only [h i hi,sub_self]
  · simp

omit [DecidableEq I] in
lemma single_coeff (s : Family I) (v : I → ℂ) (j : Fin 64) (hj : 1/2 ≤ ‖S (s j) v‖) :
    128 * (univ.filter fun b : Coeff => ‖H (s,b) v‖ < 1/8).card ≤ Fintype.card Coeff := by
  suffices he : Fintype.card (Fin 128) *
      (univ.filter fun b : Coeff => ‖H (s,b) v‖ < 1/8).card ≤ Fintype.card Coeff by
    rw [Fintype.card_fin] at he
    exact he
  refine pinned (fun b : Coeff => ‖H (s,b) v‖<1/8) j ?_
  intro a h₁ b h₂ he
  have eq : a j=b j := by
    by_contra hn
    have h₃ := norm_sub_le (H (s,a) v) (H (s,b) v)
    rw [change_coeff _ _ _ _ _ he,norm_mul] at h₃
    have h₄ := mul_le_mul (distinct hn) hj (by norm_num) (norm_nonneg _)
    linarith
  funext i
  by_cases hi : i=j
  · rwa [hi]
  · exact he _ hi

theorem small_ball (v : I → ℂ) (hv : mass v=1) :
    16 * (univ.filter (fun s : Draw I => ‖H s v‖<1/8)).card ≤ Fintype.card (Draw I) := by
  have h := exceptional (P:=fun s : Draw I => ‖H s v‖<1/8) _ (bad_family v hv) (by
    intro s hs
    simp only [mem_filter,mem_univ,true_and,not_forall,not_lt] at hs
    obtain ⟨j,hj⟩ := hs
    exact single_coeff s v j hj)
  exact le_trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 64)) (by
    change 64*_ ≤ Fintype.card (Family I × Coeff)
    omega)

/-! The integer coefficients have a deterministic norm bound. A large
sum must contain one large constituent sign sum. -/
lemma weight_bound (x : Fin 128) : ‖(x.val:ℂ)+1‖ ≤ 128 := by
  rw [← Nat.cast_succ,Complex.norm_natCast]
  exact_mod_cast (show x.val+1 ≤ 128 by omega)

omit [DecidableEq I] in
lemma large_term (v : I → ℂ) (s : Draw I) {δ : ℝ} (h : δ < ‖H s v‖) :
    ∃ j, δ/8192 < ‖S (s.1 j) v‖ := by
  by_contra! hb
  rw [H_eq] at h
  have le := norm_sum_le (univ : Finset (Fin 64))
    (fun j => (((s.2 j).val:ℂ)+1)*S (s.1 j) v)
  have hc (j : Fin 64) :
      ‖(((s.2 j).val:ℂ)+1)*S (s.1 j) v‖ ≤ 128*(δ/8192) := by
    rw [norm_mul]
    exact mul_le_mul (weight_bound _) (hb j) (norm_nonneg _) (by norm_num)
  have hm := le.trans (sum_le_card_nsmul _ _ _ fun j _ => hc j)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  push_cast at hm
  linarith

theorem tail (v : I → ℂ) {k : ℕ} {δ : ℝ} (hd : 0<δ) (hm : 8*(k:ℝ)*mass v ≤ (δ/8192)^2) :
    2^k * (univ.filter (fun s : Draw I => δ < ‖H s v‖)).card ≤
      64*Fintype.card (Draw I) := by
  have hb := many_fibres (J:=Fin 64) (α:=Family I) (β:=Coeff)
    (P:=fun s : Draw I => δ < ‖H s v‖)
    (Q:=fun j : Fin 64 => fun a : Family I => δ/8192 < ‖S (a j) v‖)
    (k:=2^k) (fun s h => large_term v s h)
    (fun j => cylinder_pred (fun a => δ/8192 < ‖S a v‖) j (sign_tail v (by positivity) hm))
  rw [Fintype.card_fin] at hb
  exact hb

/-! Simultaneous numerical parameters for perturbations of at most t
edges in a graph with at most 2(t+1)^200 edges. -/
lemma sq_le_pow {s : ℕ} (hs : 4 ≤ s) : s^2 ≤ 2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

lemma one_scale {t m q : ℕ} (ht : 10^16 ≤ t) (hm : m ≤ 2*(t+1)^200) (hq : q ≤ 3) :
    1024*(1+q*m) ≤ 2^t := by
  let s := t/201
  have hs : 1000 ≤ s := by unfold s; omega
  have le : t+1 ≤ 2^s := by
    apply le_trans _ (sq_le_pow (show 4 ≤ s by omega))
    have hl : t+1 ≤ 201*(s+1) := by unfold s; omega
    nlinarith
  have upper : 1+q*m ≤ 7*(t+1)^200 := by
    have hy : 1 ≤ (t+1)^200 := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul hq hm
    omega
  calc
    _ ≤ 1024*(7*(t+1)^200) := Nat.mul_le_mul_left _ upper
    _ ≤ (t+1)^201 := by
      rw [← mul_assoc,pow_succ' (t+1) 200]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ (2^s)^201 := Nat.pow_le_pow_left le _
    _ ≤ _ := by
      rw [← pow_mul,mul_comm s]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le t 201)

lemma many_scale {t m q : ℕ} (ht : 10^16 ≤ t) (hm : m ≤ 2*(t+1)^200) (hq : q ≤ 3) :
    64*(16*(1+q*m)^t) ≤ 2^(t*t) := by
  have h := Nat.pow_le_pow_left (one_scale ht hm hq) t
  rw [mul_pow,← pow_mul] at h
  rw [← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.le_pow (a:=1024) (b:=t) (by omega))) h

lemma moment_scale {t : ℕ} (ht : 10^16 ≤ t) {a : ℝ} (ha : a ≤ 49/(t:ℝ)^19) :
    8*((t*t:ℕ):ℝ)*a ≤ (1/(t:ℝ)^8/8192)^2 := by
  have h : (10:ℝ)^16 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp : 0 < (t:ℝ) := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left ha (by positivity)) ?_
  rw [Nat.cast_mul]
  field_simp
  linarith

theorem bounds (I : Type) [Fintype I] [DecidableEq I] {t m q : ℕ}
    (ht : 10^16 ≤ t) (hm : m ≤ 2*(t+1)^200) (hq : q ≤ 3) :
    Bounds I t m q := by
  refine ⟨small_ball,?_⟩
  intro w hw
  have hp : 0 < (t:ℝ) := by positivity
  have he := tail w (k:=t*t) (δ:=1/(t:ℝ)^8) (by positivity) (moment_scale ht hw)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64 by decide)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (many_scale ht hm hq)).trans he
end Rademacher
