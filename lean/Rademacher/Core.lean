import SpectrumCheck.Core

noncomputable section
/-! A finite distribution of complex linear functionals. -/
namespace Rademacher
open Finset
open SpectrumCheck (mass)

abbrev Sign (I : Type) := I → Bool
abbrev Family (I : Type) := Fin 64 → Sign I
abbrev Coeff := Fin 64 → Fin 128
abbrev Draw (I : Type) := Family I × Coeff
variable {I : Type}

def eps (b : Bool) : ℂ := if b then 1 else -1
def amp (s : Draw I) (i : I) : ℂ := ∑ j : Fin 64, (((s.2 j).val : ℂ)+1)*eps (s.1 j i)
variable [Fintype I]

def H (s : Draw I) (v : I → ℂ) := ∑ i, amp s i * v i
def S (a : Sign I) (v : I → ℂ) := ∑ i, eps (a i) * v i
lemma H_sub (s : Draw I) (u v : I → ℂ) : H s (u-v)=H s u - H s v := by
  simp only [H,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma H_eq (s : Draw I) (v : I → ℂ) :
    H s v = ∑ j : Fin 64, (((s.2 j).val : ℂ)+1)*S (s.1 j) v := by
  simp only [H,amp,S,sum_mul,mul_sum,mul_assoc]
  exact sum_comm
open Classical in
structure Bounds (I : Type) [Fintype I] [DecidableEq I] (t m q : ℕ) : Prop where
  small : ∀ v : I → ℂ, mass v=1 →
    16 * (univ.filter fun s : Draw I => ‖H s v‖ < (1:ℝ)/8).card ≤
      Fintype.card (Draw I)
  tail : ∀ w : I → ℂ, mass w ≤ 49 / (t:ℝ)^19 →
    16*(1+q*m)^t * (univ.filter fun s : Draw I => 1 / (t:ℝ)^8 < ‖H s w‖).card ≤
      Fintype.card (Draw I)

/-! Counting cylinders and fibres in finite product spaces. No
independence is assumed when a distinguished coordinate is chosen
after the first block of the draw. -/
open Classical
variable {α β : Type} [Fintype α] [Fintype β]

lemma fibre_count (P : α × β → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ a : α, (univ.filter fun b => P (a,b)).card := by
  rw [card_filter,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

lemma cylinder {n : ℕ} (a : Finset α) (i : Fin n) :
    (univ.filter (fun x : Fin n → α => x i ∈ a)).card * Fintype.card α ≤
      a.card * Fintype.card (Fin n → α) := by
  let R := {j : Fin n // j ≠ i} → α
  have hc : Fintype.card (Fin n → α) = Fintype.card α * Fintype.card R :=
    (Fintype.card_congr (Equiv.piSplitAt i (fun _ => α))).trans (Fintype.card_prod _ _)
  have he : (univ.filter (fun x : Fin n → α => x i ∈ a)).card ≤
      (a ×ˢ (univ : Finset R)).card := by
    refine card_le_card_of_injOn (Equiv.piSplitAt i (fun _ => α)) ?_
      (Equiv.piSplitAt i (fun _ => α)).injective.injOn
    exact fun _ hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
  rw [card_product,card_univ] at he
  rw [hc,← Nat.mul_assoc,mul_right_comm]
  exact Nat.mul_le_mul_right _ he

lemma singleton_fibre {n : ℕ} (a : Finset (Fin n → α)) (i : Fin n)
    (pin : ∀ x ∈ a, ∀ y ∈ a, (∀ j, j ≠ i → x j=y j) → x=y) :
    Fintype.card α * a.card ≤ Fintype.card (Fin n → α) := by
  let R := {j : Fin n // j ≠ i} → α
  have hc : Fintype.card (Fin n → α) = Fintype.card α * Fintype.card R :=
    (Fintype.card_congr (Equiv.piSplitAt i (fun _ => α))).trans (Fintype.card_prod _ _)
  rw [hc]
  refine Nat.mul_le_mul_left _ ?_
  rw [← card_univ]
  refine card_le_card_of_injOn (fun x : Fin n → α => fun j : {j // j ≠ i} => x j)
    (fun _ _ => mem_univ _) ?_
  exact fun x hx y hy h => pin x hx y hy fun j hj => congrFun h ⟨j,hj⟩

lemma exceptional {q : ℕ} (B : Finset α) (P : α × β → Prop) [DecidablePred P]
    (few : q*B.card ≤ Fintype.card α)
    (bound : ∀ x ∉ B, q*(univ.filter fun y : β => P (x,y)).card ≤ Fintype.card β) :
    q*(univ.filter P).card ≤ 2*Fintype.card (α × β) := by
  have he (x : α) : q*(univ.filter fun y : β => P (x,y)).card ≤
      (if x ∈ B then q * Fintype.card β else 0) + Fintype.card β := by
    by_cases hx : x ∈ B
    · rw [ite_eq_left hx]
      exact le_trans (Nat.mul_le_mul_left _ (card_le_univ _)) (Nat.le_add_right _ _)
    · rw [ite_eq_right hx,zero_add]; exact bound x hx
  rw [fibre_count,mul_sum]
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_id,Nat.cast_id,Fintype.card_prod,← Nat.mul_assoc,mul_comm _ q]
  simp only [filter_mem_eq_inter,univ_inter]
  have := Nat.mul_le_mul_right (Fintype.card β) few
  omega

lemma repeated (P : α → Prop) [DecidablePred P] (n : ℕ) :
    (univ.filter (fun x : Fin n → α => ∀ i, P (x i))).card =
    (univ.filter P).card^n := by
  have h : univ.filter (fun x : Fin n → α => ∀ i, P (x i)) =
      Fintype.piFinset (fun _ => univ.filter P) := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [h,Fintype.card_piFinset]
  simp

lemma pinned {n : ℕ} (P : (Fin n → α) → Prop) [DecidablePred P] (i : Fin n)
    (pin : ∀ x, P x → ∀ y, P y → (∀ j, j ≠ i → x j=y j) → x=y) :
    Fintype.card α * (univ.filter P).card ≤ Fintype.card (Fin n → α) := by
  apply singleton_fibre _ i
  intro x hx y hy
  exact pin _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2

lemma cylinder_pred {n k : ℕ} [Nonempty α] (P : α → Prop) [DecidablePred P]
    (i : Fin n) (h : k*(univ.filter P).card ≤ Fintype.card α) :
    k*(univ.filter (fun x : Fin n → α => P (x i))).card ≤ Fintype.card (Fin n → α) := by
  classical
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α:=α))
  rw [mul_assoc,mul_comm (Fintype.card (Fin n → α))]
  have hc := cylinder (univ.filter P) i
  simp only [mem_filter,mem_univ,true_and] at hc
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h

lemma many_fibres {J : Type} [Fintype J] (P : α × β → Prop) [DecidablePred P]
    (Q : J → α → Prop) [∀ j, DecidablePred (Q j)] {k : ℕ} (split : ∀ s, P s → ∃ j, Q j s.1)
    (le : ∀ j, k*(univ.filter (Q j)).card ≤ Fintype.card α) :
    k * (univ.filter P).card ≤ Fintype.card J * Fintype.card (α × β) := by
  classical
  let bad := fun j => univ.filter (Q j)
  have sub : univ.filter P ⊆ (univ.biUnion bad) ×ˢ (univ : Finset β) := by
    intro s hs
    obtain ⟨j,hj⟩ := split s (mem_filter.mp hs).2
    exact mem_product.mpr ⟨mem_biUnion.mpr
      ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩, mem_univ _⟩
  have count : k * (univ.biUnion bad).card ≤ Fintype.card J * Fintype.card α := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ _ (fun j _ => le j)).trans ?_
    rw [card_univ,smul_eq_mul]
  refine (Nat.mul_le_mul_left _ (card_le_card sub)).trans ?_
  rw [card_product,card_univ,Fintype.card_prod,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ count
end Rademacher
