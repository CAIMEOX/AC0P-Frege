import Mathlib.Algebra.Field.ZMod
import PhaseCheck.Fourier

noncomputable section
/-! The resulting local action works over any prime field with a finite
field extension admitting the chosen additive character. -/
namespace PhaseCheck.Stable
open Finset Module MvPolynomial
open scoped Classical
variable {V E Z K : Type} [Field K] [Fintype V] [Fintype E] [Field Z] [Fintype Z]
  [DecidableEq E] [DecidableEq Z] {D : ℕ}
  (s : Stable V E Z D) (φ : Phase Z K)

lemma read_mul {d l : ℕ} (hl : d+l ≤ D) {f g : Space E Z K}
    (hf : f ∈ φ.band E d) (hg : g ∈ φ.band E l) {v : Space E Z K} (hv : v ∈ s.U K) :
    s.read φ (f*g) v = s.read φ f (s.read φ g v) := by
  unfold Phase.band at hf hg
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,rfl⟩ := hz
    induction hg using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b,hb,rfl⟩ := hw
      rw [φ.wave_mul,read_wave,read_wave,read_wave]
      exact s.shift_mul φ a b ((Nat.add_le_add ha hb).trans hl) _ hv
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hx,hy]
    | smul c x _ hx =>
      rw [mul_smul_comm,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,hx]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy]
  | smul c x _ hx =>
    rw [smul_mul_assoc,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,hx]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def action : RankApprox.Action (E × Z) ((s.U K).restrictScalars (ZMod p)) D where
  ev := (LinearMap.restrictScalarsₗ (ZMod p) K (Space E Z K) (Space E Z K) (ZMod p)).comp
    (((s.read φ).restrictScalars (ZMod p)).comp (probe E Z (ZMod p) K).toLinearMap)
  one := by
    change (s.read φ (probe E Z (ZMod p) K 1)).restrictScalars (ZMod p) = _
    rw [map_one,s.read_one]
    rfl
  mul := by
    intro a b hab v hv
    change s.read φ (probe E Z (ZMod p) K (a*b)) v =
      s.read φ (probe E Z (ZMod p) K a) (s.read φ (probe E Z (ZMod p) K b) v)
    rw [map_mul]
    exact s.read_mul φ hab (probe_mem φ a) (probe_mem φ b) hv
  cube := by
    intro a _ ha v _
    change s.read φ (probe E Z (ZMod p) K a) v = 0
    have he : probe E Z (ZMod p) K a = 0 := by
      funext x
      rw [probe_eval,ha _ (fun i => bit_bool _ i x),map_zero]
      rfl
    rw [he,map_zero]; rfl

theorem dimension (K : Type) [Field K] [Algebra (ZMod p) K] :
    finrank (ZMod p) (Space E Z K) ≤
      2 * finrank (ZMod p) ((s.U K).restrictScalars (ZMod p)) := by
  change finrank (ZMod p) (Space E Z K) ≤ 2 * finrank (ZMod p) (s.U K)
  rw [← finrank_mul_finrank (ZMod p) K (Space E Z K),
    ← finrank_mul_finrank (ZMod p) K (s.U K),
    mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (s.dim K)

lemma action_zero (a : MvPolynomial (E × Z) (ZMod p))
    (ha : ∀ x : E → Z, eval (fun i => bit (ZMod p) i x) a=0) :
    (s.action φ p).ev a = 0 := by
  have he : probe E Z (ZMod p) K a = 0 := by
    funext x
    rw [probe_eval,ha,map_zero]; rfl
  change (s.read φ (probe E Z (ZMod p) K a)).restrictScalars (ZMod p) = _
  rw [he,map_zero]; rfl
end PhaseCheck.Stable

/-! Averaging all characters of one local flow equation gives its
satisfaction indicator. Its image is exactly the identity operator. -/
namespace PhaseCheck
open Module Finset MvPolynomial
open scoped Classical
variable {V E Z K : Type} [Field K] [Fintype V] [Fintype E] [Field Z] [Fintype Z]
  [DecidableEq Z] {D : ℕ}

omit [Fintype Z] in
theorem wt_smul (t : Z) (a : E → Z) : wt (t • a) ≤ wt a := by
  exact hammingNorm_smul_le_hammingNorm (k := t) (x := a)

def level (a : E → Z) (b : Z) : Space E Z K := fun x => if dot a x = b then 1 else 0
namespace Phase
variable (φ : Phase Z K)

lemma level_sum (a : E → Z) (b : Z) :
    level a b = ((Fintype.card Z : K)⁻¹ •
        ∑ t : Z, φ.val (-(t*b)) • φ.wave (t • a)) := by
  funext x
  exact φ.pointwise a b x

lemma level_mem (a : E → Z) (b : Z) : level a b ∈ φ.band E (wt a) := by
  rw [φ.level_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro t _
  exact Submodule.smul_mem _ _ (φ.wave_mem (wt_smul t a))
end Phase
namespace Stable
variable [DecidableEq E]
variable (s : Stable V E Z D) (φ : Phase Z K)

lemma level_identity (u : V → Z) (hu : 2*wt u < Fintype.card V) :
    s.read φ (level (s.grad u) (s.charge u)) = 1 := by
  rw [φ.level_sum,map_smul,map_sum]
  have ht (t : Z) : s.read φ (φ.val (-(t*s.charge u)) • φ.wave (t • s.grad u)) =
      (1 : Module.End K (Space E Z K)) := by
    have h : 2*wt (t • u) < Fintype.card V := by have := wt_smul t u; omega
    rw [map_smul,read_wave,← map_smul,s.shift_grad φ _ h,map_smul,smul_eq_mul,
        smul_smul,← φ.add,neg_add_cancel,φ.zero,one_smul]
  simp_rw [ht]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul K,smul_smul,inv_mul_cancel₀ φ.unit,one_smul]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

lemma row_zero (u : V → Z) (hu : 2*wt u < Fintype.card V)
    (a : MvPolynomial (E × Z) (ZMod p)) (hd : a.totalDegree + wt (s.grad u) ≤ D)
    (ha : ∀ x : E → Z, dot (s.grad u) x=s.charge u →
      eval (fun i => bit (ZMod p) i x) a=0)
    (v : Space E Z K) (hv : v ∈ (s.U K).restrictScalars (ZMod p)) :
    (s.action φ p).ev a v = 0 := by
  have hz : probe E Z (ZMod p) K a * level (s.grad u) (s.charge u) = 0 := by
    funext x
    simp only [Pi.mul_apply,level,Pi.zero_apply,probe_eval]
    split
    · next h => rw [ha x h,map_zero,zero_mul]
    · exact mul_zero _
  have h := s.read_mul φ hd (probe_mem φ a) (φ.level_mem _ (s.charge u)) hv
  change s.read φ (probe E Z (ZMod p) K a) v = 0
  rw [hz,map_zero,s.level_identity φ _ hu] at h
  exact h.symm
variable [DecidableEq V]

theorem seed (i : V) (a : MvPolynomial (E × Z) (ZMod p))
    (hd : a.totalDegree + wt (s.grad (axis i 1)) ≤ D)
    (ha : ∀ x : E → Z, dot (s.grad (axis i 1)) x=s.charge (axis i 1) →
      eval (fun j => bit (ZMod p) j x) a=0)
    (v : Space E Z K) (hv : v ∈ (s.U K).restrictScalars (ZMod p)) :
    (s.action φ p).ev a v = 0 :=
  s.row_zero φ p _ (by have := s.size; have := wt_axis i (1:Z); omega) a hd ha v hv
end Stable
end PhaseCheck
