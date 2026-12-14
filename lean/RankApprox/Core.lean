import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
/-! A globally linear evaluator, with its multiplicative and Boolean
laws required only on the designated vectors and only up to the budget. -/
namespace RankApprox
open MvPolynomial
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

structure Action (σ : Type) (U : Submodule (ZMod p) V) (D : ℕ) where
  ev : MvPolynomial σ (ZMod p) →ₗ[ZMod p] Module.End (ZMod p) V
  one : ev 1 = 1
  mul : ∀ a b, totalDegree a + totalDegree b ≤ D →
    ∀ v ∈ U, ev (a*b) v = ev a (ev b v)
  cube : ∀ a, totalDegree a ≤ D →
    (∀ x : σ → ZMod p, (∀ i, x i * x i = x i) → MvPolynomial.eval x a = 0) →
    ∀ v ∈ U, ev a v = 0
end RankApprox

/-! The rank bound and a common domain chosen independently of the
families being approximated. The members of a family need not be Boolean. -/
namespace RankApprox
open MvPolynomial Module
variable {p : ℕ} [Fact p.Prime] {σ J : Type} {V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V} {D t : ℕ}

def mix [Fintype J] (g : J → MvPolynomial σ (ZMod p)) (c : J → ZMod p) := ∑ j, C (c j) * g j
def approx [Fintype J] (g : J → MvPolynomial σ (ZMod p)) (c : Fin t → J → ZMod p) :=
  ∏ i, (1 - (mix g (c i))^(p-1))

def errors (X : Action σ U D) (g : J → MvPolynomial σ (ZMod p))
    (P : MvPolynomial σ (ZMod p)) : Submodule (ZMod p) V :=
  ⨅ j, LinearMap.ker (X.ev (P * g j))

def gap (W B : Submodule (ZMod p) V) : ℕ :=
  finrank (ZMod p) W - finrank (ZMod p) (W ⊓ B : Submodule (ZMod p) V)

def Small (W B : Submodule (ZMod p) V) (t : ℕ) : Prop :=
  4^t * gap W B ≤ 2 * 3^t * finrank (ZMod p) W

structure Window (X : Action σ U D) (Δ : ℕ) (W : Submodule (ZMod p) V) : Prop where
  sub : W ≤ U
  ne : W ≠ ⊥
  shrink : ∀ {J : Type} [Fintype J] (g : J → MvPolynomial σ (ZMod p)) (a t : ℕ),
    a ≤ Δ → (∀ j, totalDegree (g j) ≤ a) → (t*(p-1)+3)*a+Δ ≤ D →
      ∃ c : Fin t → J → ZMod p, Small W (errors X g (approx g c)) t
end RankApprox
