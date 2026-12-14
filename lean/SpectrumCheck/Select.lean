import Mathlib.Tactic.FieldSimp
import SpectrumCheck.Optimize

noncomputable section
/-! Coordinatewise rotations preserve the objective, including each
deleted submatrix. A rooted choice of gauge removes orbit ambiguity. -/
namespace SpectrumCheck
open Finset Classical
open scoped ComplexConjugate
variable {I Z : Type} [AddCommGroup Z] {ζ : Z → ℂ}

def rotate (ζ : Z → ℂ) (r : I → Z) (w : Vec I) : Vec I :=
  fun i => ζ (r i) * w i

structure Phase (ζ : Z → ℂ) : Prop where
  add : ∀ a b, ζ (a+b)=ζ a * ζ b
  unit : ∀ a, ‖ζ a‖=1
namespace Phase
variable (h : Phase ζ)
include h

lemma nz (a : Z) : ζ a ≠ 0 := norm_ne_zero_iff.mp ((h.unit a).trans_ne one_ne_zero)
lemma zero : ζ 0=1 := by
  apply mul_left_cancel₀ (h.nz 0)
  rw [← h.add,add_zero,mul_one]

lemma inv (a : Z) : ζ a * ζ (-a)=1 := by rw [← h.add,add_neg_cancel,h.zero]

lemma norm (a : Z) : ζ a * conj (ζ a)=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit,one_pow,Complex.ofReal_one]

lemma undo (r : I → Z) (w : Vec I) : rotate ζ r (rotate ζ (-r) w)=w := by
  funext i
  simp only [rotate,Pi.neg_apply,← mul_assoc,h.inv,one_mul]
variable [Fintype I]

lemma size (r : I → Z) (w : Vec I) : mass (rotate ζ r w)=mass w := by
  simp only [mass,rotate,norm_mul,h.unit,one_mul]

lemma energy_eq (A : Arr I ℂ) (x : Arr I Z) (r : I → Z) (w : Vec I) :
    energy (matrix A ζ (shift x r)) (rotate ζ r w) = energy (matrix A ζ x) w := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [matrix,shift,rotate,map_mul,sub_eq_add_neg,h.add]
  apply congrArg Complex.re
  calc
    _ = (ζ (r i)*conj (ζ (r i))) * (ζ (r j)*ζ (-(r j))) *
        (conj (w i)*(A (i,j)*ζ (x (i,j)))*w j) := by ring
    _ = _ := by rw [h.norm,h.inv,one_mul,one_mul]

lemma robust_eq (A : Arr I ℂ) (x : Arr I Z) (r : I → Z) (w : Vec I) (S : Finset I) :
    energy (matrix A ζ (shift x r)) (trim S (rotate ζ r w)) =
      energy (matrix A ζ x) (trim S w) := by
  have eq : trim S (rotate ζ r w)=rotate ζ r (trim S w) := by
    funext i
    by_cases hi : i∈S <;> simp [rotate,trim,hi]
  rw [eq,h.energy_eq]

lemma rotates_best {A : Arr I ℂ} {x : Arr I Z} {w : Vec I} {L : ℕ}
    (hw : Best (matrix A ζ x) L w) (r : I → Z) :
    Best (matrix A ζ (shift x r)) L (rotate ζ r w) := by
  refine ⟨(h.size r w).trans hw.unit,?_⟩
  intro y hy k hk J hj
  rw [h.robust_eq]
  refine hw.best (rotate ζ (-r) y) ((h.size _ _).trans hy) k ?_ J hj
  intro S hs
  rw [← h.robust_eq A x r,h.undo]
  exact hk S hs
end Phase

def offset (o : I) (x : Arr I Z) : I → Z := fun i => x (i,o)
def normal (o : I) (x : Arr I Z) := shift x (-offset o x)
lemma normal_shift (o : I) (x : Arr I Z) (r : I → Z) : normal o (shift x r)=normal o x := by
  funext e
  simp only [normal,offset,shift,Pi.neg_apply]
  abel

lemma restore (o : I) (x : Arr I Z) : shift (normal o x) (offset o x)=x := by
  funext e
  simp only [normal,offset,shift,Pi.neg_apply]
  abel

/-! A common, everywhere equivariant choice, made before any particular
good array or set of perturbed rows is specified. -/
variable [Fintype I]

theorem choose_lines (o : I) (A : Arr I ℂ) (ζ : Z → ℂ) (z : Phase ζ) (L : ℕ) :
    ∃ w : Arr I Z → Vec I, Lines ζ w ∧ ∀ x, Best (matrix A ζ x) L (w x) := by
  choose raw hraw using fun x : Arr I Z => best_exists o (matrix A ζ x) L
  let w := fun x => rotate ζ (offset o x) (raw (normal o x))
  have hw (x) : Best (matrix A ζ x) L (w x) := by
    have hb := z.rotates_best (hraw (normal o x)) (offset o x)
    rw [restore] at hb
    exact hb
  refine ⟨w,⟨fun x => (hw _).unit,?_⟩,hw⟩
  intro x r
  refine ⟨ζ (-(r o)),z.unit _,?_⟩
  intro i
  dsimp only [w,rotate]
  rw [normal_shift]
  simp only [offset,shift,sub_eq_add_neg,z.add]
  ring

omit [Fintype I] [AddCommGroup Z] in
lemma same_matrix (A : Arr I ℂ) (ζ : Z → ℂ) {L : ℕ} {x y : Arr I Z}
    (hs : agrees L x y) : agrees L (matrix A ζ x) (matrix A ζ y) := by
  obtain ⟨S,hS,he⟩ := hs
  exact ⟨S,hS,fun i hi j hj => by simp only [matrix,he i hi j hj]⟩

theorem select (o : I) (A : Arr I ℂ) (ζ : Z → ℂ)
    (zadd : ∀ a b, ζ (a+b)=ζ a * ζ b) (zone : ∀ a, ‖ζ a‖=1) (L : ℕ) :
    ∃ w : Arr I Z → Vec I, Lines ζ w ∧
      ∀ h h' v l g m R, Good (matrix A ζ h) v l g m → agrees L h h' →
        24*(L:ℝ)*m < 1 → (6+4/g)*(24*(L:ℝ)*m) ≤ R → close v (w h') R := by
  obtain ⟨w,hw,hb⟩ := choose_lines o A ζ ⟨zadd,zone⟩ L
  exact ⟨w,hw,fun _ _ _ _ _ _ _ hv hs => robust hv (hb _) (same_matrix A ζ hs)⟩

/-! An all-integer power window for the deterministic estimate. -/
theorem numeric {t : ℕ} {g m : ℝ} (ht : 240 ≤ t) (hg : ((t:ℝ)^78)⁻¹ ≤ g) (hm : m ≤ ((t:ℝ)^99)⁻¹) :
    24*(t:ℝ)*m < 1 ∧ (6+4/g)*(24*(t:ℝ)*m) ≤ ((t:ℝ)^19)⁻¹ := by
  have ht' : 240 ≤ (t:ℝ) := by exact_mod_cast ht
  have pos : 0 < (t:ℝ) := by linarith
  have hgl : 0 < g := lt_of_lt_of_le (by positivity) hg
  have hs : 24*(t:ℝ)*m ≤ 24 * ((t:ℝ)^98)⁻¹ := by
    calc
      _ ≤ 24*(t:ℝ)*((t:ℝ)^99)⁻¹ := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by field_simp
  have hpow (k : ℕ) (hk : 0 < k) : (240:ℝ) ≤ (t:ℝ)^k :=
    ht'.trans (le_self_pow₀ (by linarith) (by omega))
  have hg' : 6 + 4/g ≤ 10 * (t:ℝ)^78 := by
    have hc : 4/g ≤ 4 * (t:ℝ)^78 := by
      rw [div_eq_mul_inv]
      have he := inv_anti₀ (show 0 < ((t:ℝ)^78)⁻¹ by positivity) hg
      rw [inv_inv] at he
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    linarith [hpow 78 (by decide)]
  constructor
  · refine hs.trans_lt ?_
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith [hpow 98 (by decide)]
  · refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 6+4/g)).trans ?_
    refine (mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ 24*((t:ℝ)^98)⁻¹)).trans ?_
    field_simp
    linarith
end SpectrumCheck
