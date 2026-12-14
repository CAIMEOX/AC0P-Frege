import GUEWindow.Probability
import GUEModel.Law
import ModFrege.Result
import GUEBarrier.Main

noncomputable section
/-! Interface between the integrated identities, the rounded potential,
and the discrete proof system. -/
namespace GUEWindow
open PhaseCheck ModFrege MeasureTheory ProbabilityTheory GUEModel
variable {b L p q : ℕ}

abbrev large := (10^60 : ℕ)^100
lemma big_level (h : large ≤ b) : 10^60 ≤ level b :=
  Nat.le_findGreatest (P:=fun L => L^100 ≤ b)
    ((Nat.le_self_pow (by decide : 100 ≠ 0) _).trans h) h

lemma large_dim (h : large ≤ b) : 2 ≤ b := by
  have h₀ : 2 ≤ (10^60:ℕ) := by norm_num
  exact (h₀.trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)).trans h

theorem of_tests {Z : Type} [Field Z] [Fintype Z] (r : Roots Z)
    (hl : 10^60 ≤ L) (hlo : L^100 ≤ b) (hhi : b<(L+1)^100)
    (e : Tests b (epsilon L^2)) : Sampling.Law b L r :=
  GUEModel.law r hl hlo hhi (regular_probability hl hlo hhi e)

theorem from_estimates [Fact p.Prime] [Fact q.Prime] (diff : p≠q) (few : q≤3)
    (hb : large ≤ b) (e : Tests b (epsilon (level b)^2)) :
    Bound p q (large_dim hb) := by
  have hs : (10^16:ℕ)^100 ≤ b :=
    (Nat.pow_le_pow_left (by norm_num : (10:ℕ)^16 ≤ 10^60) 100).trans hb
  exact probability_input diff few hs (of_tests _ (big_level hb) (level_low b)
    (level_high b) e) (large_dim hb)

/-! Unconditional quantitative size lower bounds for syntactic modular
Frege on a single explicit width-three CNF family for each prime. -/
open GUEBarrier

theorem centered (hb : 0<b) (a : ℝ) : Tests b (a^2) :=
  ⟨h_zero hb one_pos le_rfl, j_zero hb one_pos, h_zero hb (scale_pos hb) le_rfl,
    h_zero hb (scale_pos hb) (sq_nonneg a)⟩

theorem good_spectrum (hl : 10^60 ≤ L) (hlo : L^100 ≤ b) (hhi : b<(L+1)^100) :
    (ProbabilityTheory.stdGaussian (Space b)).real {x | ¬ Regular x (gap L)} ≤ 1/32 :=
  regular_probability hl hlo hhi (centered (Nat.lt_of_lt_of_le
    (pow_pos (by omega : 0<L) 100) hlo) _)

theorem invariant_law {Z : Type} [Field Z] [Fintype Z] (r : Roots Z)
    (hb : large ≤ b) : Sampling.Law b (level b) r :=
  GUEModel.law r (big_level hb) (level_low b) (level_high b)
    (good_spectrum (big_level hb) (level_low b) (level_high b))

theorem modular [Fact p.Prime] [Fact q.Prime] (diff : p≠q) (few : q≤3)
    (hb : large ≤ b) : Bound p q (large_dim hb) :=
  from_estimates diff few hb (centered (Nat.zero_lt_of_lt (large_dim hb)) _)

/-- Width at most three, at most 32N clauses, unsatisfiable, and every
refutation with S gates at depth d has b < (48 (p-1) (log₂ S+2))^(100d).
The choices of the charge and graph only use b and q. -/
theorem for_every_prime (p : ℕ) [Fact p.Prime] :
    ∃ q : ℕ, ∃ hq : q.Prime, q≠p ∧ q≤3 ∧
      ∀ b : ℕ, ∀ hb : large ≤ b, @Bound p q ⟨hq⟩ b (large_dim hb) := by
  by_cases h : p=2
  · subst p
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact ⟨3,by decide,by decide,by decide,fun _ => modular (p := 2) (q := 3) (by decide) (by decide)⟩
  · let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact ⟨2,by decide,Ne.symm h,by decide, fun _ => modular (p := p) (q := 2) h (by decide)⟩

/-! Sizes measured by distinct gates across a whole refutation. -/
open ModFrege.Ports Filter
variable {d r : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem exponential (diff : p≠q) (few : q≤3) (large_b : large ≤ b)
    (hd : 1≤d) (room : (48*(p-1)*(r+2))^(d*100) ≤ b)
    {ι : Type} [Fintype ι] {G : Net p (Edge b × ZMod q) ι d}
    (refute : Refutation G (formula (ZMod q) (large_dim large_b))) :
    2^r < Fintype.card ι := by
  by_contra! h
  have bad := (modular diff few large_b).proof hd h refute
  rw [Nat.log2_two_pow] at bad
  exact (not_lt.mpr room) bad

lemma poly_exp (M t : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (M*n)^t ≤ 2^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt t (by norm_num : (1:ℝ)<2)).const_mul
    ((M:ℝ)^t)
  rw [mul_zero] at h
  have hh := (h.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  obtain ⟨n₀,hn⟩ := hh
  refine ⟨n₀,fun n hₙ => ?_⟩
  have ht : (M:ℝ)^t*((n:ℝ)^t / 2^n) < 1 := hn n hₙ
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,←mul_pow] at ht
  exact_mod_cast ht.le

lemma upper_cost (q : ℕ) [Fact q.Prime] (hb : 2≤b) (few : q≤3) (c k : ℕ) :
    c * (Fintype.card (Edge b × ZMod q) + 2)^k ≤
      2^(c+k*(2*b.log2+5)) := by
  have h₀ := (order hb few).2
  have he : Fintype.card (Edge b × ZMod q) + 2 ≤ 2^(2*b.log2+5) := by
    have h : b < 2^(b.log2+1) := Nat.lt_log2_self
    have ge : b^2 ≤ (2^(b.log2+1))^2 := Nat.pow_le_pow_left h.le 2
    rw [show 2*b.log2+5=(b.log2+1)*2+3 by omega,pow_add,pow_mul]
    nlinarith
  rw [pow_add, Nat.mul_comm k, pow_mul]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self (n:=c)).le (Nat.pow_le_pow_left he k)

/-- On the same explicit family, each fixed depth and each polynomial
budget fail eventually. Neither the family nor the modulus varies with
the polynomial. -/
theorem superpoly (diff : p≠q) (few : q≤3) (hd : 1≤d) (c k : ℕ) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ hb : 2 ≤ b,
      ∀ {ι : Type} [Fintype ι] {G : Net p (Edge b × ZMod q) ι d},
        Refutation G (formula (ZMod q) hb) →
           c * (Fintype.card (Edge b × ZMod q)+2)^k < Fintype.card ι := by
  let M := 48*(p-1)*(c+7*k+2)
  obtain ⟨n₀,hn⟩ := poly_exp M (d*100)
  refine ⟨max 2 (max large (2^n₀)),le_max_left _ _,?_⟩
  intro b h hb ι _ G hr
  have h₁ := (le_max_left large (2^n₀)).trans ((le_max_right 2 _).trans h)
  have h₂ := (le_max_right large (2^n₀)).trans ((le_max_right 2 _).trans h)
  have ho : n₀ ≤ b.log2 := by
    rw [←Nat.log2_two_pow (n:=n₀),Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right h₂
  have he : 1 ≤ b.log2 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right (b:=2) hb).trans' (by decide)
  refine (upper_cost q hb few c k).trans_lt (exponential diff few h₁ hd ?_ hr)
  refine le_trans (Nat.pow_le_pow_left ?_ _) ((hn b.log2 ho).trans
    (Nat.log2_self_le (by omega)))
  unfold M
  rw [mul_assoc (48*(p-1)) (c+7*k+2)]
  apply Nat.mul_le_mul_left
  nlinarith
end GUEWindow
