import ModFrege.Modular
import RankApprox.Window

noncomputable section
/-! Choose each approximation once, after the polynomials below that
gate have been selected. Rank accounts for nested negations, depth only
for disjunctions and modular gates. -/
namespace ModFrege
open RankApprox MvPolynomial Finset Classical
variable {p D t a ℓ : ℕ} [Fact p.Prime] {σ ι V J : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U W : Submodule (ZMod p) V}
  {A : Action σ U D}

def draw (A : Action σ U D) (W : Submodule (ZMod p) V) (t : ℕ)
    [Fintype J] (g : J → Poly p σ) : Fin t → J → ZMod p :=
  if h : ∃ c : Fin t → J → ZMod p, Small W (errors A g (approx g c)) t then
    h.choose else 0

def sub (B : ι → Poly p σ) (s : Finset ι) (j : ↥s) := B j.val
def output (A : Action σ U D) (W : Submodule (ZMod p) V) (t : ℕ)
    (B : ι → Poly p σ) : Gate p σ ι → Poly p σ
 | .input x => X x
 | .extra _ => 0
 | .neg j => 1-B j
 | .dis s => 1-approx (sub B s) (draw A W t (sub B s))
 | .md a s => modPoly a s B

lemma congruent {B C : ι → Poly p σ} {gate : Gate p σ ι}
    (h : ∀ j, gate.child j → B j=C j) : output A W t B gate=output A W t C gate := by
  cases gate with
  | input | extra => rfl
  | neg i => rw [output,output,h i rfl]
  | dis s =>
    have he : sub B s=sub C s := funext fun i => h i.val i.property
    rw [output,output,he]
  | md a s => rw [output,output,modPoly,modPoly,Multiset.map_congr (s:=s) (t:=s) rfl h]
namespace Net
variable (G : Net p σ ι ℓ) (A : Action σ U D) (W : Submodule (ZMod p) V) (t : ℕ)

def pass : ℕ → ι → Poly p σ
 | 0, _ => 0
 | n+1, i => output A W t (pass n) (G.atGate i)

def B (i : ι) := G.pass A W t (G.rank i+1) i
lemma stable (i : ι) {n : ℕ} (h : G.rank i < n) : G.pass A W t n i=G.B A W t i := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [B,pass,pass]
      apply congruent
      intro j hj
      have he := G.before hj
      exact (ih n (by omega) _ (by omega)).trans (ih _ h _ he).symm

theorem formula (i : ι) : G.B A W t i = output A W t (G.B A W t) (G.atGate i) := by
  conv_lhs => rw [B,pass]
  exact congruent fun _ h => G.stable _ _ _ _ (G.before h)
variable {t}
theorem depth_bound (ht : 1 ≤ t) (i : ι) :
    (G.B A W t i).totalDegree ≤ budget p t (G.depth i) := by
  induction i using (measure G.rank).wf.induction with
  | h i ih =>
    rw [G.formula]
    have child (j : ι) (h : (G.atGate i).child j) :=
      ih j (show G.rank j < G.rank i from G.before h)
    cases eq : G.atGate i with
    | extra => rw [output,totalDegree_zero]; exact Nat.zero_le _
    | input x => rw [output,totalDegree_X]; exact budget_one ht _ _
    | neg j =>
      rw [output]
      exact deg_neg ((child _ (by rw [eq]; exact rfl)).trans (budget_mono ht _ (G.lowerNeg eq)))
    | dis s =>
      rw [output]
      have bound (j : ↥s) : (sub (G.B A W t) s j).totalDegree ≤ under p t (G.depth i) :=
        (child j.val (by rw [eq]; exact j.property)).trans
          (budget_under ht _ (G.lowerOr eq _ j.property))
      exact deg_neg ((deg_approx _ bound).trans (grow _ _ _))
    | md a s =>
      rw [output]
      have bound (j : ι) (hj : j ∈ s) :
          (G.B A W t j).totalDegree ≤ under p t (G.depth i) :=
        (child j (by rw [eq]; exact hj)).trans (budget_under ht _ (G.lowerMod eq j hj))
      have le : p-1 ≤ rate p t := Nat.le_mul_of_pos_left _ ht
      exact (deg_mod a bound).trans ((Nat.mul_le_mul_right _ le).trans (grow _ _ _))

theorem bit (i : ι) : Boolean (G.B A W t i) := by
  induction i using (measure G.rank).wf.induction with
  | h i ih =>
    rw [G.formula]
    cases eq : G.atGate i with
    | extra => simp [output,Boolean]
    | input x =>
      intro v hv
      rw [output,eval_X]
      exact bit_iff.mp (hv _)
    | neg j =>
      rw [output]
      have before : G.rank j < G.rank i := G.before (by rw [eq]; exact rfl)
      exact bool_neg (ih j before)
    | dis s =>
      rw [output,approx]
      exact bool_neg (bool_prod (fun _ _ => bool_factor _))
    | md a s => rw [output,modPoly]; exact bool_factor _
end Net

/-! One error subspace for each gate and a single vector for every
proof line. -/
def checkGate (A : Action σ U D) (B : ι → Poly p σ) (i : ι) :
    Gate p σ ι → Submodule (ZMod p) V
 | .dis s => errors A (sub B s) (1-B i)
 | _ => ⊤
namespace Net
variable (G : Net p σ ι ℓ)

def checks (A : Action σ U D) (W : Submodule (ZMod p) V) (t : ℕ) (i : ι) :=
  checkGate A (G.B A W t) i (G.atGate i)

lemma or_deg (A : Action σ U D) (W : Submodule (ZMod p) V) (ht : 1 ≤ t)
    {i s} (eq : G.atGate i=.dis s) (j : ↥s) :
    (sub (G.B A W t) s j).totalDegree ≤ under p t (G.depth i) :=
  (G.depth_bound A W ht _).trans (budget_under ht _ (G.lowerOr eq _ j.property))

lemma or_cost (ht : 1 ≤ t) (i : ι) : rate p t * under p t (G.depth i) ≤ budget p t ℓ :=
  (grow _ _ _).trans (budget_mono ht _ (G.limit i))

lemma local_cost (ht : 1 ≤ t) (i : ι) : under p t (G.depth i) ≤ budget p t ℓ :=
  (under_le ht _ _).trans (budget_mono ht _ (G.limit i))

theorem small (window : Window A (budget p t ℓ) W) (ht : 1 ≤ t)
    (room : 16 * budget p t ℓ ≤ D) (i : ι) :
    Small W (G.checks A W t i) t := by
  have top_small : RankApprox.Small W ⊤ t := by
    unfold RankApprox.Small gap
    rw [inf_top_eq,Nat.sub_self,Nat.mul_zero]
    exact Nat.zero_le _
  rw [checks]
  cases eq : G.atGate i with
  | input | extra | neg | md => exact top_small
  | dis s =>
    rw [checkGate,G.formula A W t i,eq,output,sub_sub_cancel]
    unfold draw
    split
    · next h => exact h.choose_spec
    · next h =>
      apply False.elim
      apply h
      apply window.shrink _ _ _ (G.local_cost ht i) (G.or_deg A W ht eq)
      have he := G.or_cost ht i
      have hb := G.local_cost ht i
      rw [Nat.add_mul]
      unfold rate at he
      omega

def realize (S : State A) (ht : 1 ≤ t)
    (room : 16*budget p t ℓ ≤ D) (ok : ∀ i, S.ξ ∈ G.checks A W t i) :
    Model G S (budget p t ℓ) where
  B := G.B A W t
  positive := budget_one ht _ _
  room := room
  deg i := (G.depth_bound A W ht i).trans (budget_mono ht _ (G.limit i))
  bit := G.bit A W
  atom := by intro i x h; rw [G.formula A W t i,h,output]
  neg := by intro i j h; rw [G.formula A W t i,h,output]
  md := by intro i a s h; rw [G.formula A W t i,h,output]
  actualUpper := by
    intro i s hi j hj
    have h := ok i
    rw [checks,hi,checkGate,errors,Submodule.mem_iInf] at h
    exact LinearMap.mem_ker.mp (h ⟨j,hj⟩)
  actualLeast := by
    intro i s hi x hx h
    rw [G.formula A W t i,hi,output]
    exact kill_approx (fun j => h _ j.property) le_rfl (G.or_deg A W ht hi) ht
      ((Nat.add_le_add_left (G.or_cost ht i) _).trans hx) _
end Net
end ModFrege

/-! A size lower bound for the syntax of Pang (v2, Definition 8.1).
The hypotheses concern only a CNF and a local polynomial action.
There is no regularity or rank requirement on the proof. -/
namespace ModFrege
open RankApprox MvPolynomial Finset Module
variable {p D t ℓ : ℕ} [Fact p.Prime] {σ ι V : Type} [AddCommGroup V]
  [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
  {U : Submodule (ZMod p) V} {F : CNF σ} [Fintype ι]

theorem lower (A : Action σ U D) (nonzero : U ≠ ⊥)
    (dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U) (sat : Satisfies A F) (width : Width F 3)
    (ht : 1 ≤ t) (room : 16 * budget p t ℓ ≤ D) {G : Net p σ ι ℓ} (refute : Refutation G F) :
    4^t ≤ 2*3^t*Fintype.card ι := by
  by_contra! fail
  obtain ⟨W,hw⟩ := window_exists A (budget p t ℓ) nonzero dim
  obtain ⟨v,hv,hne,valid⟩ := common W hw.ne univ (G.checks A W t)
    (fun i _ => G.small hw ht room i) (by rw [card_univ]; exact fail)
  let S : State A := ⟨v,hw.sub hv,hne⟩
  let M := G.realize (W:=W) S ht room (fun i => valid i (mem_univ _))
  exact M.sound sat width refute

lemma compare (r : ℕ) : 2*3^(3*(r+1))*2^r < 4^(3*(r+1)) := by
  calc
    _ = (2*3^3)^(r+1) := by rw [mul_pow,pow_mul,pow_succ 2,mul_comm (2^r)]; ring
    _ < (4^3)^(r+1) := Nat.pow_lt_pow_left (by decide) (by omega)
    _ = _ := (pow_mul _ _ _).symm

theorem exponential (A : Action σ U D) (nonzero : U ≠ ⊥)
    (dim : finrank (ZMod p) V ≤ 2 * finrank (ZMod p) U)
    (sat : Satisfies A F) (width : Width F 3) {r : ℕ} (room : 16*(3*(r+1)*(p-1))^ℓ ≤ D)
    {G : Net p σ ι ℓ} (refute : Refutation G F) :
    2^r < Fintype.card ι := by
  have h := lower (t:=3*(r+1)) A nonzero dim sat width (by omega) room refute
  by_contra! lo
  exact (not_lt_of_ge (h.trans (Nat.mul_le_mul_left _ lo))) (compare r)
end ModFrege
