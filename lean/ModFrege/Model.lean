import ModFrege.State

noncomputable section
/-! Local semantics at one nonzero vector. A disjunction has both the
upper-bound and the least-upper-bound properties for low-degree tests. -/
namespace ModFrege
open RankApprox MvPolynomial Classical Finset
variable {p D d ℓ : ℕ} [Fact p.Prime] {σ ι V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}
  {A : Action σ U D} {S : State A} {G : Net p σ ι ℓ}

structure Model (G : Net p σ ι ℓ) (S : State A) (d : ℕ) where
  B : ι → Poly p σ
  positive : 1 ≤ d
  room : 16*d ≤ D
  deg : ∀ i, (B i).totalDegree ≤ d
  bit : ∀ i, Boolean (B i)
  atom : ∀ {i x}, G.atGate i=.input x → B i=X x
  neg : ∀ {i j}, G.atGate i=.neg j → B i=1-B j
  md : ∀ {i a s}, G.atGate i=.md a s → B i=modPoly a s B
  actualUpper : ∀ {i s}, G.atGate i=.dis s → ∀ j ∈ s, Kill S ((1-B i)*B j)
  actualLeast : ∀ {i s}, G.atGate i=.dis s → ∀ x : Poly p σ, x.totalDegree+d ≤ D →
    (∀ j ∈ s, Kill S (x*B j)) → Kill S (x*B i)

def either (x y : Poly p σ) := 1-(1-x)*(1-y)
namespace Model
variable (M : Model G S d) {s t : Finset ι} {i j k a b : ι}
def Holds (i : ι) := Kill S (1-M.B i)
theorem deg_not (i : ι) : (1-M.B i).totalDegree ≤ d := deg_neg (M.deg _)
lemma upper (h : G.dis i s) (j : ι) (hj : j ∈ s) : Kill S ((1-M.B i)*M.B j) := by
  rcases h with h|rfl
  · exact M.actualUpper h _ hj
  rw [mem_singleton.mp hj]
  apply Kill.cube ((deg_mul (M.deg_not i) (M.deg i)).trans (by have := M.room; omega))
  intro v hv
  rcases M.bit i v hv with e|e <;> simp [e]

lemma least (h : G.dis i s) (x : Poly p σ) (fit : x.totalDegree+d ≤ D)
    (hx : ∀ j ∈ s, Kill S (x*M.B j)) : Kill S (x*M.B i) := by
  rcases h with h|rfl
  · exact M.actualLeast h x fit hx
  · exact hx _ (mem_singleton_self _)

theorem flatten {x : Poly p σ} (hx : x.totalDegree ≤ d)
    (ha : Kill S (x*M.B i)) (orGate : G.dis i s) (hj : j ∈ s) :
    Kill S (x*M.B j) := by
  have room := M.room
  have hp := ha.right (M.B j) ((Nat.add_le_add (deg_mul hx (M.deg _))
    (M.deg _)).trans (by omega))
  have hq := (M.upper orGate j hj).left x
    ((Nat.add_le_add hx (deg_mul (M.deg_not _) (M.deg _))).trans (by omega))
  have he := hp.add hq
  rwa [← mul_assoc,← add_mul,← mul_add,add_sub_cancel,mul_one] at he

theorem entail (hi : G.dis i s) (h : M.Holds i) {x : Poly p σ}
    (hx : x.totalDegree+d ≤ D) (hz : ∀ y ∈ s, Kill S (x*M.B y)) : Kill S x :=
  assume_true h (M.deg _) le_rfl hx (M.least hi x hx hz)

theorem weaken (h : M.Holds j) (hi : G.dis i s) (hj : j ∈ s) : M.Holds i :=
  assume_true h (M.deg _) (M.deg_not _) (by have := M.room; omega) (M.upper hi _ hj)

theorem enlarge (h : M.Holds i) (hi : G.dis i s) (hj : G.dis j t) (le : s ⊆ t) : M.Holds j :=
  M.entail hi h ((Nat.add_le_add_right (M.deg_not _) _).trans (by have := M.room; omega))
    fun _ hz => M.upper hj _ (le hz)

theorem merge (h : M.Holds i) (ha : G.dis a s)
    (hi : G.dis i (insert a t)) (hj : G.dis j (s ∪ t)) : M.Holds j := by
  have room := M.room
  have fit : (1-M.B j).totalDegree+d ≤ D := by have := M.deg_not j; omega
  refine M.entail hi h fit ?_
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · exact M.least ha _ fit (fun _ hz => M.upper hj _ (mem_union_left _ hz))
  · exact M.upper hj _ (mem_union_right _ hy)

theorem nest (h : M.Holds j) (ha : G.dis a s)
    (hi : G.dis i (insert a t)) (hj : G.dis j (s ∪ t)) : M.Holds i := by
  have room := M.room
  have fit : (1-M.B i).totalDegree+d ≤ D := by have := M.deg_not i; omega
  refine M.entail hj h fit ?_
  intro y hy
  rcases mem_union.mp hy with hy|hy
  · exact M.flatten (M.deg_not i) (M.upper hi a (mem_insert_self _ _)) ha hy
  · exact M.upper hi _ (mem_insert_of_mem hy)

theorem cut (h : M.Holds i) (g : M.Holds j) (hab : G.atGate b=.neg a)
    (hi : G.dis i (insert a s)) (hj : G.dis j (insert b t))
    (hk : G.dis k (s ∪ t)) : M.Holds k := by
  let x := 1-M.B k
  have hx : x.totalDegree ≤ d := M.deg_not k
  have room := M.room
  have choice (u : ι) (w : x.totalDegree ≤ d) :
      Kill S (x*(1-M.B u)*M.B u) := by
    apply Kill.cube ((deg_mul (deg_mul w (M.deg_not _)) (M.deg _)).trans (by omega))
    intro v hv
    rcases M.bit u v hv with h|h <;> simp [h]
  have side (u y : ι) (z : Kill S (x*M.B y)) : Kill S (x*(1-M.B u)*M.B y) := by
    rw [mul_right_comm]
    exact z.right _ ((Nat.add_le_add (deg_mul hx (M.deg _)) (M.deg_not _)).trans (by omega))
  have left : Kill S (x*(1-M.B a)) := by
    refine M.entail hi h
      ((Nat.add_le_add_right (deg_mul hx (M.deg_not _)) _).trans (by omega)) ?_
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact choice _ hx
    · exact side _ _ (M.upper hk _ (mem_union_left _ hy))
  have right : Kill S (x*(1-M.B b)) := by
    refine M.entail hj g
      ((Nat.add_le_add_right (deg_mul hx (M.deg_not _)) _).trans (by omega)) ?_
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact choice _ hx
    · exact side _ _ (M.upper hk _ (mem_union_right _ hy))
  rw [M.neg hab,sub_sub_cancel] at right
  exact right.via left
end Model

/-! Exact treatment of short disjunctions and initial clauses. An initial
clause may already be weakened, and no hypothesis about the ambient
space outside the designated subspace is used. -/
def Satisfies (A : Action σ U D) (F : CNF σ) := ∀ s ∈ F, ∀ ξ ∈ U, A.ev (violation p s) ξ=0
namespace Model
variable (M : Model G S d) {i j k u : ι} {s : Finset ι}

theorem binary (h : G.dis i {j,k}) : Kill S (M.B i-either (M.B j) (M.B k)) := by
  let b := M.B i
  let x := M.B j
  let y := M.B k
  let z := (1-x)*(1-y)
  have hz : z.totalDegree ≤ d+d := deg_mul (M.deg_not _) (M.deg_not _)
  have room := M.room
  have h₁ : Kill S (z*b) := by
    refine M.least h _ (by omega) ?_
    intro t ht
    apply Kill.cube ((deg_mul hz (M.deg _)).trans (by omega))
    intro v hv
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rcases M.bit t v hv with e|e <;> simp [z,x,e]
    · rw [mem_singleton.mp ht]
      rcases M.bit k v hv with e|e <;> simp [z,y,e]
  have h₂ : Kill S ((1-b)*(1-z)) := by
    have ha : Kill S ((1-b)*x) := M.upper h _ (mem_insert_self _ _)
    have hb : Kill S ((1-b)*y) := M.upper h _ (mem_insert_of_mem (mem_singleton_self _))
    have hc := ha.right y
      ((Nat.add_le_add (deg_mul (M.deg_not i) (M.deg j)) (M.deg k)).trans (by omega))
    rw [show (1-b)*(1-z)=(1-b)*x+(1-b)*y-(1-b)*x*y by unfold z; ring]
    exact (ha.add hb).sub hc
  rw [show M.B i-either (M.B j) (M.B k) = z*b-(1-b)*(1-z) by
    unfold z b x y either; ring]
  exact h₁.sub h₂

theorem em (hn : G.atGate j=.neg i) (h : G.dis k {i,j}) : M.Holds k := by
  have hi := M.upper h i (mem_insert_self _ _)
  have hj := M.upper h j (mem_insert_of_mem (mem_singleton_self _))
  rw [M.neg hn] at hj
  exact hi.via hj

lemma literal {l : Lit σ} (h : G.matchLit i l) : M.B i=litVal p l := by
  unfold Net.matchLit at h
  rw [litVal]
  split at h
  · next hl => rw [ite_eq_left hl,M.atom h]
  · next hl =>
    obtain ⟨j,hn,hi⟩ := h
    rw [ite_eq_right hl,M.neg hn,M.atom hi]

theorem input {C : Finset (Lit σ)} (eq : ∀ ξ ∈ U, A.ev (violation p C) ξ=0)
    (width : C.card ≤ 3) (h : G.dis i s)
    (contains : ∀ l ∈ C, ∃ j ∈ s, G.matchLit j l) : M.Holds i := by
  have room := M.room
  have pos := M.positive
  have h₁ (l : Lit σ) : (litVal p l).totalDegree ≤ 1 := by
    unfold litVal
    split
    · exact (totalDegree_X _).le
    · exact deg_neg (totalDegree_X _).le
  have h₂ : (violation p C).totalDegree ≤ 3 :=
    (deg_prod (s:=C) (f:=fun l => 1-litVal p l) (fun l _ => deg_neg (h₁ l))).trans (by omega)
  have hv : Kill S (violation p C) := eq _ S.mem
  apply Kill.via (hv.left (1-M.B i) (by have := M.deg_not i; omega))
  refine kill_product ?_ (M.deg_not i) (fun l _ => h₁ l) (by omega)
  intro l hl
  obtain ⟨j,hj,hm⟩ := contains l hl
  rw [← M.literal hm]
  exact M.upper h _ hj

theorem empty (h : G.dis i ∅) (held : M.Holds i) : False := by
  have fit : (1 : Poly p σ).totalDegree+d ≤ D := by
    rw [totalDegree_one]; have := M.room; omega
  exact (M.entail h held fit (by simp)).one
end Model
end ModFrege
