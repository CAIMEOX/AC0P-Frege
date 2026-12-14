import ModFrege.Model

noncomputable section
/-! Exact binary connectives inside a fixed template. The cost is its
number of named input occurrences, independent of their own syntax. -/
namespace ModFrege
open RankApprox MvPolynomial Classical Finset
variable {p D d ℓ a b : ℕ} [Fact p.Prime] {σ ι V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}
  {A : Action σ U D} {S : State A} {G : Net p σ ι ℓ}

def equivVal (x y : Poly p σ) := either (1-x) y * either x (1-y)

structure Exact (M : Model G S d) (i : ι) (a : ℕ) (x : Poly p σ) : Prop where
  pos : 1 ≤ a
  degree : x.totalDegree ≤ a*d
  same : Kill S (M.B i - x)
namespace Exact
variable {M : Model G S d} {x y : Poly p σ} {i j u : ι}

theorem leaf (M : Model G S d) (i) : Exact M i 1 (M.B i) :=
  ⟨le_rfl,by rw [one_mul]; exact M.deg _,by rw [sub_self]; exact .zero⟩

theorem neg (hx : Exact M i a x) (h : G.atGate j=.neg i) : Exact M j a (1-x) :=
  ⟨hx.pos,deg_neg hx.degree,by rw [M.neg h]; exact near_neg hx.same⟩

theorem dis (hx : Exact M i a x) (hy : Exact M j b y) (h : G.dis u {i,j})
    (fit : a+b ≤ 16) : Exact M u (a+b) (either x y) := by
  have px := hx.pos
  have py := hy.pos
  have le : a*d + b*d ≤ D := by
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ fit).trans M.room
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_mul]; exact deg_neg (deg_mul (deg_neg hx.degree) (deg_neg hy.degree))
  have a' : (1-M.B i).totalDegree ≤ a*d := (M.deg_not _).trans (Nat.le_mul_of_pos_left _ px)
  have b' : (1-M.B j).totalDegree ≤ b*d := (M.deg_not _).trans (Nat.le_mul_of_pos_left _ py)
  have hh := near_neg (near_mul (near_neg hx.same) (near_neg hy.same)
    a' b' (deg_neg hx.degree) (deg_neg hy.degree) le)
  have hz : Kill S (either (M.B i) (M.B j) - either x y) := hh
  have hg := (M.binary h).add hz
  rwa [sub_add_sub_cancel] at hg

theorem conj (hx : Exact M i a x) (hy : Exact M j b y) (h : G.AndGate i j u)
    (fit : a+b ≤ 16) : Exact M u (a+b) (x*y) := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := h
  have v := ((hx.neg h₁).dis (hy.neg h₂) h₃ fit).neg h₄
  rwa [either,sub_sub_cancel,sub_sub_cancel,sub_sub_cancel] at v

theorem iffGate (hx : Exact M i a x) (hy : Exact M j b y) (h : G.IffGate i j u)
    (fit : a+b+(a+b) ≤ 16) : Exact M u (a+b+(a+b)) (equivVal x y) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ((hx.neg h₁).dis hy h₃ (by omega)).conj
    (hx.dis (hy.neg h₂) h₄ (by omega)) h₅ fit

lemma holds (hx : Exact M i a x) (ha : a ≤ 16)
    (valid : ∀ v : σ → ZMod p, (∀ k, v k*v k=v k) → eval v x=1) : M.Holds i := by
  apply truth_of_near hx.same
  apply Kill.cube ((deg_neg hx.degree).trans ((Nat.mul_le_mul_right _ ha).trans M.room))
  intro v hv
  rw [map_sub,map_one,valid v hv,sub_self]
end Exact
end ModFrege

/-! Exact modular axioms. Both the equivalence and the four-clause
low-depth presentation are admitted. -/
namespace ModFrege.Model
open RankApprox MvPolynomial Classical Finset Matrix
variable {p D d ℓ : ℕ} [Fact p.Prime] {σ ι V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}
  {A : Action σ U D} {S : State A} {G : Net p σ ι ℓ}
  (M : Model G S d) {i j k u X Y Z B R : ι}

theorem mod_zero (h : G.atGate i=.md 0 0) : M.Holds i := by
  have he : M.B i=1 := by
    rw [M.md h,modPoly]
    simp [zero_pow (Nat.ne_of_gt (primePred p))]
  rw [Holds,he,sub_self]
  exact .zero

theorem mod_not {a : ZMod p} (ha : a≠0) (h : G.atGate j=.md a 0)
    (hi : G.atGate i=.neg j) : M.Holds i := by
  apply (Exact.leaf M _).holds (by decide)
  intro v _
  rw [M.neg hi,M.md h,modPoly,map_sub,map_one,map_sub,map_one,map_pow,indicator]
  simp [ha]

lemma shift (h : G.Shift B X Y Z) (v : σ → ZMod p) :
    (eval v (M.B B)=0 → eval v (M.B Y)=eval v (M.B X)) ∧
    (eval v (M.B B)=1 → eval v (M.B Y)=eval v (M.B Z)) := by
  obtain ⟨a,s,hx,hy,hz⟩ := h
  rw [M.md hx,M.md hy,M.md hz]
  simp only [modPoly,Multiset.map_cons,Multiset.sum_cons,map_sub,map_one,map_pow,map_add,eval_C]
  constructor
  · intro e; rw [e,zero_add]
  · intro e; rw [e]; ring

theorem full (hs : G.Shift B X Y Z) (h : G.Full B X Y Z R) : M.Holds R := by
  obtain ⟨_,_,_,_,hn,hx,hz,hr,hi⟩ := h
  have b := Exact.leaf M B
  have ex := (Exact.leaf M X).conj (b.neg hn) hx (by decide)
  have ez := (Exact.leaf M Z).conj b hz (by decide)
  have er := ex.dis ez hr (by decide)
  apply ((Exact.leaf M Y).iffGate er hi (by decide)).holds (by decide)
  intro v hv
  obtain ⟨zero,one⟩ := M.shift hs v
  rcases M.bit B v hv with e|e
  · rcases M.bit X v hv with f|f <;> simp [equivVal,either,e,zero e,f]
  · rcases M.bit Z v hv with f|f <;> simp [equivVal,either,e,one e,f]

lemma ternary (h : G.dis u {i,j,k}) (valid : ∀ v : σ → ZMod p, (∀ r, v r*v r=v r) →
      eval v (M.B i)=1 ∨ eval v (M.B j)=1 ∨ eval v (M.B k)=1) : M.Holds u := by
  let g : Fin 3 → Poly p σ := ![M.B i,M.B j,M.B k]
  let q := ∏ l, (1-g l)
  have dg (l) : (g l).totalDegree ≤ d := by fin_cases l <;> exact M.deg _
  have h₁ : q.totalDegree ≤ 3*d :=
    (deg_prod (s:=univ) (f:=fun l => 1-g l) (fun l _ => deg_neg (dg l))).trans (by simp)
  have room := M.room
  have hq : Kill S q := by
    apply Kill.cube (h₁.trans (by omega))
    intro v hv
    rcases valid v hv with e | e | e <;> simp [q,g,Fin.prod_univ_three,e]
  apply Kill.via (hq.left (1-M.B u) (by have := M.deg_not u; omega))
  refine kill_product (s:=univ) (g:=g) ?_ (M.deg_not _) (fun _ _ => dg _) (by
    rw [card_univ,Fintype.card_fin]; omega)
  intro l _
  fin_cases l
  · exact M.upper h i (by simp)
  · exact M.upper h j (by simp)
  · exact M.upper h k (by simp)

lemma branch {k : ZMod p} (h : G.Branch B X Y k) (v : σ → ZMod p) (e : eval v (M.B B)=k) :
    eval v (M.B Y)=eval v (M.B X) := by
  obtain ⟨a,s,hx,hy⟩ := h
  rw [M.md hx,M.md hy]
  simp only [modPoly,Multiset.map_cons,Multiset.sum_cons,map_sub,map_one,map_pow,map_add,eval_C,e]
  ring

theorem short (h : G.Short B X Y R) : M.Holds R := by
  cases h with
  | a hs hn hr
  | b hs hn hr =>
    apply M.ternary hr
    intro v hv
    rw [M.neg hn,map_sub,map_one]
    rcases M.bit B v hv with e|e
    · rw [M.branch hs v e]
      rcases M.bit X v hv with f|f <;> simp [f]
    · exact .inl e

  | c hs hb hn hr
  | d hs hb hn hr =>
    apply M.ternary hr
    intro v hv
    rw [M.neg hb,map_sub,map_one,M.neg hn,map_sub,map_one]
    rcases M.bit B v hv with e|e
    · simp [e]
    · rw [M.branch hs v e]
      rcases M.bit X v hv with f|f <;> simp [f]

theorem holds {F : CNF σ} (sat : Satisfies A F) (width : Width F 3) (h : Proved G F i) :
    M.Holds i := by
  induction h with
  | input hc hi hl => exact M.input (sat _ hc) (width _ hc) hi hl
  | weaken _ h hi ih => exact M.weaken ih h hi
  | enlarge _ h g le ih => exact M.enlarge ih h g le
  | cut _ _ n a b c ha hb => exact M.cut ha hb n a b c
  | merge _ a b c ih => exact M.merge ih a b c
  | nest _ a b c ih => exact M.nest ih a b c
  | em n h => exact M.em n h
  | m1 h => exact M.mod_zero h
  | m2 h hn he => exact M.mod_not h hn he
  | m3 hs h => exact M.full hs h
  | short h => exact M.short h
include M in
theorem sound {F : CNF σ} (sat : Satisfies A F) (width : Width F 3) : ¬Refutation G F := by
  rintro ⟨i,hi,h⟩
  exact M.empty hi (M.holds sat width h)
end ModFrege.Model
