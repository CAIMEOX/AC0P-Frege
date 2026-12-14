import ModFrege.Syntax

noncomputable section
/-! All tests are on a single vector. The kernel can be multiplied on
the left only when the sum of the input degrees fits the budget. -/
namespace ModFrege
open RankApprox MvPolynomial Finset
variable {p D a b d : ℕ} [Fact p.Prime] {σ V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}

structure State (A : Action σ U D) where
  ξ : V
  mem : ξ ∈ U
  ne : ξ ≠ 0
variable {A : Action σ U D} {S : State A} {x y z : Poly p σ}

def Kill (S : State A) (x : Poly p σ) := A.ev x S.ξ=0
namespace Kill
lemma zero : Kill S 0 := by simp [Kill]
lemma add (h : Kill S x) (g : Kill S y) : Kill S (x+y) := by
  unfold Kill at *
  rw [map_add,LinearMap.add_apply,h,g,zero_add]

lemma sub (h : Kill S x) (g : Kill S y) : Kill S (x-y) := by
  unfold Kill at *
  rw [map_sub,LinearMap.sub_apply,h,g,sub_zero]

lemma sum {ι : Type} {s : Finset ι} {f : ι → Poly p σ}
    (h : ∀ i ∈ s, Kill S (f i)) : Kill S (∑ i ∈ s, f i) := by
  unfold Kill at *
  rw [map_sum,LinearMap.sum_apply,sum_eq_zero h]

lemma left (h : Kill S x) (y : Poly p σ) (fit : y.totalDegree + x.totalDegree ≤ D) :
    Kill S (y*x) := by
  unfold Kill at *
  rw [A.mul _ _ fit _ S.mem,h,map_zero]

lemma right (h : Kill S x) (y : Poly p σ) (fit : x.totalDegree + y.totalDegree ≤ D) :
    Kill S (x*y) := by rw [mul_comm]; exact h.left _ (by omega)

lemma cube (fit : x.totalDegree ≤ D)
    (h : ∀ v : σ → ZMod p, (∀ i, v i*v i=v i) → eval v x=0) : Kill S x :=
  A.cube x fit h _ S.mem

lemma one (h : Kill S 1) : False := by
  unfold Kill at h
  rw [A.one] at h
  exact S.ne h

lemma via (h : Kill S (x*y)) (g : Kill S (x*(1-y))) : Kill S x := by
  have e := h.add g
  rwa [← mul_add,add_sub_cancel,mul_one] at e
end Kill

/-- Finite-degree congruence. The premisses are annihilated differences,
not full operator identities. -/
lemma near_mul {u v : Poly p σ} (hu : Kill S (x-u)) (hv : Kill S (y-v))
    (hx : x.totalDegree ≤ a) (hy : y.totalDegree ≤ b)
    (hx' : u.totalDegree ≤ a) (hy' : v.totalDegree ≤ b) (le : a+b ≤ D) : Kill S (x*y-u*v) := by
  have left := hu.right y (Nat.add_le_add (deg_sub hx hx') hy |>.trans le)
  have right := hv.left u (Nat.add_le_add hx' (deg_sub hy hy') |>.trans le)
  rw [show x*y-u*v=(x-u)*y+u*(y-v) by ring]
  exact left.add right

lemma near_neg (h : Kill S (x-y)) : Kill S ((1-x)-(1-y)) := by
  rw [show (1-x)-(1-y)=0-(x-y) by ring]
  exact Kill.zero.sub h

omit [Fact p.Prime] in
lemma deg_mul (hx : x.totalDegree ≤ a) (hy : y.totalDegree ≤ b) :
    (x*y).totalDegree ≤ a+b := (totalDegree_mul _ _).trans (Nat.add_le_add hx hy)

lemma truth_of_near (h : Kill S (x-y)) (g : Kill S (1-y)) : Kill S (1-x) := by
  have ht := g.sub h
  rwa [sub_sub_sub_cancel_right] at ht

lemma assume_true (h : Kill S (1-y)) (hy : y.totalDegree ≤ d)
    (hx : x.totalDegree ≤ a) (le : a+d ≤ D) (g : Kill S (x*y)) : Kill S x :=
  g.via (h.left x ((Nat.add_le_add hx (deg_neg hy)).trans le))
end ModFrege

/-! A one-sided approximation behaves as a join on the chosen vector.
The second property is exact in the polynomial ring up to bounded
multiples of the child equations. There is no dependence on fan-in. -/
namespace ModFrege
open RankApprox MvPolynomial Finset
variable {p D a b d t : ℕ} [Fact p.Prime] {σ V J : Type} [AddCommGroup V]
  [Module (ZMod p) V] {U : Submodule (ZMod p) V}
  {A : Action σ U D} {S : State A} {x y : Poly p σ}

lemma kill_power (h : Kill S (x*y)) (hx : x.totalDegree ≤ a) (hy : y.totalDegree ≤ b)
    {j : ℕ} (pos : 1 ≤ j) (fit : a+j*b ≤ D) : Kill S (x*y^j) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [pow_succ',← mul_assoc]
    rw [Nat.succ_mul] at fit
    apply h.right
    have := deg_mul hx hy
    have := (totalDegree_pow y j).trans (Nat.mul_le_mul_left _ hy)
    omega

lemma kill_product {s : Finset J} {g : J → Poly p σ}
    (h : ∀ j ∈ s, Kill S (x*g j)) (hx : x.totalDegree ≤ a)
    (hg : ∀ j ∈ s, (g j).totalDegree ≤ b) (fit : a+s.card*b ≤ D) :
    Kill S (x*(1-∏ j ∈ s, (1-g j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sub_self,mul_zero]; exact .zero
  | insert j s hj ih =>
    rw [card_insert_of_notMem hj,Nat.succ_mul] at fit
    rw [prod_insert hj]
    have rest (i) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    have h₁ := ih (fun _ hi => h _ (mem_insert_of_mem hi)) rest (by omega)
    have h₂ := h j (mem_insert_self _ _)
    have hp := h₂.right (∏ i ∈ s, (1-g i))
      ((Nat.add_le_add (deg_mul hx (hg j (mem_insert_self _ _)))
        (deg_prod (s:=s) (f:=fun i => 1-g i) (fun i hi => deg_neg (rest i hi)))).trans (by omega))
    rw [show x*(1-(1-g j)*∏ i ∈ s, (1-g i)) =
      x*(1-∏ i ∈ s, (1-g i)) + x*g j*(∏ i ∈ s, (1-g i)) by ring]
    exact h₁.add hp
variable {g : J → Poly p σ} [Fintype J]

lemma kill_mix (h : ∀ j, Kill S (x*g j)) (hx : x.totalDegree ≤ a)
    (hg : ∀ j, (g j).totalDegree ≤ b) (fit : a+b ≤ D) (c : J → ZMod p) :
    Kill S (x*mix g c) := by
  rw [mix,Finset.mul_sum]
  apply Kill.sum
  intro i _
  rw [mul_left_comm]
  exact (h i).left _ (by rw [totalDegree_C,zero_add]; exact (deg_mul hx (hg _)).trans fit)

lemma kill_approx (h : ∀ j, Kill S (x*g j)) (hx : x.totalDegree ≤ a)
    (hg : ∀ j, (g j).totalDegree ≤ b) (ht : 1 ≤ t)
    (fit : a+rate p t*b ≤ D) (c : Fin t → J → ZMod p) :
    Kill S (x*(1-approx g c)) := by
  have e : a+t*((p-1)*b) ≤ D := by rwa [← mul_assoc]
  have f : a+(p-1)*b ≤ D := (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ht) _).trans e
  have f' : a+b ≤ D := (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (primePred p)) _).trans f
  unfold approx
  refine kill_product (b:=(p-1)*b) ?_ hx ?_ ?_
  · intro i _; exact kill_power (kill_mix h hx hg f' _) hx (deg_mix _ hg) (primePred p) f
  · intro i _; exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (deg_mix _ hg))
  · rw [card_univ,Fintype.card_fin]; exact e
end ModFrege
