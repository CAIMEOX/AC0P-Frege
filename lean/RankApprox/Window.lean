import RankApprox.Growth

noncomputable section
/-! Apply the binary selection argument on the image of the simultaneous
error operator. Polynomial multiplication acts componentwise there.
Neither this image nor the starting subspace has to be invariant. -/
namespace RankApprox
open MvPolynomial Module Submodule LinearMap Finset
variable {p : ℕ} [Fact p.Prime] {σ V J : Type}
  [AddCommGroup V] [Module (ZMod p) V] {U W : Submodule (ZMod p) V}
  {D a : ℕ} (X : Action σ U D) (g : J → RPoly σ p) (P : RPoly σ p)

def stack : V →ₗ[ZMod p] (J → V) := LinearMap.pi fun j => X.ev (P*g j)
def post (J : Type) (F : Module.End (ZMod p) V) : Module.End (ZMod p) (J → V) :=
  LinearMap.pi fun j => F.comp (LinearMap.proj j)

lemma stack_apply (v : V) (j : J) : stack X g P v j = X.ev (P*g j) v := rfl
lemma post_apply (F : Module.End (ZMod p) V) (v : J → V) (j : J) : post J F v j = F (v j) := rfl
lemma stack_ker : ker (stack X g P) = errors X g P := by
  ext v
  rw [mem_ker,errors,mem_iInf]
  exact ⟨fun h j => (congrFun h j : stack X g P v j=0),fun h => funext fun j => h j⟩
variable {X g P}

structure Room (g : J → RPoly σ p) (P : RPoly σ p) (a D : ℕ) : Prop where
  low : ∀ j, totalDegree (g j) ≤ a
  space : totalDegree P+(p+1)*a ≤ D
namespace Room
variable (h : Room g P a D) (sub : W ≤ U)
include h sub

lemma fixes (i : J) (y : J → V) (hy : y ∈ W.map (stack X g P)) :
    post J (X.ev ((g i)^(p-1))) (post J (X.ev (g i)) y) = post J (X.ev (g i)) y := by
  obtain ⟨v,hv,rfl⟩ := hy
  ext j
  simp only [post_apply,stack_apply]
  refine X.retract _ _ ?_ (sub hv)
  have he := Nat.mul_le_mul_left (p-1) (h.low i)
  have hd := (totalDegree_mul P (g j)).trans (Nat.add_le_add_left (h.low j) _)
  have hp := (Fact.out (p:=p.Prime)).one_lt
  have hk := h.space
  rw [show p+1=p-1+2 by omega,Nat.add_mul] at hk
  have := h.low i
  omega

lemma kills (i j : J) (y : J → V) (hy : y ∈ W.map (stack X g P)) (hz : post J (X.ev (g i)) y=0) :
    post J (X.ev ((g i)^(p-1))) (post J (X.ev (g j)) y)=0 := by
  obtain ⟨v,hv,rfl⟩ := hy
  ext k
  refine X.kill (g i) (g j) (P*g k) ?_ (sub hv) (congrFun hz k)
  have he := Nat.mul_le_mul_left (p-1) (h.low i)
  have hd := (totalDegree_mul P (g k)).trans (Nat.add_le_add_left (h.low k) _)
  have hp := (Fact.out (p:=p.Prime)).one_lt
  have hk := h.space
  rw [show p+1=p-1+2 by omega,Nat.add_mul] at hk
  have := h.low j
  omega

lemma separates (y : J → V) (hy : y ∈ W.map (stack X g P))
    (hz : ∀ i, post J (X.ev (g i)) y=0) : y=0 := by
  obtain ⟨v,hv,rfl⟩ := hy
  ext j
  have he := Nat.mul_le_mul_left (p-1) (h.low j)
  have hp := (Fact.out (p:=p.Prime)).one_lt
  have hk := h.space
  rw [show p+1=p-1+2 by omega,Nat.add_mul] at hk
  have := h.low j
  have hh := congrFun (hz j) j
  change X.ev (g j) (X.ev (P*g j) v)=0 at hh
  have hzero := X.kill (g j) 1 (P*g j) (by
    rw [totalDegree_one]
    have hd := totalDegree_mul P (g j)
    omega) (sub hv) hh
  rw [X.one,Module.End.one_apply,X.mul _ _ (by omega) _ (sub hv),
    X.swap P (g j) (by omega) (sub hv),X.retract _ _ (by omega) (sub hv)] at hzero
  change X.ev (P*g j) v=0
  rw [X.mul _ _ (by omega) _ (sub hv),X.swap P (g j) (by omega) (sub hv),hzero]
end Room

/-! One chosen subset of the input family captures at least half the
simultaneous rank on W. The coefficients are binary for every prime. -/
open Classical

def bits (p : ℕ) (s : Finset J) (i : J) : ZMod p := if i ∈ s then 1 else 0

omit [Fact p.Prime] in
lemma mix_bits [Fintype J] (g : J → RPoly σ p) (s : Finset J) :
    mix g (bits p s) = ∑ i ∈ s, g i := by
  simp [mix,bits,apply_ite C,ite_mul]

lemma Room.through (h : Room g P a D) (sub : W ≤ U) (s : Finset J) :
    (W.map (stack X g P)).map (∑ i ∈ s, post J (X.ev (g i))) =
       (W.map (X.ev (∑ i ∈ s, g i))).map (stack X g P) := by
  have he (v : V) (hv : v ∈ W) :
      (∑ i ∈ s, post J (X.ev (g i))) (stack X g P v) =
        stack X g P (X.ev (∑ i ∈ s, g i) v) := by
    ext j
    rw [LinearMap.sum_apply,Finset.sum_apply,stack_apply,map_sum,LinearMap.sum_apply,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [post_apply,stack_apply]
    apply X.swap _ _ _ (sub hv)
    have hp := (Fact.out (p:=p.Prime)).one_lt
    have hb := h.space
    rw [show p+1=p-1+2 by omega,Nat.add_mul] at hb
    have := h.low j
    have := h.low i
    have := totalDegree_mul P (g j)
    omega
  ext y
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,(he _ hv).symm⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,he _ hv⟩
theorem Room.pick [FiniteDimensional (ZMod p) V] [Fintype J] (h : Room g P a D) (sub : W ≤ U) :
    ∃ c : J → ZMod p, totalDegree (mix g c) ≤ a ∧
      gap W (errors X g P) ≤ 2 * gap (W.map (X.ev (mix g c))) (errors X g P) := by
  obtain ⟨s,hs⟩ := retain (W.map (stack X g P)) (fun i => post J (X.ev (g i)))
    (fun i => post J (X.ev ((g i)^(p-1)))) (h.fixes sub) (h.kills sub) (h.separates sub)
  refine ⟨bits p s,?_,?_⟩
  · rw [mix_bits]; exact degree_sum _ _ h.low
  · unfold rk at hs
    rw [h.through sub] at hs
    rw [mix_bits,← stack_ker,← rk_as_gap,← rk_as_gap]
    exact hs

/-! One approximation step. The new simultaneous kernel contains the
old kernel on the expansion as well as the chosen image of the starting
space. The gain is measured inside a single fixed expansion. -/
variable {Δ : ℕ} {q : RPoly σ p}

lemma Action.mul_expand (sub : W ≤ U) (A B : RPoly σ p)
    (h : totalDegree A + totalDegree B + Δ ≤ D) {y : V} (hy : y ∈ expand X Δ W) :
    X.ev (A*B) y = X.ev A (X.ev B y) := by
  refine Submodule.iSup_induction
    (motive:=fun z => X.ev (A*B) z = X.ev A (X.ev B z)) _ hy ?_ ?_ ?_
  · rintro ⟨f,hf⟩ _ ⟨v,hv,rfl⟩
    rw [X.three A B f (by omega) (sub hv)]
    exact (X.mul (A*B) f (by have := totalDegree_mul A B; omega) _ (sub hv)).symm
  · simp
  · intro u v hu hv; rw [map_add,map_add,map_add,hu,hv]

lemma stable (sub : W ≤ U) (hg : ∀ i, totalDegree (g i) ≤ a) (h : totalDegree P + a + Δ ≤ D) :
    expand X Δ (W ⊓ errors X g P) ≤ errors X g P := by
  refine expand_le fun f hf v hv => ?_
  rw [errors,mem_iInf]
  intro i
  have hz := (mem_iInf _).mp hv.2 i
  change X.ev (P*g i) v=0 at hz
  rw [mem_ker,X.swap _ _ (by have := totalDegree_mul P (g i); have := hg i; omega) (sub hv.1),
    hz,map_zero]

lemma preserves_kernel (sub : W ≤ U) (hg : ∀ i, totalDegree (g i) ≤ a)
    (hq : totalDegree q ≤ a) (h : totalDegree P + (p+1)*a + Δ ≤ D) :
    expand X Δ W ⊓ errors X g P ≤ errors X g (P * (1-q^(p-1))) := by
  intro v hv
  rw [errors,mem_iInf]
  intro i
  have hz := (mem_iInf _).mp hv.2 i
  change X.ev (P*g i) v=0 at hz
  have he : totalDegree (1-q^(p-1)) + totalDegree (P*g i) + Δ ≤ D := by
    have r : totalDegree (1-q^(p-1)) ≤ (p-1)*a :=
      (totalDegree_sub _ _).trans (max_le (by simp)
        ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq)))
    have := totalDegree_mul P (g i)
    have := hg i
    have hp := (Fact.out (p:=p.Prime)).one_lt
    rw [show p+1=p-1+2 by omega,Nat.add_mul] at h
    omega
  rw [mem_ker,mul_comm P, mul_assoc,Action.mul_expand sub _ _ he hv.1,hz,map_zero]

lemma gains_image (sub : W ≤ U) (hg : ∀ i, totalDegree (g i) ≤ a)
    (hq : totalDegree q ≤ a) (h : totalDegree P + (p+1)*a ≤ D) :
    W.map (X.ev q) ≤ errors X g (P * (1-q^(p-1))) := by
  rintro _ ⟨v,hv,rfl⟩
  rw [errors,mem_iInf]
  intro i
  have hd : totalDegree (P * (1-q^(p-1))*g i) + totalDegree q ≤ D := by
    have := totalDegree_mul (P * (1-q^(p-1))) (g i)
    have := degree_step P q hq
    have := hg i
    have hp := (Fact.out (p:=p.Prime)).one_lt
    rw [show p+1=p-1+2 by omega,Nat.add_mul] at h
    omega
  rw [mem_ker,← X.mul _ _ hd _ (sub hv)]
  refine X.cube _ ((totalDegree_mul _ _).trans hd) ?_ _ (sub hv)
  intro x _
  have hp := (Fact.out (p:=p.Prime)).one_lt
  rw [mul_right_comm, mul_assoc P,sub_mul,one_mul,← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ p by omega),map_mul,map_mul,map_sub,map_pow,
    ZMod.pow_card,sub_self,mul_zero,zero_mul]
variable [FiniteDimensional (ZMod p) V] [Fintype J]

theorem compress (m : Minimum X Δ W) (ha : a ≤ Δ)
    (hg : ∀ i, totalDegree (g i) ≤ a) (h : totalDegree P + (p+1)*a + Δ ≤ D) :
    ∃ c : J → ZMod p, totalDegree (mix g c) ≤ a ∧
      4*gap (expand X Δ W) (errors X g (P*(1-(mix g c)^(p-1)))) ≤
      3*gap (expand X Δ W) (errors X g P) := by
  have hr : Room g P a D := ⟨hg,by omega⟩
  obtain ⟨c,hc,hgain⟩ := hr.pick (X:=X) m.sub
  have hle : totalDegree P + a + Δ ≤ D := by rw [Nat.add_mul] at h; omega
  have hcomp := m.compare (errors X g P) (stable m.sub hg hle)
  have hnew := kernel_gain (stack X g P) (W.map (X.ev (mix g c))) (expand X Δ W)
    (errors X g (P*(1-(mix g c)^(p-1)))) (map_le_expand X (hc.trans ha))
    (by rw [stack_ker]; exact preserves_kernel m.sub hg hc h)
    (gains_image m.sub hg hc hr.space)
  rw [rk_as_gap,rk_as_gap,stack_ker] at hnew
  exact ⟨c,hc,by omega⟩

/-! Iterate compression and compare the common error rank with the
dimension of the starting space. -/
variable {t : ℕ}

lemma approx_snoc (g : J → RPoly σ p) (c : Fin t → J → ZMod p) (u : J → ZMod p) :
    approx g (t:=t+1) (Fin.snoc c u) = approx g c * (1-(mix g u)^(p-1)) := by
  rw [approx,Fin.prod_univ_castSucc,approx]
  simp

theorem iterate (m : Minimum X Δ W) (ha : a ≤ Δ)
    (hg : ∀ i, totalDegree (g i) ≤ a) (h : (t*(p-1)+3)*a+Δ ≤ D) :
    ∃ c : Fin t → J → ZMod p, totalDegree (approx g c) ≤ t*(p-1)*a ∧
      4^t*gap (expand X Δ W) (errors X g (approx g c)) ≤
        3^t*finrank (ZMod p) (expand X Δ W) := by
  induction t with
  | zero =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · simp [approx]
    · simp only [pow_zero,one_mul]; exact gap_bound _ _
  | succ t ih =>
    simp only [Nat.succ_mul t (p-1),Nat.add_mul] at h
    obtain ⟨c,hdeg,hgain⟩ := ih (by rw [Nat.add_mul]; omega)
    have hp := (Fact.out (p:=p.Prime)).one_lt
    have hd : totalDegree (approx g c) + (p+1)*a + Δ ≤ D := by
      rw [show p+1=p-1+2 by omega,Nat.add_mul]
      omega
    obtain ⟨u,hu,hstep⟩ := compress m ha hg hd
    refine ⟨Fin.snoc c u,?_,?_⟩
    · rw [approx_snoc,Nat.succ_mul t (p-1),Nat.add_mul _ _ a]
      exact (degree_step _ _ hu).trans (Nat.add_le_add_right hdeg _)
    · rw [approx_snoc,pow_succ,pow_succ,mul_assoc (4^t)]
      refine (Nat.mul_le_mul_left _ hstep).trans ?_
      rw [mul_left_comm (4^t) 3,mul_comm (3^t) 3,mul_assoc 3]
      exact Nat.mul_le_mul_left _ hgain

theorem Minimum.window (m : Minimum X Δ W) : Window X Δ W := by
  refine ⟨m.sub,m.ne,?_⟩
  intro J _ g a t ha hg h
  obtain ⟨c,_,hc⟩ := iterate m ha hg h
  refine ⟨c,?_⟩
  unfold Small
  refine le_trans (Nat.mul_le_mul_left _ (gap_mono (le_expand X Δ W))) (hc.trans ?_)
  rw [mul_comm 2 (3^t),mul_assoc]
  exact Nat.mul_le_mul_left _ m.upper

theorem window_exists (X : Action σ U D) (Δ : ℕ) (hne : U≠⊥)
    (hd : finrank (ZMod p) V ≤ 2*finrank (ZMod p) U) : ∃ W, Window X Δ W := by
  obtain ⟨W,hm⟩ := minimum_exists X Δ hne hd
  exact ⟨W,hm.window⟩
end RankApprox
