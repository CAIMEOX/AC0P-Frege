import ModTree.Syntax

noncomputable section
/-! Build a finite gate table from the closed set of canonical names.
The rank used to exclude cycles is ordinary rooted size; depth ignores
negations and is bounded by the original script's written depth. -/
namespace ModTree
open ModFrege Finset Classical
variable {p d : ℕ} {σ : Type} {S : Finset (Tree p σ)}

/-- Use the same equality instance as the polymorphic gate rules. -/
scoped instance (priority := high) nodeEq (S : Finset (Tree p σ)) :
    DecidableEq ↥S := fun _ _ => Classical.propDecidable _
namespace Closed
variable (c : Closed S d) (z : ↥S)

def intern (x : Tree p σ) : ↥S := if h : x ∈ S then ⟨x,h⟩ else z
lemma actual {x : Tree p σ} (hx : x ∈ S) : (intern z x).val=x := by rw [intern,dite_eq_left hx]

def gate (i : ↥S) : Gate p σ ↥S :=
  match i.val.gate with
  | .input x => .input x
  | .extra n => .extra n
  | .neg a => .neg (intern z a)
  | .dis s => .dis (s.image (intern z))
  | .md r s => .md r (s.map (intern z))
include c
lemma child {i j : ↥S} (h : (gate z i).child j) : i.val.gate.child j.val := by
  have he : ∀ u, i.val.gate.child u → u ∈ S := c.sub _ i.property
  unfold gate at h
  cases g : i.val.gate <;> rw [g] at h he <;> simp only [Gate.child] at h he ⊢
  · rw [h,actual z (he _ rfl)]
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rwa [actual z (he _ ha)]
  · obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
    rwa [actual z (he _ ha)]

def net : Net p σ ↥S d where
  atGate := gate z
  rank i := i.val.size
  depth i := i.val.depth
  before h := smaller (c.child z h)
  limit i := c.depth _ i.property
  lowerNeg := by
    intro i j he
    have h := c.child z (i:=i) (j:=j) (by rw [he]; exact rfl)
    obtain ⟨t,ht⟩ := i
    cases t with
    | neg a =>
      change j.val=a at h
      change _ ≤ (Tree.neg a).depth
      rw [Tree.depth,h]
    | _ => simp [gate,Tree.gate] at he
  lowerOr := by
    intro i s he j hj
    have h := c.child z (i:=i) (j:=j) (by rw [he]; exact hj)
    obtain ⟨t,ht⟩ := i
    cases t with
    | dis l =>
      change _ < (Tree.dis l).depth
      rw [Tree.depth]
      exact Nat.lt_succ_of_le (depth_of_mem (List.mem_toFinset.mp h))
    | _ => simp [gate,Tree.gate] at he
  lowerMod := by
    intro i r s he j hj
    have h := c.child z (i:=i) (j:=j) (by rw [he]; exact hj)
    obtain ⟨t,ht⟩ := i
    cases t with
    | md r l =>
      change _ < (Tree.md r l).depth
      rw [Tree.depth]
      exact Nat.lt_succ_of_le (depth_of_mem (Multiset.mem_coe.mp h))
    | _ => simp [gate,Tree.gate] at he

omit c

def node (a : Tree p σ) := intern z a.name
def group (l : Script p σ) : Finset ↥S := (l.map (node z)).toFinset
def args (l : Script p σ) : Multiset ↥S := l.map (node z)
@[simp] lemma group_nil : group z []=∅ := rfl
@[simp] lemma group_cons (a : Tree p σ) (l : Script p σ) :
    group z (a::l)=insert (node z a) (group z l) := by simp [group]
@[simp] lemma group_append (l k : Script p σ) :
    group z (l++k)=group z l ∪ group z k := by simp [group]
@[simp] lemma args_nil : args z []=0 := rfl
@[simp] lemma args_cons (a : Tree p σ) (l : Script p σ) :
    args z (a::l)=node z a ::ₘ args z l := rfl

lemma table_group (l : Script p σ) : (names l).image (intern z)=group z l := by
  ext j
  simp only [mem_image,names_mem,group,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,⟨a,ha,rfl⟩,h⟩

lemma table_args (l : Script p σ) : (bag l).map (intern z)=args z l := by
  simp only [bag,args,Multiset.map_coe,List.map_map]
  rfl
end Closed
end ModTree

/-! Read each constructor at its own interned gate, including disjunctions
that become a singleton after identifying equal children. -/
namespace ModTree.Closed
open ModFrege Finset Classical
variable {p d : ℕ} {σ : Type} {S : Finset (Tree p σ)}
  {a b e : Tree p σ} {l : Script p σ} (c : Closed S d) (z : ↥S)
include c
lemma pool_neg (h : a.neg.name ∈ S) : a.name ∈ S := by
  exact c.sub _ h _ (by rw [Tree.name,Tree.gate]; exact rfl)

lemma pool_dis (h : (Tree.dis l).name ∈ S) : names l ⊆ S := by
  rw [Tree.name] at h
  change Tree.pack (names l) ∈ S at h
  rcases Tree.pack_rule (names l) with ht|ht
  · exact fun _ hu => c.sub _ h _ (by rw [ht]; exact hu)
  · exact fun _ hu => (mem_singleton.mp (ht ▸ hu)).symm ▸ h

lemma pool_child (h : (Tree.dis l).name ∈ S) (ha : a ∈ l) : a.name ∈ S :=
  c.pool_dis h (names_mem.mpr ⟨_,ha,rfl⟩)

lemma variable_gate {x : σ} (h : (Tree.var x : Tree p σ).name ∈ S) :
    (c.net z).atGate (node z (.var x))=.input x := by
  change gate z (intern z (Tree.var x).name)=_
  rw [gate,actual z h,Tree.name,Tree.gate]

lemma neg (h : a.neg.name ∈ S) : (c.net z).atGate (node z a.neg)=.neg (node z a) := by
  change gate z (intern z a.neg.name)=_
  rw [gate,actual z h,Tree.name,Tree.gate]
  rfl

lemma dis (h : (Tree.dis l).name ∈ S) : (c.net z).dis (node z (.dis l)) (group z l) := by
  rw [Tree.name] at h
  change Tree.pack (names l) ∈ S at h
  unfold node
  rw [Tree.name]
  rcases Tree.pack_rule (names l) with ht|ht
  · left
    change gate z (intern z (Tree.pack (names l)))=_
    rw [gate,actual z h,ht]
    exact congrArg Gate.dis (table_group z l)
  · right
    exact (table_group z l).symm.trans
      ((congrArg (Finset.image (intern z)) ht).trans (Finset.image_singleton _ _))

lemma mod_gate {r : ZMod p} (h : (Tree.md r l).name ∈ S) :
    (c.net z).atGate (node z (.md r l))=.md r (args z l) := by
  change gate z (intern z (Tree.md r l).name)=_
  rw [gate,actual z h,Tree.name,Tree.modName,Tree.gate,Multiset.coe_toList]
  exact congrArg (Gate.md r) (table_args z l)

lemma binary (h : (Tree.either a b).name ∈ S) :
    (c.net z).dis (node z (Tree.either a b)) {node z a,node z b} ∧
      a.name ∈ S ∧ b.name ∈ S := by
  rw [Tree.either] at h ⊢
  exact ⟨by simpa using c.dis z h,c.pool_child h (by simp),c.pool_child h (by simp)⟩

lemma ternary (h : (Tree.dis [a,b,e]).name ∈ S) :
    (c.net z).dis (node z (Tree.dis [a,b,e])) {node z a,node z b,node z e} ∧
      a.name ∈ S ∧ b.name ∈ S ∧ e.name ∈ S :=
  ⟨by simpa using c.dis z h,c.pool_child h (by simp),c.pool_child h (by simp),
    c.pool_child h (by simp)⟩

lemma conj (h : (Tree.both a b).name ∈ S) :
    (c.net z).AndGate (node z a) (node z b) (node z (Tree.both a b)) ∧
      a.name ∈ S ∧ b.name ∈ S := by
  unfold Tree.both at h ⊢
  obtain ⟨hd,hx,hy⟩ := c.binary z (c.pool_neg h)
  exact ⟨⟨_,_,_,c.neg z hx,c.neg z hy,hd,c.neg z h⟩,c.pool_neg hx,c.pool_neg hy⟩

lemma iffGate (h : (Tree.equivalence a b).name ∈ S) :
    (c.net z).IffGate (node z a) (node z b) (node z (Tree.equivalence a b)) ∧
      a.name ∈ S ∧ b.name ∈ S := by
  unfold Tree.equivalence at h ⊢
  obtain ⟨hc,hx,hy⟩ := c.conj z h
  obtain ⟨hu,ha,hb⟩ := c.binary z hx
  obtain ⟨hv,hw,hk⟩ := c.binary z hy
  exact ⟨⟨_,_,_,_,c.neg z ha,c.neg z hk,hu,hv,hc⟩,hw,hb⟩

lemma literal {y : Lit σ} (h : (Tree.lit y : Tree p σ).name ∈ S) :
    (c.net z).matchLit (node z (Tree.lit y)) y := by
  unfold Net.matchLit
  rw [Tree.lit] at h ⊢
  split
  · next he => rw [ite_eq_left he] at h; exact c.variable_gate z h
  · next he =>
    rw [ite_eq_right he] at h
    exact ⟨_,c.neg z h,c.variable_gate z (c.pool_neg h)⟩

/-! The gate for each rule is recovered solely from the named subtrees
of the lines that occur in that rule. In particular no absent modular
predecessor is added in a short logical clause. -/
variable {F : CNF σ}

lemma branch {r k : ZMod p} (h : (Tree.md (r-k) l).name ∈ S) (g : (Tree.md r (b::l)).name ∈ S) :
    (c.net z).Branch (node z b) (node z (.md (r-k) l))
      (node z (.md r (b::l))) k :=
  ⟨r,args z l,c.mod_gate z h,c.mod_gate z g⟩

lemma positive {r : ZMod p} (h : (Tree.md r l).name ∈ S) (g : (Tree.md r (b::l)).name ∈ S) :
    (c.net z).Branch (node z b) (node z (.md r l))
      (node z (.md r (b::l))) 0 :=
  ⟨r,args z l,by rw [sub_zero]; exact c.mod_gate z h,c.mod_gate z g⟩

lemma logical {r : ZMod p} (h : (Tree.recurrence r l b).name ∈ S) :
    Proved (c.net z) F (node z (Tree.recurrence r l b)) := by
  unfold Tree.recurrence at h ⊢
  obtain ⟨he,hY,hr⟩ := c.iffGate z h
  obtain ⟨hd,hx,hz⟩ := c.binary z hr
  obtain ⟨hl,hX,hn⟩ := c.conj z hx
  obtain ⟨hu,hZ,_⟩ := c.conj z hz
  exact .m3 ⟨r,args z l,c.mod_gate z hX,c.mod_gate z hY,c.mod_gate z hZ⟩
    ⟨_,_,_,_,c.neg z hn,hl,hu,hd,he⟩

theorem translate (h : Step F l a) (saved : names l ⊆ S)
    (known : ∀ x, Seen l x → Proved (c.net z) F (node z x)) (here : a.name ∈ S) :
    Proved (c.net z) F (node z a) := by
  cases h with
  | hyp hf =>
    rw [Tree.clause] at here
    refine .input hf (c.dis z here) ?_
    intro y hy
    have hm := List.mem_map_of_mem (f:=Tree.lit (p:=p)) (mem_toList.mpr hy)
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hm),c.literal z (c.pool_child here hm)⟩
  | weaken b ha =>
    exact .weaken (known _ ha) (c.binary z here).1 (mem_insert_self _ _)
  | enlarge t hs =>
    have hg := c.dis z here
    rw [group_append] at hg
    exact .enlarge (known _ hs) (c.dis z (saved hs)) hg subset_union_left
  | cut hs ht =>
    have h₁ := c.dis z (saved hs)
    have h₂ := c.dis z (saved ht)
    have h₃ := c.dis z here
    have hn := c.neg z (c.pool_child (saved ht) List.mem_cons_self)
    rw [group_cons] at h₁ h₂
    rw [group_append] at h₃
    exact .cut (known _ hs) (known _ ht) hn h₁ h₂ h₃
  | merge hs =>
    have he := c.dis z (saved hs)
    have hg := c.dis z here
    have hi := c.dis z (c.pool_child (saved hs) List.mem_cons_self)
    rw [group_cons] at he
    rw [group_append] at hg
    exact .merge (known _ hs) hi he hg
  | nest hs =>
    have he := c.dis z here
    have hg := c.dis z (saved hs)
    have hi := c.dis z (c.pool_child here List.mem_cons_self)
    rw [group_cons] at he
    rw [group_append] at hg
    exact .nest (known _ hs) hi he hg
  | em a =>
    obtain ⟨hd,_,hn⟩ := c.binary z here
    exact .em (c.neg z hn) hd
  | m1 => exact .m1 (c.mod_gate z here)
  | m2 hr => exact .m2 hr (c.mod_gate z (c.pool_neg here)) (c.neg z here)
  | m3 => exact c.logical z here
  | low1 =>
    obtain ⟨hd,_,hx,hn⟩ := c.ternary z here
    exact .short (.a (c.positive z hx (c.pool_neg hn)) (c.neg z hn) hd)
  | low2 =>
    obtain ⟨hd,_,hn,hy⟩ := c.ternary z here
    exact .short (.b (c.positive z (c.pool_neg hn) hy) (c.neg z hn) hd)
  | low3 =>
    obtain ⟨hd,hb,hn,hz⟩ := c.ternary z here
    exact .short (.c (c.branch z hz (c.pool_neg hn)) (c.neg z hb) (c.neg z hn) hd)
  | low4 =>
    obtain ⟨hd,hb,hy,hn⟩ := c.ternary z here
    exact .short (.d (c.branch z (c.pool_neg hn) hy) (c.neg z hb) (c.neg z hn) hd)
end ModTree.Closed

/-! The number of interned nodes never exceeds the number of written
tree nodes across the chronological line list. -/
namespace ModTree
open ModFrege Classical Finset
variable {p d : ℕ} {σ : Type} {S : Finset (Tree p σ)} {l : Script p σ} {F : CNF σ}

lemma names_append (l : Script p σ) (a : Tree p σ) :
    names (l++[a])=insert a.name (names l) := by simp [names]

theorem Closed.lines (c : Closed S d) (z : ↥S) (h : Valid F l) (seen : names l ⊆ S) :
    ∀ x, Seen l x → Proved (c.net z) F (Closed.node z x) := by
  induction h with
  | nil => simp [Seen,names]
  | @append l a b _ h eq ih =>
    rw [names_append,insert_subset_iff] at seen
    have ha : a.name ∈ S := eq.symm ▸ seen.1
    have old := ih seen.2
    have new := c.translate z h seen.2 old ha
    intro x hx
    rw [Seen,names_append,mem_insert] at hx
    rcases hx with e|e
    · have same : Closed.node z x=Closed.node z a := congrArg (Closed.intern z) (e.trans eq.symm)
      rw [same]
      exact new
    · exact old x e

lemma Refutes.last (h : Refutes F l) : Seen l (.dis []) := by
  obtain ⟨_,a,rfl⟩ := h
  rw [Seen,names_append]
  exact mem_insert_self _ _

/-- No certificate of formula sharing, gate table, or gate order is
required of the input script. -/
theorem Refutes.compile (h : Refutes F l) (limit : depth l ≤ d) :
    ∃ G : Net p σ ↥(forest l) d, Refutation G F ∧ Fintype.card ↥(forest l) ≤ size l := by
  obtain ⟨hc,sub,small⟩ := compiled l
  have c := hc.inc limit
  let z : ↥(forest l) := ⟨(Tree.dis []).name,sub h.last⟩
  have he := c.dis z (sub h.last)
  rw [Closed.group_nil] at he
  exact ⟨c.net z,⟨_,he,c.lines z h.1 sub _ h.last⟩,
    (Fintype.card_coe _).trans_le small⟩
end ModTree
