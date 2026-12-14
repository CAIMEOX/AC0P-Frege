import ModFrege.Syntax

noncomputable section
/-! Independent, ordered formula trees. Multiplicities and syntactic
permutations are handled by a separate name function; the gate count
is taken on the actual trees before any sharing or simplification. -/
namespace ModTree
open ModFrege Finset Classical

inductive Tree (p : ℕ) (σ : Type)
 | var (x : σ)
 | extra (n : ℕ)
 | neg (a : Tree p σ)
 | dis (l : List (Tree p σ))
 | md (r : ZMod p) (l : List (Tree p σ))

abbrev Script (p : ℕ) (σ : Type) := List (Tree p σ)
variable {p : ℕ} {σ : Type}
namespace Tree
def size : Tree p σ → ℕ
 | .var _ | .extra _ => 1
 | .neg a => a.size+1
 | .dis l | .md _ l => (l.map size).sum+1

def depth : Tree p σ → ℕ
 | .var _ | .extra _ => 0
 | .neg a => a.depth
 | .dis l | .md _ l => (l.map depth).foldr max 0+1

def pack (s : Finset (Tree p σ)) :=
  if h : s.card=1 then (Finset.card_eq_one.mp h).choose else .dis s.toList

def modName (r : ZMod p) (s : Multiset (Tree p σ)) := Tree.md r s.toList
def name : Tree p σ → Tree p σ
 | .var x => .var x
 | .extra n => .extra n
 | .neg a => .neg a.name
 | .dis l => pack (l.map name).toFinset
 | .md r l => modName r (l.map name)

def gate : Tree p σ → Gate p σ (Tree p σ)
 | .var x => .input x
 | .extra n => .extra n
 | .neg a => .neg a
 | .dis l => .dis l.toFinset
 | .md r l => .md r l
end Tree

def size (l : Script p σ) := (l.map Tree.size).sum
def depth (l : Script p σ) := (l.map Tree.depth).foldr max 0
def names (l : Script p σ) := (l.map Tree.name).toFinset
def bag (l : Script p σ) : Multiset (Tree p σ) := l.map Tree.name

/-! Each line is appended in chronological order. Every cited premise
is an earlier line modulo the set and multiset conventions. -/
namespace Tree
def lit (l : Lit σ) : Tree p σ := if l.2 then .var l.1 else .neg (.var l.1)
def clause (C : Finset (Lit σ)) : Tree p σ := .dis (C.toList.map lit)
def either (a b : Tree p σ) := dis [a,b]
def both (a b : Tree p σ) := neg (either (neg a) (neg b))
def equivalence (a b : Tree p σ) := both (either (neg a) b) (either a (neg b))
def recurrence (r : ZMod p) (l : Script p σ) (B : Tree p σ) :=
  equivalence (.md r (B::l)) (either (both (.md r l) (neg B)) (both (.md (r-1) l) B))
end Tree
open ModTree.Tree

def Seen (l : Script p σ) (a : Tree p σ) := a.name ∈ names l

inductive Step (F : CNF σ) (l : Script p σ) : Tree p σ → Prop
 | hyp {C} : C ∈ F → Step F l (.clause C)
 | weaken {a} (b : Tree p σ) : Seen l a → Step F l (.either a b)
 | enlarge {s} (t : Script p σ) : Seen l (.dis s) → Step F l (.dis (s++t))
 | cut {a s t} : Seen l (.dis (a::s)) → Seen l (.dis ((neg a)::t)) →
    Step F l (.dis (s++t))
 | merge {s t} : Seen l (.dis ((dis s)::t)) → Step F l (.dis (s++t))
 | nest {s t} : Seen l (.dis (s++t)) → Step F l (.dis ((dis s)::t))
 | em (a) : Step F l (.either a (.neg a))
 | m1 : Step F l (.md 0 [])
 | m2 {r} : r≠0 → Step F l (.neg (.md r []))
 | m3 (r s b) : Step F l (.recurrence r s b)
 | low1 (r s b) : Step F l (.dis [b,.md r s,.neg (.md r (b::s))])
 | low2 (r s b) : Step F l (.dis [b,.neg (.md r s),.md r (b::s)])
 | low3 (r s b) : Step F l (.dis [.neg b,.neg (.md r (b::s)),.md (r-1) s])
 | low4 (r s b) : Step F l (.dis [.neg b,.md r (b::s),.neg (.md (r-1) s)])

inductive Valid (F : CNF σ) : Script p σ → Prop
 | nil : Valid F []
 | append {l a b} : Valid F l → Step F l a → a.name=b.name → Valid F (l++[b])

def Refutes (F : CNF σ) (l : Script p σ) : Prop := Valid F l ∧ ∃ pre : Script p σ, l=pre++[.dis []]

/-! Collect the names of actual subtrees before quotienting the gate
table. Empty and singleton disjunctions are included in the count. -/
variable {d : ℕ} {l : Script p σ} {a u : Tree p σ}

mutual
  def Tree.pool : Tree p σ → Finset (Tree p σ)
    | .var x => {.var x}
    | .extra i => {.extra i}
    | .neg t => insert (.neg t.name) t.pool
    | .dis s => insert (Tree.pack (names s)) (forest s)
    | .md r s => insert (Tree.modName r (bag s)) (forest s)
  def forest : Script p σ → Finset (Tree p σ)
    | [] => ∅
    | f::s => f.pool ∪ forest s
end

lemma names_mem : a ∈ names l ↔ ∃ t ∈ l, t.name=a := by simp [names]
lemma names_bag : a ∈ names l ↔ a ∈ bag l := by simp [names,bag]
lemma depth_cons (a : Tree p σ) (l : Script p σ) : depth (a::l)=max a.depth (depth l) := rfl
lemma depth_le : depth l ≤ d ↔ ∀ z ∈ l, z.depth ≤ d := by
  induction l with
  | nil => simp [depth]
  | cons x l ih => rw [depth_cons,max_le_iff,ih,List.forall_mem_cons]

lemma depth_of_mem (h : a ∈ l) : a.depth ≤ depth l := depth_le.mp le_rfl a h
lemma size_of_mem (h : a ∈ l) : a.size ≤ size l := List.le_sum_of_mem (List.mem_map_of_mem h)
lemma smaller (h : a.gate.child u) : u.size < a.size := by
  cases a with
  | var | extra => exact (show False from h).elim
  | neg a =>
    change u=a at h
    subst u
    rw [Tree.size]; exact Nat.lt_succ_self _
  | dis l => rw [Tree.size]; exact Nat.lt_succ_of_le (size_of_mem (List.mem_toFinset.mp h))
  | md r l => rw [Tree.size]; exact Nat.lt_succ_of_le (size_of_mem (Multiset.mem_coe.mp h))

structure Closed (S : Finset (Tree p σ)) (d : ℕ) : Prop where
  depth : ∀ a ∈ S, a.depth ≤ d
  sub : ∀ a ∈ S, ∀ u, a.gate.child u → u ∈ S
variable {S T : Finset (Tree p σ)}

lemma Closed.inc (h : Closed S d) {e} (he : d ≤ e) : Closed S e :=
  ⟨fun a ha => (h.depth a ha).trans he,h.sub⟩

lemma Closed.union (hs : Closed S d) (ht : Closed T d) : Closed (S ∪ T) d := by
  constructor
  · intro a ha; exact (mem_union.mp ha).elim (hs.depth _) (ht.depth _)
  · intro a ha u hu
    exact (mem_union.mp ha).elim
      (fun h => mem_union_left _ (hs.sub _ h _ hu))
      (fun h => mem_union_right _ (ht.sub _ h _ hu))

lemma Closed.adjoin (hs : Closed S d) (depth : a.depth ≤ d)
    (children : ∀ u, a.gate.child u → u ∈ S) : Closed (insert a S) d := by
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact depth
    · exact hs.depth _ hx
  · intro x hx u hu
    apply mem_insert_of_mem
    rcases mem_insert.mp hx with rfl|hx
    · exact children _ hu
    · exact hs.sub _ hx _ hu

lemma Tree.pack_rule (s : Finset (Tree p σ)) : (Tree.pack s).gate=.dis s ∨ s={Tree.pack s} := by
  rw [Tree.pack]
  split
  · next h => exact .inr (card_eq_one.mp h).choose_spec
  · left; rw [Tree.gate,Finset.toList_toFinset]

lemma Closed.pack (hs : Closed S d) (le : T ⊆ S) : Closed (insert (Tree.pack T) S) (d+1) := by
  have hl := hs.inc (Nat.le_succ d)
  unfold Tree.pack
  split
  · next h =>
    have ht := (card_eq_one.mp h).choose_spec
    rw [ht] at le
    rw [insert_eq_of_mem (singleton_subset_iff.mp le)]
    exact hl
  · refine hl.adjoin ?_ ?_
    · rw [Tree.depth]
      exact Nat.add_le_add_right (depth_le.mpr (fun _ hu => hs.depth _ (le (mem_toList.mp hu)))) _
    · intro u hu; exact le (mem_toList.mp (List.mem_toFinset.mp hu))

lemma Closed.md (hs : Closed S d) (le : names l ⊆ S) (r : ZMod p) :
    Closed (insert (Tree.modName r (bag l)) S) (d+1) := by
  have sub (u : Tree p σ) (hu : u ∈ (bag l).toList) : u ∈ S :=
    le (names_bag.mpr (Multiset.mem_toList.mp hu))
  refine (hs.inc (Nat.le_succ d)).adjoin ?_ ?_
  · rw [Tree.modName,Tree.depth]
    exact Nat.add_le_add_right (depth_le.mpr (fun _ hu => hs.depth _ (sub _ hu))) _
  · intro u hu; exact sub _ (Multiset.mem_coe.mp hu)

def Tree.ok (a : Tree p σ) := Closed a.pool a.depth ∧ a.name ∈ a.pool ∧ a.pool.card ≤ a.size
def Good (l : Script p σ) :=
  Closed (forest l) (depth l) ∧ names l ⊆ forest l ∧ (forest l).card ≤ size l

theorem compiled (l : Script p σ) : Good l := by
  induction l using Tree.rec_1 (motive_1:=Tree.ok)
  case var x =>
    unfold Tree.ok
    rw [Tree.pool,Tree.name,Tree.depth,Tree.size]
    exact ⟨⟨by simp [Tree.depth],by simp [Tree.gate,Gate.child]⟩,by simp,by simp⟩
  case extra x =>
    unfold Tree.ok
    rw [Tree.pool,Tree.name,Tree.depth,Tree.size]
    exact ⟨⟨by simp [Tree.depth],by simp [Tree.gate,Gate.child]⟩,by simp,by simp⟩
  case neg a h =>
    unfold Tree.ok
    rw [Tree.pool,Tree.name,Tree.depth,Tree.size]
    have hd : a.name.neg.depth ≤ a.depth := by rw [Tree.depth]; exact h.1.depth _ h.2.1
    exact ⟨h.1.adjoin hd (by
      intro t ht
      rw [show t=a.name from ht]
      exact h.2.1),mem_insert_self _ _,(card_insert_le _ _).trans (Nat.add_le_add_right h.2.2 _)⟩
  case dis s h =>
    unfold Tree.ok
    rw [Tree.pool,Tree.name,Tree.depth,Tree.size]
    exact ⟨h.1.pack h.2.1,mem_insert_self _ _,
      (card_insert_le _ _).trans (Nat.add_le_add_right h.2.2 _)⟩
  case md r s h =>
    unfold Tree.ok
    rw [Tree.pool,Tree.name,Tree.depth,Tree.size]
    exact ⟨h.1.md h.2.1 r,mem_insert_self _ _,
      (card_insert_le _ _).trans (Nat.add_le_add_right h.2.2 _)⟩
  case nil =>
    unfold Good
    rw [forest]
    exact ⟨⟨by simp,by simp⟩,by simp [names],by simp⟩
  case cons a s h g =>
    unfold Good
    rw [forest,depth_cons,names,List.map_cons,List.toFinset_cons]
    refine ⟨(h.1.inc (le_max_left _ _)).union (g.1.inc (le_max_right _ _)),?_,?_⟩
    · exact insert_subset (mem_union_left _ h.2.1)
        (Subset.trans g.2.1 subset_union_right)
    · rw [size,List.map_cons,List.sum_cons]
      exact (card_union_le _ _).trans (Nat.add_le_add h.2.2 g.2.2)
end ModTree
