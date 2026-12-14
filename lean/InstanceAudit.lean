import ModTree.Main

open ModFrege ModFrege.Ports ModTree
open scoped Classical
theorem every_variable_occurs {b q : ℕ} [Fact q.Prime] (hb : 2 ≤ b) (x : Edge b × ZMod q) :
    ∃ C ∈ formula (ZMod q) hb, (x, true) ∈ C := by
  refine ⟨PhaseCheck.someValue (ZMod q) x.1, ?_, ?_⟩
  · exact Or.inl ⟨x.1,rfl⟩
  · exact Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _,rfl⟩
theorem audit (p : ℕ) [Fact p.Prime] :
  ∃ q : ℕ, ∃ hq : q.Prime, q ≠ p ∧ q ≤ 3 ∧
   ∀ b : ℕ, ∀ h : GUEWindow.large ≤ b,
     let _ : Fact q.Prime := ⟨hq⟩
     let hb := GUEWindow.large_dim h
     let F := formula (ZMod q) hb
     (∀ x, ∃ C ∈ F, (x,true) ∈ C) ∧ Width F 3 ∧
     (∃ s : Finset (Finset (Lit (Edge b × ZMod q))),
        ↑s = F ∧ s.card ≤ 32 * Fintype.card (Edge b × ZMod q)) ∧
     (∀ v : Edge b × ZMod q → Bool, ∃ C ∈ F, ∀ l ∈ C, v l.1 ≠ l.2) ∧
     ∀ d : ℕ, 1 ≤ d → ∀ l : ProofText p b q,
       depth l ≤ d → Refutes F l →
       b < (48 * (p - 1) * ((size l).log2 + 2)) ^ (d*100) := by
   obtain ⟨q,hq,hne,hsmall,H⟩ := ModTree.for_every_prime p
   let _ : Fact q.Prime := ⟨hq⟩
   refine ⟨q,hq,hne,hsmall,?_⟩
   intro b h
   obtain ⟨s,t⟩ := H.1 b h
   exact ⟨every_variable_occurs _, s.width,
     ⟨clauses (ZMod q) _, clauses_eq _,s.count⟩, s.impossible,t⟩
#print axioms audit
