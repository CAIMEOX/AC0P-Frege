import ModTree.Compile
import GUEWindow.Main

/-! Unconditional size lower bounds on written formulas and line lists. -/
noncomputable section
namespace ModTree
open ModFrege ModFrege.Ports
variable {p q b d r : ℕ} [Fact p.Prime] [Fact q.Prime]

abbrev ProofText (p b q : ℕ) := Script p (Edge b × ZMod q)

theorem quantitative (diff : p≠q) (few : q≤3) (large : GUEWindow.large ≤ b)
    (hd : 1≤d) {l : ProofText p b q} (bound : depth l ≤ d)
    (refute : Refutes (formula (ZMod q) (GUEWindow.large_dim large)) l) :
    b < (48*(p-1)*((size l).log2+2))^(d*100) := by
  obtain ⟨G,hG,hs⟩ := refute.compile bound
  exact (GUEWindow.modular diff few large).proof hd hs hG

theorem exponential (diff : p≠q) (few : q≤3) (large : GUEWindow.large ≤ b)
    (hd : 1≤d) (room : (48*(p-1)*(r+2))^(d*100) ≤ b)
    {l : ProofText p b q} (bound : depth l ≤ d)
    (refute : Refutes (formula (ZMod q) (GUEWindow.large_dim large)) l) :
    2^r < size l := by
  obtain ⟨G,hG,hs⟩ := refute.compile bound
  exact (GUEWindow.exponential diff few large hd room hG).trans_le hs

theorem superpoly (diff : p≠q) (few : q≤3) (hd : 1≤d) (c k : ℕ) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b ≥ b₀, ∀ hb : 2 ≤ b, ∀ l : ProofText p b q,
      depth l ≤ d → Refutes (formula (ZMod q) hb) l →
        c*(Fintype.card (Edge b × ZMod q)+2)^k < size l := by
  obtain ⟨n,hn,all⟩ := GUEWindow.superpoly diff few hd c k
  refine ⟨n,hn,fun b hb h l hd hr => ?_⟩
  obtain ⟨G,hG,hs⟩ := hr.compile hd
  exact (all b hb h hG).trans_le hs

/-- The same q and the same explicit CNF family work for every fixed
depth and every polynomial. The quantitative bound allows depth to vary. -/
def AtPrime (p q : ℕ) [Fact q.Prime] : Prop :=
  (∀ b : ℕ, ∀ large : GUEWindow.large ≤ b,
    ModFrege.Bound p q (GUEWindow.large_dim large) ∧
    ∀ d ≥ 1, ∀ l : ProofText p b q, depth l ≤ d →
      Refutes (formula (ZMod q) (GUEWindow.large_dim large)) l →
        b < (48*(p-1)*((size l).log2+2))^(d*100)) ∧
  (∀ d ≥ 1, ∀ c k : ℕ, ∃ b₀ : ℕ, 2 ≤ b₀ ∧
    ∀ b ≥ b₀, ∀ hb : 2 ≤ b, ∀ l : ProofText p b q, depth l ≤ d →
      Refutes (formula (ZMod q) hb) l →
        c*(Fintype.card (Edge b × ZMod q)+2)^k < size l)

theorem at_prime (diff : p≠q) (few : q≤3) : AtPrime p q := by
  constructor
  · intro b large
    exact ⟨GUEWindow.modular diff few large,
      fun _ hd _ hl h => quantitative diff few large hd hl h⟩
  · exact fun _ hd c k => superpoly diff few hd c k

theorem for_every_prime (p : ℕ) [Fact p.Prime] :
    ∃ q : ℕ, ∃ hq : q.Prime, q≠p ∧ q≤3 ∧ @AtPrime p q ⟨hq⟩ := by
  obtain ⟨q,hq,diff,few,_⟩ := GUEWindow.for_every_prime p
  let _ : Fact q.Prime := ⟨hq⟩
  exact ⟨q,hq,diff,few,at_prime diff.symm few⟩

end ModTree
