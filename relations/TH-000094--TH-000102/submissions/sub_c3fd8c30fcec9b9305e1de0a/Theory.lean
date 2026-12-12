/-
  TH-000094 ⟷ TH-000102 — 关系工件入口 / relation artifact entry point
  `Theory.lean`：主结果的汇总与关系摘要。
-/
import Proofs

noncomputable section

namespace ChemRelation

/-- 主声明：关系结论（`conditionalComposition`）。
    Primary declaration: the relation result (`conditionalComposition`). -/
theorem Result_proof (k : ℤ) (ne nm : ℤ) (hbar g : ℝ) (n : ℕ) (t : ℝ) :
    Result k ne nm hbar g n t :=
  excitation_exchange_composes k ne nm hbar g n t

/-- 汇总包：桥接恒等 + 计数守恒 + 占比转移 + 左理论布居归一与劈裂。
    Bundle: bridge identity + count conservation + fraction shift + the left side's
    population normalisation and splitting. -/
theorem composed_bundle (k : ℤ) (ne nm : ℤ) (hbar g : ℝ) (n : ℕ) (t : ℝ)
    (hk : 0 < k) (hden : 0 < (ne : ℝ) + (nm : ℝ)) (hhbar : 0 < hbar) (hg : 0 < g) :
    twoChannel k ne nm = exchange k (ne, nm) ∧
    exchangeSum (exchange k (ne, nm)) = exchangeSum (ne, nm) ∧
    JC.excitedProb g n t + JC.groundProb g n t = 1 ∧
    0 < JC.spectralSplitting hbar g n := by
  have h := Result_proof k ne nm hbar g n t hk hden hhbar hg
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- 关系摘要 / relation summary -/
def theory_summary : String :=
  "TH-000094 (Jaynes–Cummings dressed states) and TH-000102 (Manley–Rowe photon fluxes) " ++
  "compose on a shared excitation-bookkeeping model: Manley–Rowe's three-wave cascade " ++
  "with the second pump frozen (n₂ = 0) is exactly the two-channel emitter ⇄ mode " ++
  "exchange of the Jaynes–Cummings invariant subspace, so the Manley–Rowe sum invariant " ++
  "transports to conservation of the total excitation count, the transferred fraction is " ++
  "k/(n_e+n_m), and the Jaynes–Cummings population normalisation and 2ℏg√(n+1) splitting " ++
  "are the continuous counterparts. The composition needs exact resonance: off resonance " ++
  "the exchanged energy (ω_mode − ω_atom)k is nonzero, mirroring the right side's " ++
  "mismatch condition, while detuned Jaynes–Cummings (mixing and generalised splitting) " ++
  "is outside both artifacts."

end ChemRelation
