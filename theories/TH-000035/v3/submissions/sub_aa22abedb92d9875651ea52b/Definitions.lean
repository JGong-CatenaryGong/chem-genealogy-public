/-
  Quantum Yield (TH-000035) — model definitions.

  Theory Card (zh): 对有限个并联一阶衰变通道，设各通道速率 k_i 非负且总速率
  Σ_i k_i>0，第 i 个通道的量子产率定义为 k_i/Σ_j k_j。则严格有 Σ_i Φ_i=1。
  The statement is a conservation identity of the declared parallel first-order
  network; branching with reversible steps, bimolecular quenching or
  concentration-dependent pathways is outside the model.

  Reused shared-kernel concepts (kernel-1.0.0):
    * `ChemLean.Kernel.QuantityConvention` (ChemLean.Kernel.Units) records the
      symbol / unit / reference convention;
    * `ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife`
      (ChemLean.Kernel.Kinetics) is applied to the declared total rate;
    * `ChemLean.Kernel.DiscreteEnsemble` (ChemLean.Kernel.StatMech) provides
      the normalised-probability interface used by the optional bridge.
  No kernel concept is locally redefined.
-/
import ChemLean.Kernel.Units
import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.StatMech
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

open scoped BigOperators

namespace QuantumYield

/-! ### Shared-kernel convention -/

/-- Symbol, unit and reference-state convention of the declared network,
    recorded with the shared kernel `QuantityConvention`. -/
def yieldConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "Φ_i = k_i / Σ_j k_j"
  unit := "first-order rate constants k_i in one coherent inverse-time unit; Φ_i dimensionless"
  reference := "finite parallel first-order decay network of an excited-state population"

/-! ### Declared parallel first-order network -/

/-- A finite family of parallel first-order decay channels.  The card's two
    hypotheses are explicit fields (projections), not hidden typeclasses:
    `rate_nonneg : ∀ i, 0 ≤ rate i` and `total_pos : 0 < ∑ i, rate i`. -/
structure ParallelDecayNetwork (ι : Type*) [Fintype ι] where
  rate : ι → ℝ
  rate_nonneg : ∀ i, 0 ≤ rate i
  total_pos : 0 < ∑ i : ι, rate i

/-- Total decay rate $\sum_i k_i$ of the declared network. -/
noncomputable def totalRate {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) : ℝ :=
  ∑ i : ι, N.rate i

/-- Projection lemma: the card's strict positivity hypothesis holds for
    `totalRate`. -/
theorem totalRate_pos {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    0 < totalRate N := N.total_pos

/-- Quantum yield $\Phi_i = k_i / \sum_j k_j$ of channel `i`. -/
noncomputable def quantumYield {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : ℝ :=
  N.rate i / totalRate N

/-- The declared network has at least one channel: a positive total over an
    empty index set is impossible.  This is a derived fact, not an added
    hypothesis. -/
theorem index_nonempty {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    Nonempty ι := by
  rw [← Finset.univ_nonempty_iff]
  by_contra h
  have he : (Finset.univ : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hz : (∑ i : ι, N.rate i) = 0 := by
    change (Finset.univ : Finset ι).sum N.rate = 0
    rw [he]
    simp
  linarith [N.total_pos]

/-- The overall first-order half-life of the network is positive; reuses the
    kernel's `firstOrderHalfLife_pos` at the declared total rate. -/
theorem totalHalfLife_pos {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    0 < ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife (totalRate N) :=
  ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife_pos (totalRate_pos N)

end QuantumYield
