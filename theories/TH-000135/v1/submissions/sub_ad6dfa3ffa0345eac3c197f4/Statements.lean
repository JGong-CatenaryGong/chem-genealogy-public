import Definitions
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Order.Basic

namespace ZimmBragg

open Asymptotics Filter

/-- The characteristic polynomial in the explicit form stated on the card.
理论卡所述显式形式的特征多项式。 -/
abbrev TransferMatrixCharacteristicStatement (σ s : ℝ) : Prop :=
  (transferMatrix σ s).charpoly =
    Polynomial.X ^ 2 - Polynomial.C (1 + s) * Polynomial.X +
      Polynomial.C (s * (1 - σ))

/-- Strict positivity, simplicity, and modulus dominance of the Perron root.
Perron 根的严格正性、单重性和模优势。 -/
abbrev PerronDominanceStatement (σ s : ℝ) : Prop :=
  0 < lambdaMinus σ s ∧ lambdaMinus σ s < lambdaPlus σ s ∧
    |lambdaMinus σ s| < |lambdaPlus σ s| ∧ 1 < lambdaPlus σ s

/-- The finite-chain expansion is a hypothesis on boundary data, not a definition of an arbitrary $Z$.
有限链展开是关于边界数据的假设，而不是把任意 $Z$ 定义为该式。 -/
abbrev PartitionFunctionExpansionStatement
    (σ s Cplus Cminus : ℝ) (Z : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Z N = spectralPartitionFunction σ s Cplus Cminus N

/-- The bounded $O(1)$ logarithmic correction at infinity.
无穷远处有界的 $O(1)$ 对数修正。 -/
abbrev LogCorrectionBigOStatement
    (σ s : ℝ) (Z : ℕ → ℝ) : Prop :=
  (fun N : ℕ => Real.log (Z N) - (N : ℝ) * Real.log (lambdaPlus σ s)) =O[atTop]
    (fun _ : ℕ => (1 : ℝ))

/-- The thermodynamic-limit free energy per residue.
热力学极限下的每残基自由能。 -/
abbrev FreeEnergyLimitStatement
    (σ s kB temperature : ℝ) (Z : ℕ → ℝ) : Prop :=
  Tendsto (freeEnergyPerResidue kB temperature Z) atTop
    (nhds (-(kB * temperature) * Real.log (lambdaPlus σ s)))

end ZimmBragg
