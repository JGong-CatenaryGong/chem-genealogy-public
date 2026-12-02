/-
  Theory TH-000124 — Canonical Partition Function and Thermodynamic Response
  (CANON, 正则系综配分函数与热力学响应)
  Statements module: the card-level results on a finite canonical ensemble.

  Theory Card (statement_en): For equilibrium states with energies `E_i`
  and `β = (k_B T)⁻¹`, define `Z(β) = ∑_i exp(-β E_i)` and
  `p_i = exp(-β E_i)/Z`.  Then
  `F = -k_B T ln Z`,
  `U = ⟨E⟩ = -∂_β ln Z`,
  `S = k_B(ln Z + β U) = -k_B ∑_i p_i ln p_i`, and
  `C_V = (∂U/∂T)_{V,N} = Var(E)/(k_B T²) ≥ 0`.
  The canonical probabilities uniquely maximize Gibbs entropy subject to
  normalization and `∑_i p_i E_i = U`.

  The statements below are the formal counterparts:

  * `freeEnergy_eq` — `F = -k_B T ln Z` at `T = 1/(k_B β)`;
  * `meanEnergy_eq_neg_deriv_logPartition` — `U = -∂_β ln Z`;
  * `entropy_eq_thermo` — `S = k_B(ln Z + β U)`;
  * `entropy_eq_gibbs` — `S = -k_B ∑_i p_i ln p_i`;
  * `heatCapacity_deriv` — `(∂U/∂T)_{V,N} = C_V` as a derivative at
    `T = 1/(k_B β)`, with the energy levels fixed;
  * `heatCapacity_eq_variance` — `C_V = Var(E)/(k_B T²)`;
  * `heatCapacity_nonneg` — `C_V ≥ 0`;
  * `canonical_maxEntropy` — the unique maximum-Gibbs-entropy
    characterization;
  * `canonical_response_identities` — the four response identities
    bundled, matching the card's conjunction.

  All results are conditional only on `β > 0`, `k_B > 0` (where the card
  uses a temperature), and the finite nonempty index type.  The card's
  "fixed energy levels when differentiating" is built in: every derivative
  is taken with the energy function `C.energy` held fixed.  The card's
  convergence qualifier is vacuous for finite `ι`, and there is no phase
  boundary in the finite model (`Z` is a finite sum of exponentials and is
  smooth and positive for all `β`).
-/
import Proofs

set_option maxHeartbeats 800000

namespace CANON

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Helmholtz free energy: `F = -k_B T ln Z` with `T = 1/(k_B β)`. -/
theorem freeEnergy_eq (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.freeEnergyAt C.beta =
      -kB * temperature kB C.beta * Real.log (C.partitionAt C.beta) :=
  C.freeEnergyAt_eq kB C.beta (ne_of_gt hk) (ne_of_gt C.beta_pos)

/-- `U = ⟨E⟩ = -∂_β ln Z`. -/
theorem meanEnergy_eq_neg_deriv_logPartition (C : Ensemble ι) :
    deriv (fun b => Real.log (C.partitionAt b)) C.beta =
      -(C.meanEnergyAt C.beta) :=
  (C.hasDerivAt_logPartitionAt C.beta).deriv

/-- `S = k_B(ln Z + β U)`. -/
theorem entropy_eq_thermo (C : Ensemble ι) (kB : ℝ) :
    C.thermoEntropyAt kB C.beta =
      kB * (Real.log (C.partitionAt C.beta) +
        C.beta * C.meanEnergyAt C.beta) := rfl

/-- `S = -k_B ∑_i p_i ln p_i`, so the thermodynamic entropy is exactly
    the Gibbs entropy of the canonical distribution. -/
theorem entropy_eq_gibbs (C : Ensemble ι) (kB : ℝ) :
    C.thermoEntropyAt kB C.beta =
      -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) :=
  C.thermoEntropy_eq_neg_sum kB C.beta

/-- The card's two entropy forms together:
    `S = k_B(ln Z + β U) = -k_B ∑_i p_i ln p_i`. -/
theorem entropy_identities (C : Ensemble ι) (kB : ℝ) :
    C.thermoEntropyAt kB C.beta =
        kB * (Real.log (C.partitionAt C.beta) +
          C.beta * C.meanEnergyAt C.beta) ∧
      C.thermoEntropyAt kB C.beta =
        -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) :=
  ⟨entropy_eq_thermo C kB, entropy_eq_gibbs C kB⟩

/-- `(∂U/∂T)_{V,N} = C_V`: differentiating the mean energy with respect to
    temperature at fixed energy levels gives the heat capacity. -/
theorem heatCapacity_deriv (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    HasDerivAt (fun T => C.meanEnergyOfTemperature kB T)
      (C.heatCapacityAt kB C.beta) (temperature kB C.beta) :=
  C.hasDerivAt_meanEnergy_temperature kB hk

/-- `C_V = Var(E)/(k_B T²)`: the heat capacity is the energy variance
    divided by `k_B T²`. -/
theorem heatCapacity_eq_variance (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.heatCapacityAt kB C.beta =
      C.varianceAt C.beta / (kB * (temperature kB C.beta) ^ 2) := rfl

/-- β-form of the fluctuation identity: `C_V = k_B β² Var(E)`. -/
theorem heatCapacity_eq_beta_form (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.heatCapacityAt kB C.beta = kB * C.beta ^ 2 * C.varianceAt C.beta :=
  C.heatCapacityAt_eq kB C.beta (ne_of_gt hk) (ne_of_gt C.beta_pos)

/-- `C_V ≥ 0`: the heat capacity is an exact nonnegative energy
    fluctuation. -/
theorem heatCapacity_nonneg (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    0 ≤ C.heatCapacityAt kB C.beta :=
  C.heatCapacityAt_nonneg kB C.beta hk C.beta_pos

/-- The canonical distribution is admissible for the maximum-entropy
    problem: normalized and of mean energy `U`. -/
theorem canonical_admissible (C : Ensemble ι) :
    (∀ i, 0 ≤ C.probAt C.beta i) ∧
      (∑ i : ι, C.probAt C.beta i = 1) ∧
      (∑ i : ι, C.probAt C.beta i * C.energy i = C.meanEnergyAt C.beta) :=
  C.canonical_admissible

/-- The canonical probabilities uniquely maximize the Gibbs entropy
    subject to `∑ q_i = 1` and `∑ q_i E_i = U`. -/
theorem canonical_maxEntropy (C : Ensemble ι) {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1)
    (hm : ∑ i : ι, q i * C.energy i = C.meanEnergyAt C.beta) :
    gibbsEntropyOf q ≤ C.gibbsEntropy C.beta ∧
      (gibbsEntropyOf q = C.gibbsEntropy C.beta ↔ q = C.probAt C.beta) :=
  C.canonical_maximizes_gibbsEntropy hq0 hq1 hm

/-- The card's four response identities and the nonnegative heat-capacity
    fluctuation bundled into one theorem. -/
theorem canonical_response_identities (C : Ensemble ι) (kB : ℝ) (hk : 0 < kB) :
    C.freeEnergyAt C.beta =
        -kB * temperature kB C.beta * Real.log (C.partitionAt C.beta) ∧
      deriv (fun b => Real.log (C.partitionAt b)) C.beta =
        -(C.meanEnergyAt C.beta) ∧
      C.thermoEntropyAt kB C.beta =
        -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) ∧
      HasDerivAt (fun T => C.meanEnergyOfTemperature kB T)
        (C.heatCapacityAt kB C.beta) (temperature kB C.beta) ∧
      0 ≤ C.heatCapacityAt kB C.beta :=
  ⟨freeEnergy_eq C kB hk, meanEnergy_eq_neg_deriv_logPartition C,
    entropy_eq_gibbs C kB, heatCapacity_deriv C kB hk,
    heatCapacity_nonneg C kB hk⟩

end CANON
