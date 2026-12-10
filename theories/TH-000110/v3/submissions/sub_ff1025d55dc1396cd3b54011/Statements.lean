/-
  TH-000110 — statement summary (documentation module).

  陈述模块（说明性）：Euler 关系、`G = Σ μ n`、Gibbs–Duhem 方程。
-/
import Definitions
import Proofs

open ChemLean.Kernel
open scoped BigOperators

namespace EulerGD

/-- Euler's identity `U = T S − p V + Σ_i μ_i n_i`. -/
theorem euler_identity_statement {N : ℕ} {U : State N → ℝ} {T p : State N → ℝ}
    {mu : Fin N → State N → ℝ} (hhom : HomogeneousOne U)
    (hray : ∀ x, HasDerivAt (fun lam : ℝ => U (lam • x)) (eulerRHS T p mu x) 1)
    (x : State N) : U x = T x * entropy x - p x * volume x + ∑ i, mu i x * amount i x :=
  euler_identity hhom hray x

/-- Gibbs free energy equals the chemical-potential sum. -/
theorem gibbs_energy_statement (st : ThermoState) (hp : ThermodynamicPotentials st)
    (muSum : ℝ) (hEulerU : st.U = st.T * st.S - st.P * st.V + muSum) : st.G = muSum :=
  gibbs_energy_equals_mu_sum st hp muSum hEulerU

end EulerGD
