/-
  ChemLean formalization artifact — TH-000130
  "Complex-Balanced Equilibria and the Logarithmic Lyapunov Function" (CBLYAP)

  Model: a pair-refined reversible mass-action network on `Fin n` species with `Fin m`
  reaction pairs.  Each flux is written in log-linear (mass-action) form
  `R = k * prod_i c_i ^ a_i`, represented as `exp (log k + sum_i a_i * log c_i)` so that
  log-ratio identities (the algebraic core of complex balance) are provable.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Stoichiometry

namespace CBLYAP

open Finset

/-- Logarithmic relative-entropy summand `x * (log x - log xs - 1) + xs`, the `i`-th term
of the Lyapunov function of the card.  It is nonnegative on the positive orthant and
vanishes exactly at `x = xs`. -/
noncomputable def relEntropy (x xs : ℝ) : ℝ := x * (Real.log x - Real.log xs - 1) + xs

/-- The logarithmic Lyapunov function
`V(c) = sum_i [c_i (log c_i - log c_i^* - 1) + c_i^*]` of the card. -/
noncomputable def lyapunov {n : ℕ} (cs c : Fin n → ℝ) : ℝ :=
  ∑ i, relEntropy (c i) (cs i)

/-- Mass-action flux in log-linear form, `R = exp (log k + sum_i a_i log c_i)`. -/
noncomputable def flux {n : ℕ} (k : ℝ) (a c : Fin n → ℝ) : ℝ :=
  Real.exp (Real.log k + ∑ i, a i * Real.log (c i))

/-- A reversible mass-action network refined into reaction pairs: reaction `r` carries
forward rate constant `kForward r`, reverse rate constant `kReverse r`, and the source /
target exponent vectors `expForward r` / `expReverse r` (kinetic orders). -/
structure MassActionNetwork (n m : ℕ) where
  /-- Forward rate constant of each reaction pair. -/
  kForward : Fin m → ℝ
  /-- Reverse rate constant of each reaction pair. -/
  kReverse : Fin m → ℝ
  /-- Kinetic-order vector of the forward reaction. -/
  expForward : Fin m → Fin n → ℝ
  /-- Kinetic-order vector of the reverse reaction. -/
  expReverse : Fin m → Fin n → ℝ
  /-- Positivity of the forward rate constants. -/
  kForward_pos : ∀ r, 0 < kForward r
  /-- Positivity of the reverse rate constants. -/
  kReverse_pos : ∀ r, 0 < kReverse r

namespace MassActionNetwork

variable {n m : ℕ} (N : MassActionNetwork n m)

/-- Forward mass-action flux vector `R^+_r(c)`. -/
noncomputable def forwardFlux (c : Fin n → ℝ) : Fin m → ℝ :=
  fun r => CBLYAP.flux (N.kForward r) (N.expForward r) c

/-- Reverse mass-action flux vector `R^-_r(c)`. -/
noncomputable def reverseFlux (c : Fin n → ℝ) : Fin m → ℝ :=
  fun r => CBLYAP.flux (N.kReverse r) (N.expReverse r) c

/-- Net stoichiometric vector of reaction pair `r`, as the kernel's
`ChemLean.Kernel.ReactionStoichiometry` (products positive, reactants negative). -/
def netStoichiometry (r : Fin m) : ChemLean.Kernel.ReactionStoichiometry (Fin n) where
  coeff := fun i => N.expReverse r i - N.expForward r i

/-- Mass-action velocity field `c_dot_i = sum_r (R^+_r - R^-_r) * nu_{r,i}`. -/
noncomputable def velocity (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ r, (N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i

/-- Pair balance at the reference state `cs`: every reaction pair is individually in
balance, `R^+_r(cs) = R^-_r(cs)`.  For a pair-refined network this is exactly the
complex-balance (detailed-balance) condition at `cs`. -/
def PairBalanced (cs : Fin n → ℝ) : Prop := ∀ r, N.forwardFlux cs r = N.reverseFlux cs r

end MassActionNetwork

end CBLYAP
