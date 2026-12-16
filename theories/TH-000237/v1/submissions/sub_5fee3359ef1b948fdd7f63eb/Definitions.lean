import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Units
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

/-!
# Twisted intramolecular charge transfer in a constrained two-state network:
definitions (TH-000237)

This file fixes the agent-specified model used in the theory card.  `Q` is an
abstract torsional configuration type; `step` is an explicit elementary
torsional move; `D_agg` and `D_sol` are accessible torsional domains with
`D_agg ⊆ D_sol`; and `Θ` is the CT-forming region.  A torsional path inside a
domain is a reflexive-transitive chain of `step` moves whose vertices all lie
in that domain.  The CT rate has the finite-barrier form
`k_CT(D) = A * exp(-G(D) / (R * T))`, built by reusing the shared kernel
`ChemLean.Kernel.ArrheniusInterface`.  The LE-state emission yield is
`Y_LE = k_r / (k_r + k_nr + k_CT)`.

Units convention: rates are in inverse seconds (`s⁻¹`), barriers are molar
activation free energies (`J/mol`), `R` is the molar gas constant used by the
kernel `PhysicalConstants` record, and temperature is in kelvin.  The torsional
coordinate and the torsional configuration type carry no units.  Population
yields are dimensionless.  No thermodynamic standard state is used.
-/

namespace TICT

open ChemLean.Kernel

noncomputable section

/-- Two accessible torsional domains with the card's inclusion
`D_agg ⊆ D_sol`. -/
structure AccessibleDomains (Q : Type*) where
  D_agg : Set Q
  D_sol : Set Q
  subset : D_agg ⊆ D_sol

/-- A torsional path inside a domain: the starting configuration lies in `D`
and the path is a reflexive-transitive chain of elementary torsional moves,
every vertex of which lies in `D`.  The endpoint membership is proved as
`pathWithin_end_mem`, not assumed by the definition. -/
def PathWithin {Q : Type*} (step : Q → Q → Prop) (D : Set Q) (q q' : Q) : Prop :=
  q ∈ D ∧ Relation.ReflTransGen (fun a b => step a b ∧ a ∈ D ∧ b ∈ D) q q'

/-- Reachability of the CT-forming region from `q` by a torsional path inside
`D`. -/
def ReachesCT {Q : Type*} (step : Q → Q → Prop) (Θ : Set Q) (D : Set Q) (q : Q) : Prop :=
  ∃ θ, θ ∈ Θ ∧ PathWithin step D q θ

/-- No torsional path inside `D` reaches the CT-forming region. -/
def NoCTPath {Q : Type*} (step : Q → Q → Prop) (Θ : Set Q) (D : Set Q) : Prop :=
  ∀ q, ¬ ReachesCT step Θ D q

/-- The shared kernel Arrhenius interface for a specified barrier height `G`.
The pre-exponential factor `A` and all physical constants (including `R`) are
shared; only the barrier height varies with the torsional domain. -/
def barrierInterface (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (G : ℝ) :
    ArrheniusInterface where
  constants := C
  A := A
  A_pos := hA
  Ea := G

/-- The finite-barrier rate `k(G) = A * exp(-G / (R * T))`, built from the
shared kernel `ArrheniusInterface.rateConstant`. -/
def kFromBarrier (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T G : ℝ) : ℝ :=
  (barrierInterface C A hA G).rateConstant T

/-- Domain-dependent CT rate `k_CT(D) = k(G(D))`, where `G : Set Q → ℝ`
assigns the activation free energy `G‡(D)` to each accessible domain. -/
def kCT {Q : Type*} (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) : ℝ :=
  kFromBarrier C A hA T (G D)

/-- The LE-state emission yield `Y_LE = k_r / (k_r + k_nr + k_CT)`. -/
def emissionYield (k_r k_nr k_CT : ℝ) : ℝ :=
  k_r / (k_r + k_nr + k_CT)

/-- Units and reference convention for the constrained two-state network,
reusing the shared kernel `ChemLean.Kernel.Units.QuantityConvention`. -/
def networkConvention : QuantityConvention where
  symbol := "Q, D_agg, D_sol, Θ, q; A, R, T_temp, G‡; k_r, k_nr, k_CT"
  unit := "rates s⁻¹; barriers J/mol; temperature K; torsional configuration unitless"
  reference := "agent-specified constrained LE–CT torsional network"

end

end TICT
