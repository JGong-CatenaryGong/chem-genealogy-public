/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Root module of the formalization artifact.

  Theory Card (statement_en): For a finite grid, a finite list of biased
  windows, an exponential law `ExpLaw` satisfying positivity and
  `exp x = 1 ↔ x = 0`, `β ≠ 0`, and a normalized WHAM solution `S` with
  offsets `C`, multiplying the probability density by `exp (-β C)` leaves
  total mass one if and only if `C = 0`.  Thus normalization determines the
  additive gauge of the WHAM free energies but not their absolute zero.

  Scope: the card declares no formal premises.  The artifact formalizes
  the finite-grid bias-only WHAM model declared in the card's source
  (`Theories/WHAM/Core.lean`): harmonic windows with positive counts and
  nonnegative histograms, the bias-only binned self-consistent equations,
  a normalized solution, and the additive gauge shift.  The main theorem
  is the algebraic normalization identity.  It is not a proof that the
  self-consistent iteration converges for every data set, and it asserts
  no chemical mechanism, statistical error bound, or free-energy
  reconstruction quality.

  Module layout:
  * `Definitions` — `ExpLaw`, `realExpLaw`, `Window`, `biasEnergy`,
    `sumMap`, `histogramSum`, `denominator`, `gridIntegral`,
    `BiasOnlySolution`, `WhamSolution`, `gaugeShift`, `rescaledPmf`,
    `normalizationConstant`.
  * `Proofs/Core` — finite-sum algebra, denominator positivity, exponential
    identities, gauge covariance, and the normalization iff.
  * `Proofs/Witness` — a concrete two-window, two-point normalized WHAM
    solution with nonconstant density and the gauge mass checks.
  * `Statements` — the card-level normalization identity and immediate
    gauge corollaries.
-/
import Definitions
import Proofs
import Statements
