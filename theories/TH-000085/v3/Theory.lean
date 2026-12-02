/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Root module of the formalization artifact.

  Theory Card (statement_zh): 分子力学把分子视为经典原子体系,原子间以经验
  力场相互作用,总势能(位阻能)为
  V=∑_bonds ½k_r(r−r₀)²+∑_angles ½k_θ(θ−θ₀)²+∑_torsions (V_n/2)[1+cos(nφ−γ)]
  +∑_{i<j}^{nonbonded}[A/r^12−B/r^6+q_iq_j/(4πε₀r)],
  包括谐振键伸缩与键角弯曲项、余弦扭转项,以及仅对力场非键排除规则所允许
  原子对计算的 van der Waals 与静电项。对核坐标极小化 V 即得平衡几何构型
  与位阻能;不显式处理电子自由度。

  Theory Card (statement_en): Molecular mechanics treats a molecule as a
  classical system of atoms interacting through an empirical force field
  with total potential (steric) energy
    V = Σ_bonds ½k_r(r−r₀)² + Σ_angles ½k_θ(θ−θ₀)²
      + Σ_torsions (V_n/2)[1+cos(nφ−γ)]
      + Σ_{i<j}^{nonbonded} [A_ij/r_ij^12 − B_ij/r_ij^6 + q_iq_j/(4πε₀ r_ij)],
  comprising harmonic bond-stretching and angle-bending terms, a cosine
  torsional term, and van der Waals plus electrostatic terms only for atom
  pairs allowed by the force field's nonbonded exclusion rules.  Minimizing
  V with respect to the nuclear coordinates gives an equilibrium geometry
  and the steric energy; no electronic degrees of freedom are treated
  explicitly.

  Module layout:
  * `Definitions` — the classical force-field model `ForceField` (bonded
    parameters, torsional parameters, Lennard-Jones and Coulomb constants,
    the explicit `nonbonded` allowed-pair set encoding the exclusion
    rule), the geometric quantities `cosAngle`/`bondAngle` and
    `cosTorsion`/`torsionAngle` (arccos convention), the four term classes
    `bondTerm`/`angleTerm`/`torsionTerm`/`nonbondedPairEnergy` with their
    sums, the total `stericEnergy`, the coordinate displacement
    `updateCoord`, and `IsEquilibriumGeometry` (all `3|ι|` coordinate
    derivatives vanish).
  * `Proofs.Terms` — per-term algebra: nonnegativity of the harmonic and
    cosine terms, the Lennard-Jones well-depth bound
    `A/r^12 − B/r^6 ≥ −B²/(4A)` (complete the square), Coulomb
    nonnegativity for like-signed charges, exact attainment of the
    per-term minima, dependence of `V` on the nuclear coordinates only
    (`stericEnergy_congr`), and the exclusion-rule lemmas.
  * `Proofs.Calculus` — Fermat's interior-extremum lemma
    (`hasDerivAt_eq_zero_of_isLocalMin`, a genuine one-sided-limit proof),
    continuity of the coordinate displacement, the pullback of local
    minima to coordinate slices, and the equilibrium theorem
    `isEquilibrium_of_isLocalMin`; plus differentiability of the distance
    slice away from coincident atoms.
  * `Proofs` — the global-minimization theorem `isGlobalMin_stericEnergy`
    (a geometry minimizing every term is a global minimizer and the
    steric energy is `−∑_p B²/(4A_p)`), assembled from the per-term
    bounds by finite-sum monotonicity.
  * `Statements` — the card sentence as a bundled theorem
    `minimization_gives_equilibrium_geometry`, and the concrete
    non-triviality witnesses in `MM.Examples`: a two-atom model whose
    minimizer is provably differentiable and hence an equilibrium
    geometry with steric energy exactly `−1`; the exclusion witness
    (`0 ≠ −1` when the pair is excluded); and a four-atom model with all
    four term classes simultaneously minimized, global minimum with
    steric energy exactly `−1/27`.

  Reused kernel interface: none — kernel-1.0.0 provides no force-field /
  steric-energy interface, so no kernel module is imported and every
  local definition is registered in manifest.json under
  `provisional_definitions`.  The model is theory-specific (MM force
  fields such as MMFF94s), not a cross-theory foundational concept, so
  `kernel_gaps` is left empty.

  Scope notes: the parameter sign conventions (positive harmonic and LJ
  constants, nonnegative torsional amplitudes) are explicit
  `ForceField` fields and recorded in report.json as model assumptions;
  the like-signed-charge hypothesis `hc` is exactly what makes the
  classical energy bounded below, and the coordinate-differentiability
  hypotheses of the equilibrium theorem are discharged for the concrete
  witness and recorded as conditional for the general statement.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0,
  matching the task payload.  Imports are minimal mathlib modules; the
  umbrella `Mathlib` module is not imported.
-/
import Statements
