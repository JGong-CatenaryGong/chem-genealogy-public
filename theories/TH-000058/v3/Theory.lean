/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  (Slater型与Gaussian型基函数)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh): 分子轨道按以原子为中心的有限基组展开。Slater型轨道形如
  $\chi=Nr^{n-1}e^{-\zeta r}Y_{l}^{m}(\theta,\phi)$，n为主量子数，ζ为指数；Gaussian型轨道形如
  $g=Nx^{l}y^{m}z^{n}e^{-\alpha r^{2}}$，便于解析计算标准的分子单电子与双电子积分。单个GTO在核附近
  不能很好模仿STO，故采用收缩基组：STO-3G（每个STO用3个GTO拟合）、分裂价层6-31G（内层用6个GTO
  收缩成的一个函数，价层用3+1两个函数），以及加极化函数的6-31G*（重原子加d函数）或6-31G**
  （H再加p函数）。

  Theory Card (statement_en): Molecular orbitals are expanded in finite basis sets of atom-centered
  functions. A Slater-type orbital has the form $\chi = N r^{n-1}e^{-\zeta r}Y_{l}^{m}(\theta,\phi)$
  with principal quantum number n and exponent ζ; a Gaussian-type orbital has the form
  $g = N x^{l}y^{m}z^{n}e^{-\alpha r^{2}}$, which permits analytical evaluation of the standard
  molecular one- and two-electron integrals. Because a single GTO poorly mimics an STO near the
  nucleus, contracted sets are used: STO-3G (each STO fitted by 3 GTOs), split-valence 6-31G (core
  represented by one contracted function of 6 GTOs, valence by two functions of 3 and 1 GTOs), and
  polarization-augmented 6-31G* (d functions on heavy atoms) or 6-31G** (also p functions on H).

  Module layout / 模块结构:
  * `Definitions` — `stoRadial`, `sto`, `gto`, `gtoRadial`, `gauss1D`, `dist3`,
    `gtoCentered`, `stoCentered`, `BasisFunction`, `AtomCenteredBasis`, `expandMO`,
    `contractedGTO`, `contractedGauss1D`, `ContractedShell`, `PolarizationFunction`,
    `BasisSetSpec`, `Polarizes`, the named schemes `sto3GShell`, `g631`, `g631Star`,
    `g631StarStar`, and the kernel-reuse `basisConvention` (a `ChemLean.Kernel.QuantityConvention`);
  * `Proofs.Derivation` — radial slopes at the nucleus (cusp), the cusp mismatch theorems, the Gaussian
    product theorem and the closed-form one-dimensional s-type overlap integral;
  * `Proofs.Properties` — linearity of the MO expansion, uniqueness of the expansion coefficients
    under an explicit linear-independence hypothesis, linearity of contracted functions, and the
    `Polarizes` order on basis sets;
  * `Proofs.Checks` — concrete witnesses (non-vacuity / nontriviality checks);
  * `Proofs` — aggregates the three proof modules;
  * `Statements` — the card-level theorems, the primary one being
    `BASIS.sto_cusp_not_matched_by_single_gto`.

  Scope notes / 范围说明: the card's model class is the finite basis-set LCAO model. The card's
  qualitative phrase "a single GTO poorly mimics an STO near the nucleus" is formalized as the exact
  mismatch of radial slopes at the nucleus; no claim about the quality of a least-squares fit or about
  global approximation error is made. The card's statement that GTOs permit analytical evaluation of
  the standard one- and two-electron integrals is represented by the Gaussian product theorem and the
  closed-form one-dimensional s-type overlap integral, not by the full three-dimensional one- and
  two-electron integrals. The spherical-harmonic factor $Y_l^m(\theta,\phi)$ is kept as an
  uninterpreted function because no theorem uses its values. All extra hypotheses (positivity of the
  exponents, linear independence of the basis functions) appear as explicit theorem hypotheses and are
  recorded in `report.json.premise_gaps`.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0. The artifact imports the kernel
  module `ChemLean.Kernel.Units` and deliberately avoids the umbrella `Mathlib` module.
-/
import Statements
