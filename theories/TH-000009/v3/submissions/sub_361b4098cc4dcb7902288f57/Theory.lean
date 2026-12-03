/-
  ChemRelation — formal relation between
  TH-000009 Marcus Theory (Marcus 反应理论) and
  TH-000043 Nernst Equation (Nernst 方程).

  Relation kind: `conditionalComposition`.
  Result status: `proved`.

  What is established / 建立的关系:
  under the explicit driving-force bridge `MarcusNernstBridge cell lam dG E`
  (`0 < λ`, `0 < n`, `dG = cell.deltaG E = -nFE`), the reaction isotherm
  `dG = ΔG° + RT ln Q`, and the standard-state bridge `ΔG° = -nF·E°`, the
  primary declaration `ChemRelation.Result` combines the two accepted
  interfaces:

  * the left endpoint's Marcus closed form
    `ΔG‡ = (λ + dG)²/(4λ)` and its potential reading
    `ΔG‡ = (λ - nFE)²/(4λ)`;
  * the right endpoint's Nernst equation
    `E = E° - (RT/nF)·ln Q` (`Nernst.nernst_equation`);
  * the composed form `ΔG‡ = (λ + ΔG° + RT·ln Q)²/(4λ)`;
  * the barrierless potential `E‡ = λ/(nF)` and the barrierless reaction
    quotient `Q‡ = exp((nF·E° - λ)/(RT))`, with
    `ΔG‡ = 0 ↔ E = E‡ ↔ Q = Q‡`.

  What is NOT claimed / 未声称:
  * no physical equivalence of the two theories and no derivation of one from
    the other; the relation is a conditional composition under an explicit,
    non-derivable bridge;
  * no identification of the reorganization energy λ with any Nernst
    parameter; λ remains an independent parameter (`barrierAtPotential_zero`
    and `no_potential_only_barrier_formula` show the Nernst data alone do not
    fix the Marcus barrier);
  * no claim that the Marcus barrierless point coincides with the
    electrochemical equilibrium `ΔrG = 0` (in fact `E‡ = λ/(nF) > 0` while
    equilibrium is `E = 0`);
  * no solvent dynamics, electronic coupling, nuclear tunneling,
    pre-exponential factor, Arrhenius rate, or non-equilibrium polarized-cell
    content; the right card explicitly excludes non-equilibrium cells.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` — source-annotated interface copy of TH-000009
    (submission `sub_74f1ce7fdc544f693e53995d`, commit
    `e636a2bc960f86c0aaafae0e7c6da33c32d2b975`), including
    `Marcus.activationRelation`, `Marcus.barrier_eq_zero_iff`,
    `Marcus.normalRegion` and `Marcus.invertedRegion`;
  * `Proofs.RightInterface` — source-annotated interface copy of TH-000043
    (submission `sub_b17d1c5697bfb7b7ed0c7759`, commit
    `60950bedacb6d06b6e921447c2149b385904b980`), including
    `Nernst.nernst_equation`, `Nernst.potential`, `Nernst.deltaG_neg_div`
    and `Nernst.deltaG_injective`;
  * `Definitions` — `MarcusNernstBridge`, `barrierAtPotential`,
    `barrierAtQuotient`, `barrierlessPotential`, `barrierlessQuotient`,
    `standardDrivingForce`;
  * `Proofs` — the real algebra of the composition, the barrierless
    potential/quotient, the equilibrium comparison, the normal/inverted
    region translation, and the no-potential-only-formula negative result;
  * `Statements` — primary declaration `ChemRelation.Result` and the
    concrete witnesses in `ChemRelation.Examples`.

  Both accepted artifacts declare module `Theory`, so they cannot be imported
  simultaneously without a module-name clash.  Relation discipline v2 section
  3 permits the source-annotated interface copies used here; the copied
  declaration names, signatures, statements and proof texts are unchanged.
  One structural closure line is added after the copied `Proofs/Basic.lean`
  because the accepted module leaves `namespace Nernst` open at end-of-file;
  it changes no declaration.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No blanket `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide`, or `unsafe`.
-/
import Statements
