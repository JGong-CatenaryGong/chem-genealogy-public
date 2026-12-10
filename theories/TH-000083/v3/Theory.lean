/-
  ChemLean — Zero-Differential-Overlap semiempirical methods (TH-000083).

  零微分重叠半经验方法.

  The card describes semiempirical molecular-orbital methods that solve the
  Roothaan–Hall equations while neglecting classes of two-electron integrals
  and fitting the remaining parameters to experimental data.  The artifact
  formalizes the integral-neglect content of the card.  A two-electron
  integral table is a real-valued function
  `I : AO → AO → AO → AO → ℝ` in chemist's notation `I μ ν λ σ = (μν|λσ)`,
  and `atom : AO → Atom` assigns each AO to its atom.

  Definitions (`Definitions.lean`):

  * `ChemLean.ZDO.zdo` — full zero-differential-overlap truncation: the
    differential overlap `φ_μ φ_ν` is set to zero for `μ ≠ ν`, so an
    integral survives only when `μ = ν` and `λ = σ`;
  * `ChemLean.ZDO.cndo` — CNDO, which applies ZDO throughout;
  * `ChemLean.ZDO.nddo` — NDDO, which neglects differential overlap only
    for AO pairs on different atoms;
  * `ChemLean.ZDO.indo` — INDO, full ZDO plus selected one-center exchange
    integrals `(μν|μν)`;
  * `ChemLean.ZDO.Scheme`, `ChemLean.ZDO.SemiempiricalMethod`,
    `ChemLean.ZDO.MethodModel` — CNDO/INDO/NDDO and MNDO/AM1/PM3.

  Card-facing results (`Statements.lean`):

  * `ChemLean.ZDO.zdo_reduces_to_coulomb` — full ZDO keeps only
    Coulomb-type integrals `(μμ|λλ)`, i.e. it reduces the surviving
    two-electron integrals to Coulomb-type terms;
  * `ChemLean.ZDO.nddo_support_at_most_two_centers`,
    `nddo_retains_one_center`, `nddo_retains_two_center_coulomb`,
    `nddo_neglects_multi_center` — NDDO retains all one-center and
    two-center Coulomb integrals and neglects all three-center and
    four-center integrals;
  * `ChemLean.ZDO.nddo_retains_zdo`,
    `ChemLean.ZDO.zdo_neglects_of_nddo_neglects` — the NDDO scheme is
    strictly milder than full ZDO;
  * `ChemLean.ZDO.nddo_after_zdo`, `ChemLean.ZDO.zdo_after_nddo` — the
    compositional form of the hierarchy: NDDO leaves a ZDO-truncated table
    unchanged, and ZDO of an NDDO-truncated table is the original ZDO table;
  * `ChemLean.ZDO.indo_retains_one_center_exchange`,
    `ChemLean.ZDO.indo_retains_exchange_where_cndo_neglects`,
    `ChemLean.ZDO.indo_eq_cndo_outside_exchange` — INDO retains selected
    one-center exchange integrals and otherwise agrees with CNDO;
  * `ChemLean.ZDO.mndo_am1_pm3_use_nddo`,
    `ChemLean.ZDO.method_uses_nddo_truncation` — MNDO, AM1 and PM3 all use
    NDDO;
  * `ChemLean.ZDO.zdo_nddo_classification` — the combined ZDO/NDDO
    characterization (primary declaration).

  Concrete nontriviality checks (`Proofs/Examples.lean`) instantiate the
  theorems on the AO type `ℕ` with `atom n = n / 2` and the unit integral
  table: ZDO drops the exchange integral `(01|01)` while NDDO retains it;
  NDDO drops the three-center integral `(01|24)` and the four-center
  integral `(02|46)`; INDO retains the selected exchange integral
  `(01|01)` that CNDO drops.

  The SCF solution of the Roothaan–Hall equations, explicit integral
  formulas and numerical semiempirical parameters are outside the card's
  mathematical statement and are not formalized here.

  Theory Card: TH-000083 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs
import Proofs.Examples
