import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Bridge Premise and Symbol-Mapping Definitions

Relation artifact between:

* **Left (TH-000266, `NPT`)**: Isothermal–Isobaric Enthalpy Response and Fluctuations
  (`NPT.FiberedNPT`, `NPT.FiberedNPT.heatCapacityP`, `NPT.FiberedNPT.varEnthalpy`,
  `NPT.FiberedNPT.meanEnthalpy`, `NPT.FiberedNPT.nptDelta`, `NPT.inverseTemperature`,
  and the accepted theorems `NPT.npt_fluctuation_response`,
  `NPT.npt_fluctuation_response_of_dominated`, `NPT.general_ensemble_response`,
  `NPT.npt_heatCapacityP_rescale_referenceVolume`, `NPT.idealGas1D_npt_response`).
* **Right (TH-000271, `ONREC`)**: Onsager Reciprocal Symmetry and Entropy-Production
  Positivity (`ONREC.ForceVector`, `ONREC.phenomenologicalFlux`, `ONREC.entropyProduction`,
  `ONREC.symmetricPart`, `ONREC.entropyProductionDimension`, `ONREC.DimensionalPairing`,
  `ONREC.dimensionlessForcePairing`, `ONREC.positiveNonsymmetricMatrix`, and the
  accepted theorems `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main`,
  `ONREC.entropyProduction_nonneg_iff_symmetricPart_posSemidef`,
  `ONREC.positivity_alone_does_not_prove_reciprocity`).

## Bridge idea and its limits

Left's `C_p` is an **equilibrium single-system heat capacity** in `J·K⁻¹`
(dimension `Dimension.heatCapacity = Dimension.entropy`), obtained from the static
NPT enthalpy variance `Var(𝓗)` (`J²`) via `C_p = Var(𝓗)/(kB T²)`. Right's `L`
multiplies forces `X` to give fluxes `J = L X`, and `σ = Xᵀ L X` is an **irreversible
entropy-production rate** in `J·K⁻¹·s⁻¹` (`ONREC.entropyProductionDimension`).
Consequently `L` cannot be identified with `C_p` without a kinetic time scale.

We therefore introduce an explicit positive kinetic time parameter `τ` (numerical
value in seconds, dimension `Dimension.time`) and restrict to the **isotropic scalar
(diagonal) subclass** `L = Matrix.diagonal (fun _ => C_p / τ)` under Right's
dimensionless force pairing `ONREC.dimensionlessForcePairing` (`BP2`, `BP1`).
Under `BP1`:

* `C_p / τ` has numerical unit `J·K⁻¹·s⁻¹` (`rateScaleDimension = entropyProductionDimension`);
* reciprocity `L.IsSymm` and `symmetricPart L = L` hold **by construction** (they are
  discharged in Lean, not assumed);
* entropy-production nonnegativity on all real force vectors is equivalent to
  `0 ≤ C_p / τ`, which under Left's fluctuation–response identity is equivalent to
  `0 ≤ Var(𝓗)` and to `0 ≤ C_p`.

This is a **conditional composition with a formal scalar correspondence**
(`mathematicalCoincidence` of quadratic-form nonnegativity on a restricted diagonal
subspace), **not** a physical derivation of Onsager kinetic coefficients from static
heat capacity (no current autocorrelation functions, regression dynamics, or
Green–Kubo integrals exist in Left's interface) and **not** `modelEquivalence` or
`resultEquivalence` between the two theories.

## 中文摘要

左端 `C_p` 是平衡单体系定压热容（单位 `J·K⁻¹`），右端 `σ = Xᵀ L X` 是不可逆熵产生率
（单位 `J·K⁻¹·s⁻¹`）。两者相差一个时间量纲，不能直接等同。本桥引入正特征动力学时间
`τ`（秒），并仅在各向同性标量对角矩阵子类 `L = diag(C_p / τ)` 与无量纲力配对
`dimensionlessForcePairing` 下建立条件组合（`BP1`、`BP2`）。在此子类内，`L.IsSymm`
由对角矩阵对称性证出（不需假设 `hreciprocity`），而 `σ ≥ 0` 由左端 `Var(𝓗) ≥ 0` 推出。
这不是由静态热容推导 Onsager 输运系数的物理定律，也不是两理论间的模型等价或结果等价。
-/

namespace ChemRelation

noncomputable section

/-- Isotropic scalar (diagonal) Onsager matrix with diagonal coefficient `c_p / τ`,
    where `c_p` is a heat capacity in `J·K⁻¹` and `τ` is a kinetic time in `s`. -/
def heatCapacityOnsagerMatrix (ι : Type*) [Fintype ι] [DecidableEq ι]
    (c_p τ : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun _ : ι => c_p / τ)

/-- Bridge premise `BP1` (`ChemRelation.bridgePremise`): the phenomenological matrix
    `L` equals the scalar diagonal matrix induced by Left's heat capacity `c_p` and
    a positive reference kinetic time `τ > 0`.

    This is an explicit modeling identification, retained as hypothesis `hbridge`
    of `ChemRelation.Result`. It is not asserted by either source card. -/
def bridgePremise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℝ) (c_p τ : ℝ) : Prop :=
  L = heatCapacityOnsagerMatrix ι c_p τ ∧ 0 < τ

/-- SI dimension of the bridged scalar coefficient `C_p / τ`:
    `heatCapacity - time = entropy - time = J·K⁻¹·s⁻¹`. -/
def rateScaleDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.heatCapacity - ChemLean.Kernel.Dimension.time

/-- Force–flux dimensional pairing used by the bridge (`BP2`): dimensionless
    forces, so every `L` entry has dimension `entropyProductionDimension`. -/
def bridgedForcePairing (ι : Type*) : ONREC.DimensionalPairing ι :=
  ONREC.dimensionlessForcePairing ι

/-- Shared unit and reference convention record for the relation (`BP2`). -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "C_p, Var(H), τ, L_ii, sigma"
  unit := "coherent-SI: C_p in J*K^-1 (Dimension.heatCapacity); Var(H) in J^2; τ in s (Dimension.time); C_p/τ and sigma/L terms in J*K^-1*s^-1 (ONREC.entropyProductionDimension); X dimensionless"
  reference := "fixed N and p for NPT response; fixed V₀ independent of β and p (C_p and L are V₀-invariant); whole system near equilibrium for σ; no physical identification of C_p with L_ij without τ"

/-- The main conditional-composition statement for a matrix `L` bridged to the
    NPT ensemble `F` at `(V₀, β, p, kB, T, τ)`.

    Bundles:
    * Left's fluctuation–response identities (`⟨𝓗⟩ = -∂β ln Δ_N`,
      `Var(𝓗) = ∂²_β ln Δ_N`, `0 ≤ Var(𝓗)`, `0 ≤ ∂²_β ln Δ_N`,
      `C_p = Var(𝓗)/(kB T²)`) and derived `0 ≤ C_p`;
    * Right's reciprocity and dissipation conclusions on `L`, with both `hreciprocity`
      and `hsecondLaw` discharged (`L.IsSymm`, `symmetricPart L = L`,
      `(symmetricPart L).PosSemidef`, `∀ X, 0 ≤ entropyProduction L X`, and Right's
      `entropyProduction`/`PosSemidef` equivalence);
    * the structural biconditionals linking `∀ X, 0 ≤ σ` with `0 ≤ Var(𝓗)` and `0 ≤ C_p`;
    * the quantitative conversion identity `(kB T² τ) σ(X) = Var(𝓗) ∑ i (X i)²`;
    * reference-volume invariance `V₀ → c V₀` (`c ≠ 0`) of the bridged matrix. -/
def ResultStatement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : NPT.FiberedNPT) (V₀ β p kB T τ : ℝ) (L : Matrix ι ι ℝ) : Prop :=
  (F.meanEnthalpy V₀ β p = -deriv (fun b => Real.log (F.nptDelta V₀ b p)) β) ∧
  (F.varEnthalpy V₀ β p =
    deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β) ∧
  (0 ≤ F.varEnthalpy V₀ β p) ∧
  (0 ≤ deriv (fun b => deriv (fun b' => Real.log (F.nptDelta V₀ b' p)) b) β) ∧
  (F.heatCapacityP kB V₀ p T = F.varEnthalpy V₀ β p / (kB * T ^ 2)) ∧
  (0 ≤ F.heatCapacityP kB V₀ p T) ∧
  (L.IsSymm) ∧
  (ONREC.symmetricPart L = L) ∧
  ((ONREC.symmetricPart L).PosSemidef) ∧
  (∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X) ∧
  ((∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X) ↔
    (ONREC.symmetricPart L).PosSemidef) ∧
  ((∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X) ↔
    0 ≤ F.varEnthalpy V₀ β p) ∧
  ((∀ X : ONREC.ForceVector ι, 0 ≤ ONREC.entropyProduction L X) ↔
    0 ≤ F.heatCapacityP kB V₀ p T) ∧
  (∀ X : ONREC.ForceVector ι, (kB * T ^ 2 * τ) * ONREC.entropyProduction L X =
    F.varEnthalpy V₀ β p * (∑ i, (X i) ^ 2)) ∧
  (∀ c : ℝ, c ≠ 0 →
    heatCapacityOnsagerMatrix ι (F.heatCapacityP kB (c * V₀) p T) τ =
      heatCapacityOnsagerMatrix ι (F.heatCapacityP kB V₀ p T) τ)

end

end ChemRelation
