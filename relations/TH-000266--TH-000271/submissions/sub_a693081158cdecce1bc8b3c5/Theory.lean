import Statements
import Definitions
import Proofs
import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Relation between TH-000266 (`NPT`) and TH-000271 (`ONREC`)

## English

This artifact establishes a **conditional composition** (`conditionalComposition`,
`status = proved`, with secondary kinds `mathematicalCoincidence`,
`premiseDependency`, and `distinguishability`) between:

* **Left (TH-000266)**: equilibrium isothermal–isobaric enthalpy response and
  fluctuations — `NPT.FiberedNPT`, `NPT.FiberedNPT.heatCapacityP` (`C_p`, in `J·K⁻¹`),
  `NPT.FiberedNPT.varEnthalpy` (`Var(𝓗)`, in `J²`), `NPT.FiberedNPT.nptDelta`,
  `NPT.inverseTemperature`, and the accepted theorems `NPT.npt_fluctuation_response`,
  `NPT.npt_fluctuation_response_of_dominated`, `NPT.general_ensemble_response`,
  `NPT.npt_heatCapacityP_rescale_referenceVolume`, `NPT.idealGas1D_npt_response`;
* **Right (TH-000271)**: Onsager reciprocity and entropy-production positivity —
  `ONREC.ForceVector`, `ONREC.entropyProduction`, `ONREC.symmetricPart`,
  `ONREC.entropyProductionDimension`, `ONREC.DimensionalPairing`,
  `ONREC.dimensionlessForcePairing`, `ONREC.positiveNonsymmetricMatrix`, and the
  accepted theorems `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main`,
  `ONREC.entropyProduction_nonneg_iff_symmetricPart_posSemidef`,
  `ONREC.positivity_alone_does_not_prove_reciprocity`.

### Candidate space and bridge

The shared candidate space pairs a classical NPT equilibrium ensemble `F` at fixed
`N, p` with `V₀ > 0, kB > 0, T > 0`, `β = NPT.inverseTemperature kB T` and local
domination regularity `R : F.DominatedRegularity V₀ β p s` (`BP3`, inherited from
Left), with Right's real phenomenological matrices `L : Matrix ι ι ℝ` on a finite
nonempty index set `ι` and all real force vectors `X : ONREC.ForceVector ι`.
The explicit bridge `BP1` (`ChemRelation.bridgePremise`) assumes
`L = heatCapacityOnsagerMatrix ι C_p τ` and `τ > 0`, where `τ` is a kinetic time
in seconds and the force pairing is `ONREC.dimensionlessForcePairing` (`BP2`).
This is needed because `C_p` has dimension `J·K⁻¹` (`Dimension.heatCapacity`)
whereas `ONREC.entropyProductionDimension` is `J·K⁻¹·s⁻¹`
(`ChemRelation.heatCapacityDimension_ne_entropyProductionDimension`).

### What `ChemRelation.Result` proves

Under `BP1` and Left's inherited hypotheses (`BP3`):
1. Left's response identities and `Var(𝓗) ≥ 0` hold, and `0 ≤ C_p` follows from
   `C_p = Var(𝓗)/(kB T²)`.
2. Both premises of `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main` are
   **discharged**: `L.IsSymm` by diagonal symmetry and `∀ X, 0 ≤ entropyProduction L X`
   from `0 ≤ Var(𝓗)`. Hence Right's `(symmetricPart L).PosSemidef` follows without
   assuming `hreciprocity` or `hsecondLaw` separately on this restricted subclass.
3. Structural equivalences hold: `∀ X, 0 ≤ σ L X` iff `0 ≤ Var(𝓗)` iff `0 ≤ C_p`,
   with exact conversion `(kB T² τ) σ(X) = Var(𝓗) ∑ i (X i)²`.
4. The bridged `L` is invariant under changing the NPT reference volume `V₀`.

### Why this is NOT model equivalence or result equivalence, and boundary points

`ChemRelation.Result` is **not** `modelEquivalence` or `resultEquivalence`:
Left computes static equilibrium cumulants (`Var(𝓗)`, `C_p`) of a Gibbs measure,
whereas Right constrains a kinetic matrix `L` through entropy-production rate and
microscopic-reversibility symmetry. Their scalar positivities coincide in the
bridged diagonal subclass only as a formal quadratic-form coincidence once an
external time scale `τ` is supplied (`mathematicalCoincidence`); Left has no time
correlations, regression dynamics, or microscopic reversibility structure.

When `BP1` fails, the two sides decouple (`premiseDependency`, `distinguishability`):
* `ChemRelation.bridgeFailure_negativeDiagonal`: a **symmetric** matrix `diag(-1)`
  has `L.IsSymm` true yet `σ < 0` and non-PSD symmetric part, while ideal-gas
  `Var(𝓗) = 5/2 (kB T)² > 0` and `C_p = 5/2 kB > 0` are unchanged.
* `ChemRelation.bridgeFailure_nonreciprocal`: `ONREC.positiveNonsymmetricMatrix`
  has `σ ≥ 0` everywhere and PSD symmetric part, yet `¬ L.IsSymm` and violates `BP1`,
  again while `Var(𝓗) > 0` and `C_p > 0`. Thus Left's fluctuation positivity never
  proves Right's `hreciprocity` in general (`hreciprocity` remains inherited for
  unbridged `L`), and Right's second law remains independent of Left's variance sign.
* `ChemRelation.dropping_time_scale_forces_tau_eq_one` and
  `ChemRelation.heatCapacityDimension_ne_entropyProductionDimension` exclude the
  dimensionally naive `τ`-free identification (`BP5`).

Non-empty concrete witnesses are provided by `ChemRelation.Witness.idealGas_Result`,
`ChemRelation.Witness.witness_Result` (numerical values `Var(𝓗) = C_p = 5/2`,
`σ((1,1)) = 5`, `L = diag(5/2, 5/2)` at `kB = T = τ = 1`), and
`ChemRelation.Witness.witness_Result_of_dominated`.

## 中文

本工件证明左端 `NPT`（等温等压焓响应与涨落，TH-000266）与右端 `ONREC`
（Onsager 倒易对称性与熵产生非负性，TH-000271）之间的**条件组合关系**
（`conditionalComposition`，`status = proved`，次要关系类型为 `mathematicalCoincidence`、
`premiseDependency`、`distinguishability`）。

左端 `C_p` 是平衡单体系热容（`J·K⁻¹`），右端 `σ = Xᵀ L X` 是熵产生率（`J·K⁻¹·s⁻¹`），
两者量纲相差时间维度。因此桥前提 `BP1` 显式引入正动力学时间 `τ`（秒），并限定
`L` 为标量对角矩阵 `diag(C_p / τ)`，力配对取无量纲配对 `dimensionlessForcePairing`（`BP2`）。

在 `BP1` 与左端继承的正则性假设 `BP3`（`R : F.DominatedRegularity V₀ β p s`、`hkB`、`hT`、`hβ`）
下，`ChemRelation.Result` 证明：左端焓响应恒等式与 `Var(𝓗) ≥ 0` 成立并推出 `0 ≤ C_p`；
同时对右端主定理 `ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main` 的两个前提
（`hreciprocity : L.IsSymm` 与 `hsecondLaw : ∀ X, 0 ≤ σ`）均给出证明而非假设，进而得到
`(symmetricPart L).PosSemidef`；并建立结构等价 `（∀ X, 0 ≤ σ） ↔ 0 ≤ Var(𝓗) ↔ 0 ≤ C_p`
及换算恒等式 `(kB T² τ) σ(X) = Var(𝓗) ∑ (X i)²` 与参考体积 `V₀` 不变性。

本关系**不是**模型等价或结果等价：当 `BP1` 失效时，两侧完全解耦
（`bridgeFailure_negativeDiagonal` 给出对称但 `σ < 0` 的矩阵，`bridgeFailure_nonreciprocal`
给出 `σ ≥ 0` 但不对称的矩阵，而左端理想气体 `Var(𝓗) > 0, C_p > 0` 均保持不变）。
因此左端平衡涨落非负性一般不能推出倒易对称性，`hreciprocity` 对一般 `L` 仍是右端继承前提。
具体非空见证由 `ChemRelation.Witness.witness_Result`（`L = diag(5/2, 5/2)`，`σ((1,1)) = 5`）等给出。
-/

namespace ChemRelation

/-- Short bilingual summary string for the checked relation. -/
def theory_summary : String :=
  "Conditional composition between NPT heat-capacity/variance positivity (TH-000266) and Onsager " ++
  "entropy-production PSD (TH-000271): under explicit bridge BP1 (L = diag(C_p/τ), τ > 0) with " ++
  "dimensionless force pairing BP2 and inherited NPT regularity BP3, L.IsSymm holds by diagonal " ++
  "symmetry and entropyProduction_nonneg holds from Var(H) >= 0, discharging both premises of " ++
  "ONREC.onsagerReciprocalSymmetryAndEntropyProduction_main; sigma>=0 iff Var(H)>=0 iff C_p>=0. " ++
  "Not model/result equivalence: BP1 failure decouples them (symmetric -I with sigma<0 and " ++
  "non-symmetric positiveNonsymmetricMatrix with sigma>=0 while ideal-gas Var(H)=C_p>0), and " ++
  "C_p vs entropy-production dimensions differ by time (BP5 excluded). / 在显式标量时间桥 BP1 与" ++
  "左端正则性 BP3 下，左端焓方差/热容非负性推出桥接对角矩阵的倒易对称与熵产生非负，并满足" ++
  "σ≥0 ↔ Var(𝓗)≥0 ↔ C_p≥0；桥失效时两侧解耦，平衡涨落非负一般不蕴含倒易对称。"

end ChemRelation
