/-
  ChemRelation — root module for the relation exploration between TH-000007
  (Kramers Rate Theory) and TH-000012 (Smoluchowski Diffusion).

  Verdict: `proved` as a `conditionalComposition`.

  The two accepted formalizations share no dynamics and almost no vocabulary:
  the left interface is the algebra of two rate formulas
  (`k_H = (ω₀ω_b/(2πγ))·exp(−βE_b)`, `k_TST = (ω₀/(2π))·exp(−βE_b)`) plus the
  ordering criterion `k_H < k_TST ↔ ω_b < γ`; the right interface is the
  pointwise one-dimensional identity `J(x) = −D[p'(x)+βp(x)V'(x)]`,
  `J(x)=0 ↔ p'(x)+βp(x)V'(x)=0`, with `x ↦ exp(−βV(x))` as a zero-current
  density. What they do share is the strictly positive inverse thermal energy
  `β` and the exponential Boltzmann factor `exp(−β·energy)`.

  The artifact accordingly proves the strongest relation supported by that
  intersection, under the explicit bridge data of `Definitions.BarrierBridge`
  (marked point `x_b` with `V(x_b) = E_b`, single shared `β`, `D ≠ 0`, `V`
  differentiable):

  * both Kramers rates factor through the same right-endpoint Boltzmann
    density value `p(x_b)`, so the right interface supplies the exponential
    factor of both rates;
  * the right interface proves `p(x_b) > 0`, `J(x_b)=0` and
    `p'(x_b)+βp(x_b)V'(x_b)=0` — the shared factor is a detailed-balance
    density;
  * the shared factor cancels exactly: `k_H/k_TST = ω_b/γ`, so the ordering and
    the ratio are independent of `β`, `E_b`, `D`, `V` and `x_b`;
  * the converse implications fail and are recorded as boundary results, so
    the relation is neither an equivalence nor a reduction.

  Module layout:
  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000007 artifact (submission
    sub_86cf7004538de7bba057951e, repo commit
    b20dc890dd11cb7705b82ed11239d98109631cae), namespace `Kramers`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    accepted TH-000012 artifact (submission
    sub_a72a8db5e8bc191f7c7340c1, repo commit
    8e890be5b6ee3fe503ed82f1cb58f7140ba6dd24), namespace `Smoluchowski`;
  * `Definitions.lean` — bridge premise `bridgePremise`, bridge structure
    `BarrierBridge`, the bridge-carried density and its value at `x_b`;
  * `Proofs.lean` — factorisation, right-endpoint detailed balance,
    cancellation, invariance, and the failure of the naive implications;
  * `Statements.lean` — `ChemRelation.Result` (`ResultStatement`),
    `Result_iff_regime`, and concrete nonempty witnesses on both sides.

  Kernel compatibility: both endpoints record kernel-1.0.0,
  leanprover/lean4:v4.36.0 and mathlib v4.36.0, so
  `kernel_compatibility = same`. Both accepted artifacts declare root module
  `Theory`, hence the discipline v2 §3 interface copies.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
