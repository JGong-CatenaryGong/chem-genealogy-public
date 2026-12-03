/-
  ChemRelation — `equivalence` exploration between TH-000016
  (External Calibration, 外标法) and TH-000021 (Standard Addition, 标准加入法).

  Relation kind: `equivalence`.

  Both accepted artifacts instantiate the same shared-kernel affine response
  model `S(t) = slope * t + intercept` (`ChemLean.Kernel.AffineResponse`,
  kernel-1.0.0) at the total concentration `t = c + x`:

  * left `ExternalCalibration.responseUnderAddition M c x`
    = `M.slope * (c + x) + M.intercept`;
  * right `StandardAddition.responseUnderAddition M c x`
    = `M.slope * (c + x) + M.intercept`.

  The certified relation is that the left identifiability criterion and the
  right two-point decoder criterion are equivalent:

      (∀ x, S_M(x) = S_N(x))  ⇔  decodePair(M) = decodePair(N)

  for any fixed unknown concentration `c` and any two distinct added amounts
  `x₁ ≠ x₂`, where the right decoder pair is
  `((y₂-y₁)/(x₂-x₁), y₁-m·x₁) = (m, m·c+b)`.

  Module layout:
  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000016 artifact (submission
    sub_fc52ffc8e40e14482cce4316, repo commit
    aed7ef678106ed07959383f384d7e6febdcb1529), namespace
    `ExternalCalibration`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    accepted TH-000021 artifact (submission
    sub_1e0d208cf23cac58c043e375, repo commit
    84127ad64df1c2e31efc912a613087ec39b6f279), namespace
    `StandardAddition`;
  * `Definitions.lean` — the explicit bridge premise `BridgePremise` (four
    alignment fields), its canonical inhabitant `canonicalBridge`, and the
    relation predicates `responseAgreement`, `decodePair`,
    `decoderAgreement`, `zeroResponsePoint`, `zeroResponseAgreement`;
  * `Proofs.lean` — `decodePair_eq`, the main equivalence
    `responseAgreement_iff_decoderAgreement`, the compatibility boundary
    `decodePair_snd_eq_blank_iff`, the zero-response closed form and the
    operational equivalence;
  * `Statements.lean` — the primary declaration `ChemRelation.Result`, the
    operational form, and the concrete non-triviality witnesses in
    `ChemRelation.Examples`.

  Kernel compatibility: both endpoints use kernel-1.0.0 and the same kernel
  module `ChemLean.Kernel.Response`; `kernel_compatibility = same`. Both
  accepted artifacts declare root module `Theory`, so the copies are the
  discipline v2 §3 interface copies.

  Scope: the relation is purely algebraic, over bare real numbers, exactly as
  the two cards state. It does not model nonlinearity, drift, matrix effects,
  statistical estimation, or uncertainty; those lie outside both cards. The
  naive identification `right decoded b = left blank b` is not asserted: the
  boundary lemma `decodePair_snd_eq_blank_iff` excludes it except when
  `m = 0` or `c = 0`. Zero-response extrapolation and concentration recovery
  need `m ≠ 0` and are stated only under that explicit hypothesis.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
