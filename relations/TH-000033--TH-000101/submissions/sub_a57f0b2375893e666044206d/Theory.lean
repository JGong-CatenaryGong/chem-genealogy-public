/-
  ChemRelation — Theory.lean (root entry module)
  Formal relation between:
    Left  : TH-000033 v3 — Kasha–Vavilov Rule (Kasha–Vavilov 规则)
            accepted submission `sub_898aeef261bd6266d3eab5ae`
    Right : TH-000101 v3 — Kramers–Kronig Causal Optical-Response Relations
            (Kramers–Kronig 因果光学响应关系)
            accepted submission `sub_750224b48ef20fea4fc9a82f`

  Relation kind : `resultEquivalence` (conditional, within an explicit candidate space)
  Result status : `proved`

  Summary / 摘要:
  Under the explicit bridge premise `bridgePremise rad ic N A Γ χ` — Left's
  `KashaVavilov.RateData`, `0 < ic 0`, `0 < rad 0`, positive linewidth `Γ`, the
  linewidth/strength identification `A = rad 0`, `Γ = decay rad ic 0`, and the
  single-pole (Debye/Lorentzian) response identification `χ = A/(Γ - i z)` —
  the two accepted theories give the same number for the same observable:
  Left's total fluorescence yield `fluoYield rad ic N` and Right's static
  dispersion `χ'(0)` of the causal single-pole response coincide **iff** Left's
  Kasha rule (equivalently, Vavilov's rule) holds. Outside that regime the two
  quantities separate, and the separating observable is the level-dependence of
  the fluorescence yield (`witness_distinguishable`: `3/4 ≠ 1/2`).

  Module layout (relation discipline v2 §3):
  * `Proofs/LeftInterface.lean`  — source-annotated copy of TH-000033 v3
  * `Proofs/RightInterface.lean` — source-annotated copy of TH-000101 v3
  * `Definitions.lean`           — symbol maps, single-pole response, bridge premises
  * `Proofs.lean`                — ladder lemmas, bridge proofs, witnesses
  * `Statements.lean`            — `ChemRelation.Result`, corollaries, exclusions
  * `Theory.lean`                — root entry module re-exporting `Statements`

  Kernel compatibility: both endpoints use `kernel-1.0.0` (`same`), toolchain
  `leanprover/lean4:v4.36.0` (mathlib `v4.36.0`). Only minimal Mathlib modules are
  imported; no forbidden proof construct is used.
-/
import Statements
