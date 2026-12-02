/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Root module of the formalization artifact.

  Theory Card (statement_zh): 对具有重组能 λ>0、反应自由能 ΔG° 的两条抛物线
  自由能面，Marcus 活化自由能为
  `ΔG‡(ΔG°)=(λ+ΔG°)²/(4λ)`。因此 `ΔG‡=0` 当且仅当 `ΔG°=−λ`。该结论是
  二抛物线模型的代数活化关系，并不单独断言所有电子转移反应具有同一重组能，
  也不保证反转区在额外条件之外一定可观测。

  Theory Card (statement_en): For parabolic reactant and product free-energy
  surfaces with reorganization energy λ>0 and reaction free energy ΔG°, the
  Marcus activation free energy is `ΔG‡(ΔG°)=(λ+ΔG°)²/(4λ)`. Therefore
  `ΔG‡=0` if and only if `ΔG°=-λ`. This is the algebraic activation relation
  for the two-parabola model.

  Module layout:
  * `Definitions` — the two parabolic surfaces `G_R(x) = λx²` and
    `G_P(x) = λ(x−1)² + ΔG°`, the crossing `x‡`, the activation free energy
    `ΔG‡`, and the closed Marcus form `barrier`.
  * `Proofs.Algebra` — the real algebra: the crossing identity and its
    uniqueness, the formula `ΔG‡ = (λ+ΔG°)²/(4λ)`, nonnegativity, the
    barrierless criterion `ΔG‡ = 0 ↔ ΔG° = −λ`, the global minimum at
    `ΔG° = −λ`, symmetry about the barrierless point, and the
    normal/inverted-region monotonicity.
  * `Proofs` — the card-level corollaries `normalRegion` and
    `invertedRegion`.
  * `Statements` — the primary theorem `activationRelation` and concrete
    non-triviality witnesses.

  Scope notes: the card names two parabolic free-energy surfaces but does
  not specify their curvatures or minima separation; the artifact fixes the
  symmetric one-dimensional model with equal curvatures and minima at
  `x = 0` and `x = 1`, which yields exactly the card's formula. The card
  explicitly disclaims that all electron-transfer reactions share one
  reorganization energy and that the inverted region is observable without
  further assumptions; those are recorded in `report.json` (`premise_gaps`,
  `limitations`) and are not hidden hypotheses. No physical bridge premise
  is introduced.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  The artifact imports only minimal `Mathlib.Basic.Real.Basic` plus the
  tactic and order modules listed in the proof files; the umbrella
  `Mathlib` module is deliberately avoided. No kernel module is imported
  because kernel-1.0.0 exposes no two-parabola or Marcus activation
  interface; all local definitions are listed in
  `manifest.json.provisional_definitions`.
-/
import Statements
