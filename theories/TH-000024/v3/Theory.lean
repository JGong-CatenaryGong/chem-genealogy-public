/-
  Theory TH-000024 — Bell–Evans–Polanyi Relation (Bell–Evans–Polanyi 关系)
  Root module of the formalization artifact.

  Theory Card (statement_zh): 对 λ>0 和对称反应能区间 [−w,w] 中的 x，设活化能
  E_a(x)=(λ−x)²/(4λ)，BEP 直线为 L(x)=λ/4−x/2。对 w≥0、tol>0，偏差
  |E_a(x)−L(x)| 在整个区间上不超过 tol，当且仅当 w≤2 sqrt(λ·tol)。该结论针对
  代数抛物线模型和所声明区间，不声称所有反应具有统一 BEP 斜率，也不包含取代基效应。

  Theory Card (statement_en): For λ>0 and x in a symmetric reaction-energy interval
  [-w,w], let the activation energy be E_a(x)=(λ-x)²/(4λ) and the BEP line be
  L(x)=λ/4-x/2. For w≥0 and tol>0, the deviation |E_a(x)-L(x)| is at most tol on the
  whole interval if and only if w≤2 sqrt(λ tol). The result concerns the algebraic
  parabolic model and the declared interval; it does not assert a universal BEP slope
  for all reactions or account for substituent-specific effects.

  Module layout:
  * `Definitions` — the parabolic activation energy `E_a(x) = (λ−x)²/(4λ)`, the BEP
    line `L(x) = λ/4 − x/2`, the signed and absolute deviations, the tolerance radius
    `2 sqrt(λ·tol)`, and the `WindowConforms` predicate;
  * `Proofs.Algebra` — the real algebra: the exact deviation identity
    `E_a(x) − L(x) = x²/(4λ)`, the equivalence between the window bound and the
    endpoint bound `w²/(4λ) ≤ tol`, the square-root equivalence
    `w²/(4λ) ≤ tol ↔ w ≤ 2 sqrt(λ·tol)`, the combined exact interval criterion,
    sharpness at the radius, and window monotonicity;
  * `Proofs` — the card-level corollaries `windowConforms_zero` and
    `not_windowConforms_of_radius_lt`;
  * `Statements` — the primary theorem `deviation_bound_iff_radius`, stated with the
    literal deviation `|E_a(x) − L(x)|`, and concrete non-triviality witnesses.

  Scope notes: the card names the algebraic parabolic model and the symmetric interval
  explicitly. The artifact does not assert a universal BEP slope for all reactions and
  does not model substituent-specific effects; those are the card's own scope
  boundaries, recorded in `report.json` (`premise_gaps`, `limitations`) and not hidden
  as hypotheses of the algebraic results. No physical bridge premise is introduced.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  The artifact imports only minimal Mathlib modules (the real square-root module, the
  interval-set instances, and the tactic modules listed in the proof files); the
  umbrella `Mathlib` module is deliberately avoided. No kernel module is imported
  because kernel-1.0.0 exposes no BEP activation-energy or tolerance-radius interface;
  all local definitions are listed in `manifest.json.provisional_definitions`.
-/
import Statements
