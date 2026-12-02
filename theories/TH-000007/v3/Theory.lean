/-
  Theory TH-000007 — Kramers Rate Theory (Kramers 速率理论)
  Root module of the formalization artifact.

  Theory Card (statement_zh): 取 Kramers 模型：质量 m、阻尼率 γ、势阱频率
  ω₀、势垒频率 ω_b、势垒高度 E_b、β 均为正。高摩擦渐近速率为
  k_H=(ω₀ω_b/(2πγ))exp(−βE_b)，过渡态平台为 k_TST=(ω₀/(2π))exp(−βE_b)。
  若 0<ω_b<γ，则严格有 k_H<k_TST。该比较以高摩擦渐近区为前提，不声称给出
  低摩擦区的完整 turnover 公式。

  Theory Card (statement_en): For the Kramers model with positive mass m,
  damping rate γ, well frequency ω₀, barrier frequency ω_b, barrier height
  E_b, and β>0, the high-friction asymptotic rate is
  k_H = (ω₀ω_b/(2πγ)) exp(−βE_b), while the transition-state plateau is
  k_TST = (ω₀/(2π)) exp(−βE_b). If 0<ω_b<γ, then k_H < k_TST strictly.
  This comparison is conditional on the high-friction asymptotic regime
  and does not assert the low-friction turnover formula.

  Module layout:
  * `Definitions` — the `KramersModel` structure (the six positive
    parameters m, γ, ω₀, ω_b, E_b, β carried as explicit fields with
    positivity proofs), the high-friction asymptotic rate
    `highFrictionRate = (ω₀ω_b/(2πγ))·exp(−βE_b)`, the transition-state
    plateau `tstPlateau = (ω₀/(2π))·exp(−βE_b)`, and the transmission
    coefficient `transmission = ω_b/γ`;
  * `Proofs.Algebra` — the real algebra: positivity of the shared
    Boltzmann factor, prefactors and both rates; the damping split
    `k_H = k_TST·(ω_b/γ)`; the forward strict comparison under `ω_b < γ`;
  * `Proofs` — the converse direction and the biconditional
    `rate_lt_tst_iff`;
  * `Statements` — the primary theorem `highFrictionRate_lt_tstPlateau`
    and the concrete non-triviality witnesses of `Kramers.Examples`
    (satisfiable regime condition, strictly suppressed rate, exact ratio,
    and the boundary `ω_b = γ` where the rates coincide).

  Scope notes: the two rate formulas are imported verbatim from the card
  as definitions; no derivation from the Kramers/Fokker–Planck equation
  is claimed. The regime condition is encoded exactly as the algebraic
  inequality `ω_b < γ` on top of the card's all-positive model; the
  high-friction asymptotic regime itself is not formalized and is
  recorded in `report.json` (`premise_gaps`). Following the card, no
  low-friction turnover formula is claimed or formalized. No physical
  bridge premise is introduced anywhere in the artifact.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only minimal Mathlib modules are imported; the umbrella `Mathlib`
  module is deliberately avoided. No `ChemLean.Kernel` module is
  imported because kernel-1.0.0 exposes no Kramers / barrier-crossing /
  transmission-coefficient interface (its `ArrheniusInterface` would
  force the unstated bridge β = 1/(k_B·T)); the local definitions are
  listed in `manifest.json.provisional_definitions`.
-/
import Statements
