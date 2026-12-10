/-
  Theory TH-000169 — Fermi–Dirac and Bose–Einstein Occupation Distributions
  Root module.

  The artifact formalizes the theory card's assertions for the closed-form
  equilibrium mean occupations of noninteracting quantum gases coupled to a
  particle reservoir.  With `β > 0`, energy `ε`, chemical potential `μ`, and
  the dimensionless variable `x = β(ε-μ)`:

  1. `f_FD(ε) = 1/(exp x + 1)` and `f_BE(ε) = 1/(exp x - 1)`
     (`fFD`, `fBE`; dimensionless forms `fdX`, `beX`).
  2. `0 ≤ f_FD ≤ 1` (`fd_bounds`).
  3. `f_BE > 0` whenever `exp x - 1 > 0` (`be_pos`), equivalently when
     `μ < ε` for `β > 0` (`be_pos_of_lt`).
  4. `f_BE` has no finite upper bound on the allowed region (`be_unbounded`).
  5. In the dilute limit `x → +∞`, the ratios `f_FD/f_MB` and `f_BE/f_MB` to
     the Maxwell–Boltzmann factor `f_MB = exp(-x)` both tend to `1`
     (`dilute_fd_ratio`, `dilute_be_ratio`), and the absolute differences tend
     to `0` (`dilute_fd_abs_tendsto`, `dilute_be_abs_tendsto`).
  6. The fermionic occupation is realised as the occupied-state probability
     and the mean occupation number of a finite two-state kernel ensemble
     (`fermionEnsemble_prob_one`, `fermionEnsemble_avg_eq_fd`).

  The card's scope restrictions are respected: the artifact makes no claim
  about arbitrary many-body eigenstates, interacting systems, dynamics, or a
  measured thermodynamic occupation.  The bosonic expression is used only
  under the card's explicit positive-denominator condition.

  理论卡 TH-000169 —— Fermi–Dirac 与 Bose–Einstein 占据分布，根模块。

  本工件形式化理论卡关于与粒子库平衡的非相互作用量子气体闭式平均占据的
  断言。设 `β > 0`、能量 `ε`、化学势 `μ`、无量纲变量 `x = β(ε-μ)`：

  1. `f_FD(ε) = 1/(exp x + 1)` 与 `f_BE(ε) = 1/(exp x - 1)`
     （`fFD`、`fBE`；无量纲形式 `fdX`、`beX`）。
  2. `0 ≤ f_FD ≤ 1`（`fd_bounds`）。
  3. 当 `exp x - 1 > 0` 时 `f_BE > 0`（`be_pos`）；当 `β > 0` 时等价于
     `μ < ε`（`be_pos_of_lt`）。
  4. `f_BE` 在允许区域上没有有限上界（`be_unbounded`）。
  5. 在稀薄极限 `x → +∞` 下，相对 Maxwell–Boltzmann 因子 `f_MB = exp(-x)`
     的比值 `f_FD/f_MB` 与 `f_BE/f_MB` 均趋于 `1`（`dilute_fd_ratio`、
     `dilute_be_ratio`），且绝对差趋于 `0`（`dilute_fd_abs_tendsto`、
     `dilute_be_abs_tendsto`）。
  6. 费米子占据被实现为有限二态 kernel 系综的占据态概率与平均占据数
     （`fermionEnsemble_prob_one`、`fermionEnsemble_avg_eq_fd`）。

  工件遵守理论卡的适用范围限制：不声称任意多体本征态、相互作用体系、
  动力学或可测量的热力学占据。玻色表达式仅在理论卡明确的正分母条件下使用。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
