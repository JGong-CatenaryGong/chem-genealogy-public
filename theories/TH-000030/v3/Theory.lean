/-
  Theory TH-000030 — Hammond Postulate (Hammond, Hammond 假说)
  Root module of the formalization artifact.

  Theory Card (statement_en): For the parabolic Hammond model with λ>0 and
  reaction coordinate parameter x, define q‡(x)=(λ-x)/(2λ).  Then for
  x₁<x₂ one has q‡(x₂)<q‡(x₁), so a larger driving force places the
  transition state closer to the reactant side.  The statement is a
  monotonicity result for the declared parabolic model; it does not
  establish Hammond behavior for every reaction or replace a full
  transition-state calculation.

  理论卡（statement_zh）：对 λ>0 的抛物线 Hammond 模型，定义过渡态坐标
  q‡(x)=(λ−x)/(2λ)。若 x₁<x₂，则 q‡(x₂)<q‡(x₁)，即较大驱动力使过渡态
  更靠近反应物一侧。该结论是所声明抛物线模型的单调性结果，并不为所有
  反应建立 Hammond 行为，也不替代完整的过渡态计算。

  Module layout:
  * `Definitions` — the declared coordinate law `qDagger` and the
    proposition `hammondMonotoneStmt`;
  * `Proofs` — the difference identity `qDagger_sub` (and the symmetry
    identity `qDagger_neg`) behind the monotonicity;
  * `Statements` — the card-level theorems `hammondMonotone`,
    `hammondMonotone_all`, and the concrete non-vacuity witnesses.

  Kernel reuse: none (`kernel_imports = []`).  The current kernel-1.0.0 has
  no transition-state-coordinate or parabolic-model interface, so the local
  coordinate law is recorded as a provisional definition.  The umbrella
  `Mathlib` module is not imported; only `Mathlib.Basic.Real.Basic` and the
  arithmetic tactics are used.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0,
  matching the task payload.
-/
import Statements
