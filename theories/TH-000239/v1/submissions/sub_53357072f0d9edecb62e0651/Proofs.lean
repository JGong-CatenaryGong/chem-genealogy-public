import Proofs.Witness

/-!
# Proof entry point for TH-000239 (EXCIMERKIN)

Basic derivative lemmas, explicit-solution verification, uniqueness of the
irreversible two-state ODE solution, the unique-maximum analysis at
`t_max = ln(Γ/k_D)/(Γ - k_D)`, and delayed-onset results are in
`Proofs/Basic.lean` and `Statements.lean`. Concrete non-vacuity witnesses are
in `Proofs/Witness.lean`.

TH-000239 的主证明（显式解的验证、不可逆两态 ODE 解的唯一性、极大值时间
`t_max = ln(Γ/k_D)/(Γ - k_D)` 处的唯一最大值分析以及延迟形成结果）位于
`Proofs/Basic.lean` 与 `Statements.lean`，具体非空性见证位于
`Proofs/Witness.lean`。
-/
