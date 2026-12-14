/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — root module and axiom audit / 根模块与公理审计.

  【中文】本工件形式化理想水溶液中弱一元酸的物种分布与缓冲容量：
  * 物种分布 `[A⁻] = C_a K_a/(K_a+h)`、`[HA] = C_a h/(K_a+h)`；
  * 电荷平衡的净强碱浓度
    `b(h) = C_a K_a/(K_a+h) + K_w/h - h`；
  * pH 坐标 `pH = -log₁₀(h/c°)` 及其逆 `h = c° 10^{-pH}`；
  * 导数 `dpH/dh = -1/(h ln10)`、`dh/dpH = -h ln10`、
    `db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`；
  * 主定理 `bufferIndex_derivative`：
    `db/dpH = β = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`；
  * `β` 的正性、酸贡献最大值 `ln10 C_a/4`（在 `h = K_a`），以及
    完整 `β` 的最大值不必在 `pK_a` 的具体见证。

  未声称的内容：不包含活度系数修正、温度依赖、多质子酸平衡、其他离子
  对电荷平衡的贡献，也不声称完整 `β` 全局最大值的位置或存在性。

  【English】This artifact formalises weak monoprotic acid speciation
  and buffer capacity in an ideal aqueous solution:
  * speciation `[A⁻] = C_a K_a/(K_a+h)`,
    `[HA] = C_a h/(K_a+h)`;
  * the net strong-base concentration from charge balance,
    `b(h) = C_a K_a/(K_a+h) + K_w/h - h`;
  * the pH coordinate `pH = -log₁₀(h/c°)` and its inverse
    `h = c° 10^{-pH}`;
  * the derivatives `dpH/dh = -1/(h ln10)`, `dh/dpH = -h ln10`, and
    `db/dh = -C_a K_a/(K_a+h)² - K_w/h² - 1`;
  * the primary theorem `bufferIndex_derivative`:
    `db/dpH = β = ln10 (C_a K_a h/(K_a+h)² + h + K_w/h)`;
  * positivity of `β`, the acid-contribution maximum `ln10 C_a/4`
    (at `h = K_a`), and a concrete witness that the maximum of the full
    `β` need not be at `pK_a`.

  Not claimed: activity-coefficient corrections, temperature dependence,
  polyprotic equilibria, other ions in the charge balance, or the
  location or existence of a global maximum of the full `β`.

  Module layout / 模块结构:
  * `Definitions.lean` — units, pH, speciation, charge balance, buffer
    index;
  * `Proofs/Speciation.lean` — speciation identities and uniqueness;
  * `Proofs/Derivative.lean` — pH/charge-balance derivatives and the
    chain rule;
  * `Proofs/Capacity.lean` — positivity, acid-term maximum, counterexample;
  * `Statements.lean` — main theorems;
  * `Proofs/Examples.lean` — concrete numerical checks;
  * `Theory.lean` — this root module and the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements
import Proofs

/-! Axiom audit of the primary declaration and its supporting theorems.
The expected output contains only `propext`, `Classical.choice` and
`Quot.sound` (or no axioms). -/
#print axioms BUFFER.bufferIndex_derivative
#print axioms BUFFER.bufferIndex_pos
#print axioms BUFFER.acidContribution_max
#print axioms BUFFER.bufferIndex_max_not_at_pKa
#print axioms BUFFER.speciation
#print axioms BUFFER.speciation_at_pKa
#print axioms BUFFER.pH_eq_neg_logb
#print axioms BUFFER.pKa_eq_neg_logb
#print axioms BUFFER.pH_at_pKa
#print axioms BUFFER.hydroxideConc_relation
#print axioms BUFFER.dpH_dh
#print axioms BUFFER.dh_dpH
#print axioms BUFFER.strongBase_derivative
#print axioms BUFFER.bufferIndex_eq_deriv_aux
#print axioms BUFFER.bufferIndex_pos_aux
#print axioms BUFFER.acidContribution_le_quarter_aux
#print axioms BUFFER.acidContribution_eq_quarter_iff_aux
#print axioms BUFFER.speciation_unique_aux
#print axioms BUFFER.speciation_witness
#print axioms BUFFER.bufferIndex_value_at_one
#print axioms BUFFER.bufferIndex_witness_pos
#print axioms BUFFER.bufferIndex_derivative_witness
