/-
  TH-000070 — Cubic correlation-energy basis-set extrapolation (CORRCBS).
  Statements module: the results claimed by the Theory Card.
  陈述模块：理论卡所声明的结果。

  Theory Card (statement_en): For successive cardinal numbers `n` and `n−1`,
  assume `E_n^corr = E_inf^corr + A n^{-3}` and
  `E_{n−1}^corr = E_inf^corr + A (n−1)^{-3}` with the same asymptotic constants.
  Eliminating `A` gives the two-point extrapolation formula
  `E_inf^corr = (n^3 E_n^corr − (n−1)^3 E_{n−1}^corr)/(n^3 − (n−1)^3)` for
  integer `n ≥ 2`.  This is an exact algebraic consequence of the model, not a
  guarantee outside the model's asymptotic regime.

  Theory Card (statement_zh): 对相邻基数 `n` 与 `n−1`，假设
  `E_n^corr = E_inf^corr + A n^{-3}` 及
  `E_{n−1}^corr = E_inf^corr + A (n−1)^{-3}`，二者具有相同渐近常数。消去 `A`
  得 `E_inf^corr = (n^3 E_n^corr − (n−1)^3 E_{n−1}^corr)/(n^3 − (n−1)^3)`
  （整数 `n ≥ 2`）。这是三次反幂两点模型的严格代数推论，并不保证任意基组或
  渐近区之外的能量都服从该关系。

  Results / 结果:
  * `cubicCorrelationExtrapolation` — the primary card statement, with explicit
    successive-cardinal hypotheses and the displayed rational formula;
  * `cubicCorrelationExtrapolation_model` — the same result packaged through
    `IsCubicTwoPointModel`;
  * `cubicCorrelationExtrapolation_quantity` — the unit-carrying form on
    `Quantity Dimension.energy`;
  * `witness_n2_nondegenerate`, `extrapolate_not_identity` — non-degeneracy
    checks showing the model is nonempty and the formula is not a projection.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace CORRCBS

open ChemLean.Kernel

noncomputable section

/-- **Card statement (primary).**  For integer `n ≥ 2`, if the successive
correlation energies satisfy the two inverse-cubic equations with the same CBS
limit `Einf` and the same amplitude `A`, then eliminating `A` gives the explicit
two-point extrapolation formula.

The result is conditional on the two displayed equations: no assertion is made
for arbitrary basis sets or for energies outside the asymptotic regime.

  **卡片主陈述。** 对整数 `n ≥ 2`，若相邻相关能以上述相同 CBS 极限 `Einf` 与
  相同振幅 `A` 满足两条三次反幂方程，则消去 `A` 得到显式两点外推公式。

  结论以两条所示方程为条件：不对任意基组或渐近区之外的能量作任何断言。 -/
theorem cubicCorrelationExtrapolation
    {E : ℕ → ℝ} {Einf A : ℝ} {n : ℕ}
    (hn : 2 ≤ n)
    (hEn : E n = Einf + A / (n : ℝ) ^ 3)
    (hEm : E (n - 1) = Einf + A / ((n - 1 : ℕ) : ℝ) ^ 3) :
    Einf = ((n : ℝ) ^ 3 * E n - ((n - 1 : ℕ) : ℝ) ^ 3 * E (n - 1)) /
      ((n : ℝ) ^ 3 - ((n - 1 : ℕ) : ℝ) ^ 3) := by
  have h := cubicExtrapolate_eq_of_model
    (E := E) (Einf := Einf) (A := A) (n := n) ⟨hn, hEn, hEm⟩
  simpa [cubicExtrapolate, cardinalCube] using h.symm

/-- The primary statement packaged through the model predicate
`IsCubicTwoPointModel`.

  通过模型谓词 `IsCubicTwoPointModel` 打包的主陈述。 -/
theorem cubicCorrelationExtrapolation_model
    {E : ℕ → ℝ} {Einf A : ℝ} {n : ℕ}
    (h : IsCubicTwoPointModel E Einf A n) :
    Einf = ((n : ℝ) ^ 3 * E n - ((n - 1 : ℕ) : ℝ) ^ 3 * E (n - 1)) /
      ((n : ℝ) ^ 3 - ((n - 1 : ℕ) : ℝ) ^ 3) := by
  rcases h with ⟨hn, hEn, hEm⟩
  exact cubicCorrelationExtrapolation hn hEn hEm

/-- **Unit-carrying form.**  The same extrapolation for energies carrying the
kernel dimension `Dimension.energy`: the CBS limit quantity equals the
quantity produced by the scalar formula on the two successive energy values.

  **带单位形式。** 对带有 kernel 量纲 `Dimension.energy` 的能量，同样的外推：
  CBS 极限量等于由标量公式作用于两个相邻能量值所得的量。 -/
theorem cubicCorrelationExtrapolation_quantity
    {E : ℕ → Quantity Dimension.energy} {Einf : Quantity Dimension.energy}
    {A : ℝ} {n : ℕ}
    (hn : 2 ≤ n)
    (hEn : (E n).val = Einf.val + A / (n : ℝ) ^ 3)
    (hEm : (E (n - 1)).val = Einf.val + A / ((n - 1 : ℕ) : ℝ) ^ 3) :
    Einf = cubicExtrapolateQuantity n (E n) (E (n - 1)) :=
  (cubicExtrapolateQuantity_eq_of_model hn hEn hEm).symm

/-- **Unit-carrying scalar form.**  Reading the unit-carrying result at the level
of real values gives the displayed rational formula for `Einf.val` without the
`Quantity` wrapper.

  **带单位的标量形式。** 在实数值层面读取带单位结果，直接得到 `Einf.val` 的
  所示有理公式，而无需 `Quantity` 包装。 -/
theorem cubicCorrelationExtrapolation_quantity_val
    {E : ℕ → Quantity Dimension.energy} {Einf : Quantity Dimension.energy}
    {A : ℝ} {n : ℕ}
    (hn : 2 ≤ n)
    (hEn : (E n).val = Einf.val + A / (n : ℝ) ^ 3)
    (hEm : (E (n - 1)).val = Einf.val + A / ((n - 1 : ℕ) : ℝ) ^ 3) :
    Einf.val =
      ((n : ℝ) ^ 3 * (E n).val - ((n - 1 : ℕ) : ℝ) ^ 3 * (E (n - 1)).val) /
        ((n : ℝ) ^ 3 - ((n - 1 : ℕ) : ℝ) ^ 3) :=
  cubicCorrelationExtrapolation
    (E := fun k : ℕ => (E k).val) (Einf := Einf.val) (A := A) (n := n)
    hn hEn hEm

end

end CORRCBS
