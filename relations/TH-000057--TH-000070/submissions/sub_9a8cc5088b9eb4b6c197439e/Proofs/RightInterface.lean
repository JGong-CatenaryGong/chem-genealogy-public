/-
  Interface copy — RIGHT endpoint of the relation task.

  theory_no: TH-000070
  version: 3
  submission_id: sub_aac0360bb00b1d4ef427b7ef
  repo_path: theories/TH-000070/v3/submissions/sub_aac0360bb00b1d4ef427b7ef
  repo_commit: e046ef6aad66b265cd74959d8792ea8e778ca46c

  Cubic correlation-energy basis-set extrapolation (相关能的三次反幂基组外推).

  The declarations of the accepted formalization are copied verbatim from its
  `Definitions.lean`, `Proofs/Basic.lean`, `Statements.lean` and
  `Proofs/Witness.lean` modules; only the `import` lines are hoisted to the top
  of this file.  Declaration names, signatures and proofs are unchanged.
-/

import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-
  Cubic correlation-energy basis-set extrapolation (TH-000070, CORRCBS).

  In a correlation-consistent basis hierarchy the basis-set correlation energy is
  modelled near the complete-basis-set (CBS) limit by an inverse-cubic law

    `E_n^corr = E_inf^corr + A / n^3`.

  For two successive cardinal numbers `n` and `n - 1` with the same asymptotic
  constants `E_inf^corr` and `A`, eliminating `A` gives the two-point
  extrapolation formula

    `E_inf^corr = (n^3 E_n^corr - (n-1)^3 E_{n-1}^corr) / (n^3 - (n-1)^3)`.

  This file fixes the scalar formula and the model predicate used by the
  artifact.  Energies are real numbers in a fixed energy unit; the unit-carrying
  wrapper `cubicExtrapolateQuantity` reuses the kernel `Quantity Dimension.energy`.
  The main algebraic theorem is in `Statements.lean`; its proof is in
  `Proofs/Basic.lean`.

  相关能的三次反幂基组外推（TH-000070，CORRCBS）。

  在相关一致基组序列中，基组相关能在完全基组（CBS）极限附近常用三次反幂模型

    `E_n^corr = E_inf^corr + A / n^3`

  表示。对相邻基数 `n` 与 `n - 1`，在渐近常数 `E_inf^corr` 与 `A` 相同的条件下
  消去 `A`，得到两点外推公式

    `E_inf^corr = (n^3 E_n^corr - (n-1)^3 E_{n-1}^corr) / (n^3 - (n-1)^3)`。

  本文件固定工件使用的标量公式与模型谓词。能量是固定能量单位下的实数；带单位的
  包装 `cubicExtrapolateQuantity` 复用 kernel 的 `Quantity Dimension.energy`。
  主代数定理见 `Statements.lean`，证明见 `Proofs/Basic.lean`。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace CORRCBS

open ChemLean.Kernel

noncomputable section

/-- The coherent-SI energy unit used for correlation energies throughout the
artifact.  The extrapolation formula itself is unit-independent, but this
definition pins the physical-energy interface to the kernel unit system.

  本工件中相关能使用的相干 SI 能量单位。外推公式本身与单位无关，但此定义把
  物理能量接口固定到 kernel 的单位系统。 -/
def energyUnit : SIUnit Dimension.energy := SIUnit.joule

/-- The cardinal-number cube `n^3`, as a real weight in the extrapolation
formula.

  外推公式中的基数立方权重 `n^3`（实数）。 -/
def cardinalCube (n : ℕ) : ℝ := (n : ℝ) ^ 3

/-- Two-point inverse-cubic correlation-energy extrapolation:
`(n^3 E_n - (n-1)^3 E_{n-1}) / (n^3 - (n-1)^3)`.

  两点三次反幂相关能外推：
  `(n^3 E_n - (n-1)^3 E_{n-1}) / (n^3 - (n-1)^3)`。 -/
def cubicExtrapolate (n : ℕ) (En Em : ℝ) : ℝ :=
  (cardinalCube n * En - cardinalCube (n - 1) * Em) /
    (cardinalCube n - cardinalCube (n - 1))

/-- The two-point inverse-cubic asymptotic model for correlation energies:
for an integer cardinal number `n ≥ 2`, both `E n` and `E (n-1)` approach the
same limit `Einf` with the same inverse-cubic amplitude `A`.

  相关能的两点三次反幂渐近模型：对整数基数 `n ≥ 2`，`E n` 与 `E (n-1)` 以相同
  的三次反幂振幅 `A` 逼近同一极限 `Einf`。 -/
def IsCubicTwoPointModel (E : ℕ → ℝ) (Einf A : ℝ) (n : ℕ) : Prop :=
  2 ≤ n ∧ E n = Einf + A / (n : ℝ) ^ 3 ∧
    E (n - 1) = Einf + A / ((n - 1 : ℕ) : ℝ) ^ 3

/-- Unit-carrying version of `cubicExtrapolate`: the formula acts on the real
values of the energy quantities and returns an energy of the same dimension.

  `cubicExtrapolate` 的带单位版本：公式作用于能量量的实数值，并返回同量纲的能量。 -/
def cubicExtrapolateQuantity {d : Dimension} (n : ℕ)
    (En Em : Quantity d) : Quantity d :=
  ⟨cubicExtrapolate n En.val Em.val⟩

/-- A concrete two-point witness at `n = 2`: `E_2 = 1`, `E_1 = 8`, all other
entries zero.  Together with `Einf = 0` and `A = 8` it satisfies both
inverse-cubic equations and has a nonzero amplitude.

  `n = 2` 的具体两点见证：`E_2 = 1`、`E_1 = 8`，其余项为零。取 `Einf = 0` 与
  `A = 8` 时两条三次反幂方程同时成立，且振幅非零。 -/
def quadraticWitness (n : ℕ) : ℝ :=
  if n = 1 then 8 else if n = 2 then 1 else 0

end

end CORRCBS

/-
  Algebraic core of the cubic correlation-energy extrapolation (TH-000070).

  The proof shows that the inverse-cubic two-point model uniquely determines the
  parameter `Einf`, and that the displayed rational formula computes it.  The
  only analytic input is the positivity of the cardinal difference
  `n^3 - (n-1)^3` for `n ≥ 2`; all remaining steps are field algebra.

  三次反幂相关能外推的代数核心（TH-000070）。

  证明表明：三次反幂两点模型唯一确定参数 `Einf`，且给出的有理公式确实计算它。
  唯一需要分析的地方是 `n ≥ 2` 时基数差 `n^3 - (n-1)^3` 的正性；其余步骤都是
  域代数。
-/

namespace CORRCBS

open ChemLean.Kernel

noncomputable section

/-- Casting `n - 1` to a real number, for `n ≥ 1`, is the real predecessor
`n - 1`.

  `n ≥ 1` 时，把自然数 `n - 1` 强转为实数等于实数前驱 `n - 1`。 -/
lemma cast_pred (n : ℕ) (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn]
  norm_num

/-- The cardinal denominator `n^3 - (n-1)^3` is strictly positive for every
integer `n ≥ 2`.  This is the only non-vacuous side condition of the two-point
formula.

  对每个整数 `n ≥ 2`，基数分母 `n^3 - (n-1)^3` 严格为正。这是两点公式唯一
  非平凡的分母条件。 -/
lemma cardinalCube_denom_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < cardinalCube n - cardinalCube (n - 1) := by
  have h1 : 1 ≤ n := le_trans (by norm_num) hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := cast_pred n h1
  unfold cardinalCube
  rw [hcast]
  nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]

/-- Non-vanishing of the cardinal denominator, in the form needed by
`field_simp`.

  `field_simp` 所需的基数分母非零形式。 -/
lemma cardinalCube_denom_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    cardinalCube n - cardinalCube (n - 1) ≠ 0 :=
  ne_of_gt (cardinalCube_denom_pos hn)

/-- **Elimination of the asymptotic amplitude.**  If a sequence `E` satisfies the
two inverse-cubic equations at successive cardinal numbers with the same limit
`Einf` and amplitude `A`, then the two-point formula returns exactly `Einf`.

This is the algebraic content of the Theory Card: it is not an assumption about
arbitrary energies, but a consequence of the two displayed equations.

  **消去渐近振幅。** 若序列 `E` 在相邻基数处满足两条具有相同极限 `Einf` 与振幅
  `A` 的三次反幂方程，则两点公式恰好返回 `Einf`。

  这是理论卡的代数内容：它不是关于任意能量的假设，而是两条所示方程的结果。 -/
theorem cubicExtrapolate_eq_of_model
    {E : ℕ → ℝ} {Einf A : ℝ} {n : ℕ}
    (h : IsCubicTwoPointModel E Einf A n) :
    cubicExtrapolate n (E n) (E (n - 1)) = Einf := by
  rcases h with ⟨hn, hEn, hEm⟩
  have h1n : 1 < n := lt_of_lt_of_le (by norm_num) hn
  have hnpos : 0 < n := lt_trans (by norm_num) h1n
  have hmpos : 0 < n - 1 := Nat.sub_pos_of_lt h1n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hnpos)
  have hm0 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  have hn3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn0
  have hm3 : ((n - 1 : ℕ) : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hm0
  have hden : cardinalCube n - cardinalCube (n - 1) ≠ 0 :=
    cardinalCube_denom_ne_zero hn
  have hd : ((n : ℝ) ^ 3 - ((n - 1 : ℕ) : ℝ) ^ 3) ≠ 0 := by
    simpa [cardinalCube] using hden
  unfold cubicExtrapolate cardinalCube
  rw [hEn, hEm]
  field_simp [hden, hn3, hm3]
  ring_nf

/-- The real value of the unit-carrying extrapolation is the scalar
extrapolation formula.

  带单位外推的实数值就是标量外推公式。 -/
@[simp] lemma cubicExtrapolateQuantity_val {d : Dimension} (n : ℕ)
    (En Em : Quantity d) :
    (cubicExtrapolateQuantity n En Em).val = cubicExtrapolate n En.val Em.val := rfl

/-- Unit-carrying form of `cubicExtrapolate_eq_of_model`, obtained by applying
the scalar theorem to the real values of the energy quantities.  This connects
the algebraic formula to the kernel `Quantity Dimension.energy` interface.

  `cubicExtrapolate_eq_of_model` 的带单位形式：对标量定理作用于能量量的实数值。
  这把代数公式与 kernel 的 `Quantity Dimension.energy` 接口连接起来。 -/
theorem cubicExtrapolateQuantity_eq_of_model
    {E : ℕ → Quantity Dimension.energy} {Einf : Quantity Dimension.energy}
    {A : ℝ} {n : ℕ}
    (hn : 2 ≤ n)
    (hEn : (E n).val = Einf.val + A / (n : ℝ) ^ 3)
    (hEm : (E (n - 1)).val = Einf.val + A / ((n - 1 : ℕ) : ℝ) ^ 3) :
    cubicExtrapolateQuantity n (E n) (E (n - 1)) = Einf := by
  ext
  simpa [cubicExtrapolateQuantity] using
    (cubicExtrapolate_eq_of_model
      (E := fun k : ℕ => (E k).val) (Einf := Einf.val) (A := A) (n := n)
      ⟨hn, hEn, hEm⟩)

end

end CORRCBS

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

/-
  Concrete witnesses and non-degeneracy checks for the cubic extrapolation
  (TH-000070).

  These checks show that the two-point model is nonempty with a nonzero
  amplitude and that the extrapolation formula is not merely the identity on
  `E_n`: it genuinely mixes the two successive cardinal energies.

  三次反幂外推的具体见证与非退化检查（TH-000070）。

  这些检查表明：两点模型在振幅非零时确实非空，且外推公式不只是对 `E_n` 的恒等
  映射，而是真正混合两个相邻基数的能量。
-/

namespace CORRCBS

open ChemLean.Kernel

noncomputable section

/-- The witness has `E_1 = 8`.

  见证满足 `E_1 = 8`。 -/
lemma quadraticWitness_one : quadraticWitness 1 = 8 := by
  norm_num [quadraticWitness]

/-- The witness has `E_2 = 1`.

  见证满足 `E_2 = 1`。 -/
lemma quadraticWitness_two : quadraticWitness 2 = 1 := by
  norm_num [quadraticWitness]

/-- The `n = 2` witness satisfies both inverse-cubic equations with limit `0`
and amplitude `8`.

  `n = 2` 的见证以极限 `0` 与振幅 `8` 满足两条三次反幂方程。 -/
theorem witness_n2_model : IsCubicTwoPointModel quadraticWitness 0 8 2 := by
  unfold IsCubicTwoPointModel
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [quadraticWitness]

/-- The extrapolation of the witness returns the limit `0`.

  见证的外推返回极限 `0`。 -/
theorem witness_n2_extrapolation :
    cubicExtrapolate 2 (quadraticWitness 2) (quadraticWitness 1) = 0 := by
  norm_num [cubicExtrapolate, cardinalCube, quadraticWitness]

/-- **Non-degeneracy of the two-point model.**  There is a model at `n = 2`
with nonzero amplitude and two distinct successive energies; hence the
hypotheses of the main theorem are simultaneously satisfiable in a nontrivial
way.

  **两点模型的非退化性。** 在 `n = 2` 处存在一个振幅非零、相邻能量互不相同的
  模型；因此主定理的假设可以以非平凡方式同时满足。 -/
theorem witness_n2_nondegenerate :
    IsCubicTwoPointModel quadraticWitness 0 8 2 ∧
      (8 : ℝ) ≠ 0 ∧ quadraticWitness 2 ≠ quadraticWitness 1 := by
  refine ⟨witness_n2_model, by norm_num, ?_⟩
  norm_num [quadraticWitness]

/-- **The formula is not a projection.**  On arbitrary input pairs the
extrapolation differs from the last cardinal energy; for example at `n = 2` the
pair `(E_2, E_1) = (1, 2)` gives `6/7`, not `1`.  Thus the model equations are
doing real work and the result is not a definitional restatement of `E_n`.

  **公式不是投影。** 对任意输入对，外推一般不等于最后一个基数能量；例如
  `n = 2`、`(E_2, E_1) = (1, 2)` 时结果为 `6/7` 而非 `1`。因此模型方程确实
  起作用，结论不是对 `E_n` 的定义性复述。 -/
theorem extrapolate_not_identity :
    ∃ (n : ℕ) (En Em : ℝ), 2 ≤ n ∧ cubicExtrapolate n En Em ≠ En := by
  refine ⟨2, 1, 2, by norm_num, ?_⟩
  norm_num [cubicExtrapolate, cardinalCube]

/-- The kernel unit interface is preserved: converting a real value to the
coherent-SI energy unit and reading it back returns the original value.

  kernel 单位接口保持：把实数值转换到相干 SI 能量单位再读回，得到原值。 -/
theorem energyUnit_valueIn_ofValue (x : ℝ) :
    energyUnit.valueIn (energyUnit.ofValue x) = x :=
  SIUnit.valueIn_ofValue energyUnit x

end

end CORRCBS
