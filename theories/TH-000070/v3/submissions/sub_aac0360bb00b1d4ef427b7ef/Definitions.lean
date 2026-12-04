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
import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic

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
