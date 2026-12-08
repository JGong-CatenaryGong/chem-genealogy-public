/-
  PIB — definitions for the particle in an infinite square well (TH-000157).

  Model / 模型:
  A single particle of mass `m` in a one-dimensional well `0 ≤ x ≤ L` with
  `V = 0` inside and `V = ∞` outside.  The card's closed-form spectrum and
  eigenfunctions are represented as real functions of the parameters
  `h` (Planck constant), `m`, `L`, and the quantum number `n`:

  * `wellEnergy h m L n = h² n² / (8 m L²)`;
  * `wellWavefunction L n x = √(2/L) sin(n π x / L)`;
  * `kineticCoefficient h m = (h/(2π))² / (2m)`, the coefficient of the
    second derivative in the time-independent Schrödinger equation;
  * `boxEnergy h m a b c v`, the three-dimensional box energy for the triple
    `v = (n_x, n_y, n_z)` and edge lengths `a, b, c`;
  * `interiorNodeSet L n`, the finite set `{k L / n | 1 ≤ k < n}` of the
    `n - 1` interior nodes of `ψ_n`.

  All parameters are plain real numbers in coherent SI units; positivity
  hypotheses are kept explicit in the theorems rather than hidden in a
  structure.  The only structure used is the shared kernel interface
  `ChemLean.Kernel.SpectralModel`, instantiated with the card's ground level
  `n = 1` at index `0`.

  单粒子一维无限深方势阱。卡片给出的闭式能谱与波函数表示为参数
  `h`（普朗克常数）、`m`、`L` 与量子数 `n` 的实函数：
  `wellEnergy h m L n = h² n² / (8 m L²)`；
  `wellWavefunction L n x = √(2/L) sin(n π x / L)`；
  `kineticCoefficient h m = (h/(2π))² / (2m)`；
  `boxEnergy` 为三维箱能；`interiorNodeSet L n` 为 `ψ_n` 的 `n - 1` 个内部
  节点组成的有限集。所有参数都是相干 SI 单位下的实数，正性假设在定理中
  显式给出，不藏进结构；唯一使用的结构是共享 kernel 接口
  `ChemLean.Kernel.SpectralModel`，把卡片的基态 `n = 1` 放在索引 `0`。
-/
import ChemLean.Kernel.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt

namespace PIB

open ChemLean.Kernel

/-- One-dimensional infinite-well energy `E_n = h² n² / (8 m L²)`.

一维无限深势阱能级 `E_n = h² n² / (8 m L²)`。 -/
noncomputable def wellEnergy (h m L : ℝ) (n : ℕ) : ℝ :=
  h ^ 2 / (8 * m * L ^ 2) * (n : ℝ) ^ 2

/-- Infinite-well eigenfunction `ψ_n(x) = √(2/L) sin(n π x / L)`.

无限深势阱本征函数 `ψ_n(x) = √(2/L) sin(n π x / L)`。 -/
noncomputable def wellWavefunction (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L)

/-- Coefficient `(h/(2π))² / (2m)` of the second derivative in the
time-independent Schrödinger equation.

定态薛定谔方程中二阶导数项的系数 `(h/(2π))² / (2m)`。 -/
noncomputable def kineticCoefficient (h m : ℝ) : ℝ :=
  (h / (2 * Real.pi)) ^ 2 / (2 * m)

/-- A triple `(n_x, n_y, n_z)` of positive box quantum numbers.

三维箱量子数三元组 `(n_x, n_y, n_z)`。 -/
def BoxIndex : Type := ℕ × ℕ × ℕ

/-- Three-dimensional box energy
`E = h² (8m)⁻¹ (n_x²/a² + n_y²/b² + n_z²/c²)`.

三维箱能量 `E = h² (8m)⁻¹ (n_x²/a² + n_y²/b² + n_z²/c²)`。 -/
noncomputable def boxEnergy (h m : ℝ) (a b c : ℝ) (v : BoxIndex) : ℝ :=
  h ^ 2 / (8 * m) *
    ((v.1 : ℝ) ^ 2 / a ^ 2 + (v.2.1 : ℝ) ^ 2 / b ^ 2 + (v.2.2 : ℝ) ^ 2 / c ^ 2)

/-- An energy level is degenerate in a three-dimensional box when two
distinct positive quantum-number triples realize it.

三维箱中某能级简并：存在两个不同量子数三元组实现同一能量。 -/
def IsDegenerate3D (h m : ℝ) (a b c : ℝ) (E : ℝ) : Prop :=
  ∃ v w : BoxIndex, v ≠ w ∧ boxEnergy h m a b c v = E ∧ boxEnergy h m a b c w = E

/-- The finite set `{k L / n | 1 ≤ k < n}` of interior nodes of `ψ_n`.

`ψ_n` 的内部节点有限集 `{k L / n | 1 ≤ k < n}`。 -/
noncomputable def interiorNodeSet (L : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (n - 1)).image (fun k : ℕ => (k : ℝ) * L / n)

/-- The shared kernel spectral interface instantiated with the card's ground
level `n = 1` at index `0`: `energy k = E_{k+1}`.

共享 kernel 谱接口的实例化：索引 `k` 对应卡片的 `n = k + 1`，即
`energy k = E_{k+1}`，基态 `n = 1` 位于索引 `0`。 -/
noncomputable def spectralModel (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    SpectralModel where
  energy n := wellEnergy h m L (n + 1)
  ground_le n := by
    unfold wellEnergy
    have hcoef : 0 ≤ h ^ 2 / (8 * m * L ^ 2) := by positivity
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hcoef]
  convention :=
    { symbol := "E_n"
      unit := "J (coherent SI)"
      reference := "infinite square well, ground level n = 1 at index 0" }

end PIB
