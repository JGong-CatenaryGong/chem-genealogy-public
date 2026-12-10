import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Definitions for the Bateman decay-chain model

理论卡 TH-000137 —— Bateman 衰变链方程与矩阵指数解（BATEMAN）。
本模块给出模型所需的本地定义：下双对角衰变矩阵、留数求和系数、衰变常数乘积以及
各核素的数量轨迹。概念在共享 kernel `kernel-1.0.0` 中没有现成定义，因此这里以
`provisional` 定义给出，并在 report 的 `kernel_gaps` 中保持为空。

This module provides the local definitions for the Bateman decay-chain model of
theory card TH-000137: the lower bidiagonal decay matrix, the residue-sum
coefficient, the product of decay constants, and the abundance trajectory of
each member of the chain. The shared kernel `kernel-1.0.0` contains no existing
notion of a decay chain, so these are provisional definitions and `kernel_gaps`
stays empty.

Conventions 约定:
* `lam : ℕ → ℝ` is the decay-constant sequence, zero-indexed: `lam k` is the
  decay constant of the `k+1`-st chain member, written `λ_{k+1}` in the card.
* `N0 : ℝ` is the initial abundance of the unique parent, `N_1(0)` in the card.
* Abundances are numbers of nuclei (dimensionless count) and time is in seconds;
  the decay constants therefore have unit `s⁻¹`.
-/

namespace Bateman

open scoped BigOperators Matrix.Norms.Frobenius
open Polynomial Finset

noncomputable section

/-! ## Index conventions and hypothesis predicates -/

/-- Distinctness of the first `m+1` decay constants: `lam 0, …, lam m` are pairwise distinct.
`lam 0, …, lam m` 两两互异。 -/
def DistinctOn (lam : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ a b, a ≤ m → b ≤ m → lam a = lam b → a = b

/-- Positivity of the first `m+1` decay constants.
前 `m+1` 个衰变常数均为正。 -/
def PositiveOn (lam : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ a, a ≤ m → 0 < lam a

/-- Node set of the residue sum for the `i+1`-st chain member, i.e. `{0, …, i}`.
第 `i+1` 个链成员的留数求和节点集 `{0, …, i}`。 -/
def nodeSet (i : ℕ) : Finset ℕ := Finset.range (i + 1)

/-- Bateman denominator `∏_{j ∈ s, j ≠ k} (lam j - lam k)`, the residue denominator
attached to node `k` and node set `s`.
留数分母 `∏_{j ∈ s, j ≠ k} (lam j - lam k)`。 -/
def batemanDenom (lam : ℕ → ℝ) (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ j ∈ s.erase k, (lam j - lam k)

/-- Residue sum `∑_{k ∈ s} e^{-lam k · t} / ∏_{j ≠ k} (lam j - lam k)` attached to a node set `s`.
节点集 `s` 上的留数求和。 -/
def residueSum (lam : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ s, Real.exp (-(lam k) * t) * (batemanDenom lam s k)⁻¹

/-- Product `∏_{j < i} lam j` of the decay constants of all ancestors of species `i`;
the empty product for `i = 0` is `1`.
第 `i+1` 个核素的祖先衰变常数乘积 `∏_{j < i} lam j`；`i = 0` 时为空积 `1`。 -/
def rateProduct (lam : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, lam j

/-- Bateman abundance of species `i` (zero-indexed), i.e. the card's `N_{i+1}`:
`N_1(0) · ∏_{j<i} lam j · ∑_{k≤i} e^{-lam k t} / ∏_{j≤i, j≠k} (lam j - lam k)`.
第 `i+1` 个核素的 Bateman 数量。 -/
def abundance (lam : ℕ → ℝ) (N0 : ℝ) (i : ℕ) : ℝ → ℝ :=
  fun t => N0 * rateProduct lam i * residueSum lam (nodeSet i) t

/-- The abundance vector of an `n`-member chain, indexed by `Fin n`.
`n` 个成员组成的衰变链的数量向量，用 `Fin n` 编号。 -/
def abundanceVector (lam : ℕ → ℝ) (N0 : ℝ) (n : ℕ) : ℝ → (Fin n → ℝ) :=
  fun t i => abundance lam N0 i.val t

/-- Initial abundance vector: only the parent `N_1(0)` is populated.
初始数量向量：仅母核素非零。 -/
def initialVector (N0 : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun i => if i.val = 0 then N0 else 0

/-- Lower bidiagonal decay matrix: diagonal entries `-lam i`, subdiagonal entries `lam i`,
so that the chain balance equations read `Ṅ = A N`.
下双对角衰变矩阵：对角元为 `-lam i`，次对角元为 `lam i`，使链式平衡方程写成 `Ṅ = A N`。 -/
def decayMatrix (lam : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then -(lam i.val)
    else if i.val = j.val + 1 then lam j.val
    else 0

/-- Matrix-exponential trajectory of the matrix form of the chain, starting from `v`.
矩阵形式的链的矩阵指数轨迹，初值为 `v`。 -/
def matrixExpFlow (lam : ℕ → ℝ) (n : ℕ) (v : Fin n → ℝ) : ℝ → (Fin n → ℝ) :=
  fun t => Matrix.mulVec (NormedSpace.exp (t • decayMatrix lam n)) v

end

end Bateman
