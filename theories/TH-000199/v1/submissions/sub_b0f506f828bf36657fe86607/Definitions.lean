/-
  Definitions for TH-000199: Finite Continuous-Time Markov Chains and
  Kolmogorov Equations.

  TH-000199 定义层：有限连续时间 Markov 链、速率矩阵、矩阵指数、不可约性、
  平稳分布与行向量演化。所有定义均在有限状态空间 `S` 上以实矩阵直接陈述，
  不引入理论卡之外的桥前提或公理。
-/
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Stochastic

open scoped Matrix Matrix.Norms.Operator BigOperators Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

namespace CTMC

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Matrices on the finite state space `S` over `ℝ`. -/
abbrev Mat (S : Type*) := Matrix S S ℝ

/-- Matrix exponential `P(t) = e^{tQ} = NormedSpace.exp (t • Q)`.
    Note that `NormedSpace.exp` only depends on the `ℚ`-algebra structure;
    the operator norm instance merely supplies the analytic lemmas. -/
noncomputable def expQ (t : ℝ) (Q : Mat S) : Mat S :=
  NormedSpace.exp (t • Q)

/-- A finite-state continuous-time Markov generator (rate matrix):
    off-diagonal entries are nonnegative rates in `s⁻¹`, and the diagonal is
    minus the sum of the off-diagonal entries in the same row. -/
def IsRateMatrix (Q : Mat S) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧
    (∀ i, Q i i = -∑ j ∈ Finset.univ.erase i, Q i j)

/-- Row-vector action of an exponential semigroup on a row probability vector:
    `p(t) = p(0) P(t)`. -/
noncomputable def rowEvolution (p0 : S → ℝ) (Q : Mat S) (t : ℝ) : S → ℝ :=
  p0 ᵥ* expQ t Q

/-- Uniformization shift `λ = 1 + ∑ i (-Qᵢᵢ) > 0`. -/
noncomputable def rateShift (Q : Mat S) : ℝ :=
  1 + ∑ i, (-(Q i i))

/-- Uniformized nonnegative matrix `A = I + λ⁻¹ Q`. -/
noncomputable def uniformizedMatrix (Q : Mat S) : Mat S :=
  1 + (rateShift Q)⁻¹ • Q

/-- A directed path of strictly positive transition rates. -/
inductive PosPath (Q : Mat S) : S → S → Prop
  | edge {i j : S} : 0 < Q i j → PosPath Q i j
  | trans {i j k : S} : PosPath Q i j → PosPath Q j k → PosPath Q i k

/-- Irreducibility: every ordered pair of distinct states is connected by a
    directed path of positive rates. -/
def Irreducible (Q : Mat S) : Prop :=
  ∀ i j : S, i ≠ j → PosPath Q i j

/-- ℓ¹ distance between two vectors on `S`: `∑ i, |v i|`. -/
noncomputable def l1 (v : S → ℝ) : ℝ :=
  ∑ i, |v i|

/-- Probability row vector: nonnegative entries summing to one. -/
def IsProb (μ : S → ℝ) : Prop :=
  (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1

/-- Stationary distribution for a rate matrix `Q`: a probability row vector
    `π` satisfying the balance equation `π Q = 0`. -/
def Stationary (Q : Mat S) (π : S → ℝ) : Prop :=
  IsProb π ∧ π ᵥ* Q = 0

/-- Dirac probability vector concentrated at state `i`. -/
def deltaVec (i : S) : S → ℝ := fun j => if j = i then 1 else 0

/-- The `i`-th row of a matrix, as a function `S → ℝ`. -/
def rowFun (A : Mat S) (i : S) : S → ℝ := fun j => A i j

end CTMC
