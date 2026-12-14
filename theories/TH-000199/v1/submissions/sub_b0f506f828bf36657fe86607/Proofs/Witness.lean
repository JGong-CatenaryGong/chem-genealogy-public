/-
  Concrete witnesses for TH-000199.

  TH-000199 具体见证：在有限状态空间 `Fin 2` 上给出二状态速率矩阵、
  不可约性、均匀平稳分布以及若干主定理的具体实例，用于非平凡性检查。
-/
import Statements

open scoped Matrix Matrix.Norms.Operator BigOperators Topology
open Filter

namespace CTMC

/-- Two-state generator with unit rates:
    `Q = [[-1, 1], [1, -1]]`. -/
def twoStateQ : Mat (Fin 2) := fun i j => if i = j then (-1 : ℝ) else 1

/-- Uniform distribution `(1/2, 1/2)` on `Fin 2`. -/
noncomputable def uniformTwo : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)

lemma witness_rateMatrix : IsRateMatrix twoStateQ := by
  constructor
  · intro i j hij
    simp [twoStateQ, hij]
  · intro i
    fin_cases i <;> simp [twoStateQ, Fin.sum_univ_two]

lemma witness_irreducible : Irreducible twoStateQ := by
  intro i j hij
  apply PosPath.edge
  simp [twoStateQ, hij]

lemma witness_stationary : Stationary twoStateQ uniformTwo := by
  constructor
  · constructor
    · intro i
      simp [uniformTwo]
    · norm_num [uniformTwo, Fin.sum_univ_two]
  · funext j
    fin_cases j <;>
      norm_num [uniformTwo, twoStateQ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma witness_expQ_stochastic :
    expQ 1 twoStateQ ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  expQ_stochastic witness_rateMatrix (by norm_num)

lemma witness_expQ_semigroup :
    expQ (1 + 1) twoStateQ = expQ 1 twoStateQ * expQ 1 twoStateQ :=
  expQ_add 1 1 twoStateQ

lemma witness_joint_solution :
    expQ 0 twoStateQ = 1 ∧
      (∀ t : ℝ, HasDerivAt (fun u : ℝ => expQ u twoStateQ)
        (expQ t twoStateQ * twoStateQ) t) ∧
      (∀ t : ℝ, HasDerivAt (fun u : ℝ => expQ u twoStateQ)
        (twoStateQ * expQ t twoStateQ) t) :=
  expQ_joint_solution twoStateQ

lemma witness_stationary_unique (σ : Fin 2 → ℝ)
    (hσ : Stationary twoStateQ σ) : σ = uniformTwo :=
  irreducible_stationary_unique witness_rateMatrix witness_irreducible hσ witness_stationary

lemma witness_tendsto :
    ∀ i j : Fin 2,
      Tendsto (fun t : ℝ => expQ t twoStateQ i j) atTop (𝓝 (uniformTwo j)) :=
  irreducible_expQ_tendsto witness_rateMatrix witness_irreducible witness_stationary

end CTMC
