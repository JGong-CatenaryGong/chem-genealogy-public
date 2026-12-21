/-
  ChemLean.CHRATIO — Concrete non-vacuity and selectivity checks.

  【中文】具体见证取 $q_{AB}=1,q_{BA}=10,k_A=1,k_B=100$，从而
  $K_{AB}=1/10$、$R_{B/A}=10$。在 $t=1$ 时 $[B]=1/10<[A]=1$，但
  $[P_B]=10>[P_A]=1$，直接实例化主定理并展示少数布居构象主导产物分布。

  [English] The concrete witness takes $q_{AB}=1,q_{BA}=10,k_A=1,k_B=100$, hence
  $K_{AB}=1/10$ and $R_{B/A}=10$. At $t=1$, $[B]=1/10<[A]=1$ but
  $[P_B]=10>[P_A]=1$, directly instantiating the primary theorem and exhibiting
  product dominance by the less populated conformer.
-/

import Proofs.CurtinHammett
import Mathlib.Tactic.NormNum

namespace ChemLean.CHRATIO

open ChemLean.Kernel

/-- 【中文】主定理在具体见证模型上的非空实例。
    [English] A non-vacuous instance of the primary theorem in the concrete witness
    model. -/
lemma witness_product_ratio_core :
    witnessNetwork.PB.conc 1 / witnessNetwork.PA.conc 1 =
      branchingRatio witnessNetwork := by
  apply product_ratio witnessNetwork (by norm_num)
  norm_num [witnessNetwork]

/-- 【中文】具体见证中的产物比严格等于 $10$。
    [English] The product ratio in the concrete witness is strictly equal to $10$. -/
lemma witness_product_ratio_eq_ten_core :
    witnessNetwork.PB.conc 1 / witnessNetwork.PA.conc 1 = 10 := by
  rw [witness_product_ratio_core]
  norm_num [branchingRatio, witnessNetwork, witnessPreEquilibrium,
    PreEquilibriumApprox.K_eq]

/-- 【中文】较少布居的 $B$ 在 $t=1$ 时同时满足 $[B]<[A]$ 与 $[P_B]>[P_A]$。
    [English] The less populated $B$ satisfies both $[B]<[A]$ and $[P_B]>[P_A]$ at
    $t=1$. -/
lemma witness_minor_conformer_dominates_core :
    witnessNetwork.B.conc 1 < witnessNetwork.A.conc 1 ∧
      witnessNetwork.PA.conc 1 < witnessNetwork.PB.conc 1 := by
  norm_num [witnessNetwork]

end ChemLean.CHRATIO
