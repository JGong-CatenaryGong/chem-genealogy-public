/-
  Theory TH-000062 — MPA
  Statements.lean — 卡片陈述的公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 基函数总布居的卡片公式
     $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
     等于 Mulliken 对角元 $(PS)_{\mu\mu}$（`PopulationModel.psDiagonal_eq_grossPopulationBasis`）；
  2. 原子总布居 $N_A=\sum_{\mu\in A}N_\mu=\sum_{\mu\in A}(PS)_{\mu\mu}$
     （`PopulationModel.atomPopulation_eq_atomPsDiagonal`）；
  3. 总布居守恒 $\sum_\mu N_\mu=\sum_A N_A=N$
     （`PopulationModel.sum_grossPopulationBasis_eq_electronNumber`、
     `PopulationModel.sum_atomPopulation_eq_electronNumber`）；
  4. 净电荷守恒 $\sum_A Q_A=\sum_A Z_A-N$（`PopulationModel.sum_netCharge_eq`）；
  5. 主定理 `PopulationModel.mullikenConservation` 打包以上结论；
  6. 解包定理 `mullikenConservationExplicit` 直接以原始数据陈述同一组结论。

  【English】This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. the card-form gross basis-function population
     $N_\mu=\sum_i n_i[c_{\mu i}^2+\sum_{\nu\ne\mu}c_{\mu i}c_{\nu i}S_{\mu\nu}]$
     equals the Mulliken diagonal $(PS)_{\mu\mu}$ (`PopulationModel.psDiagonal_eq_grossPopulationBasis`);
  2. the atomic gross population $N_A=\sum_{\mu\in A}N_\mu=\sum_{\mu\in A}(PS)_{\mu\mu}$
     (`PopulationModel.atomPopulation_eq_atomPsDiagonal`);
  3. total-population conservation $\sum_\mu N_\mu=\sum_A N_A=N$
     (`PopulationModel.sum_grossPopulationBasis_eq_electronNumber`,
     `PopulationModel.sum_atomPopulation_eq_electronNumber`);
  4. net-charge conservation $\sum_A Q_A=\sum_A Z_A-N$ (`PopulationModel.sum_netCharge_eq`);
  5. the main theorem `PopulationModel.mullikenConservation` bundles the conclusions;
  6. the unpacking theorem `mullikenConservationExplicit` states the same conclusions directly
     in terms of the raw data.
-/
import Proofs

open scoped BigOperators
open Finset

namespace Mulliken

variable {Basis Orbital Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Orbital] [DecidableEq Orbital]
variable [Fintype Atom] [DecidableEq Atom]

/-- 公开主定理：Mulliken 约定的四条代数守恒恒等式。
Public main theorem: the four algebraic conservation identities of the Mulliken convention. -/
theorem mullikenPopulationConservation (M : PopulationModel Basis Orbital Atom) :
    (∀ μ, M.grossPopulationBasis μ = M.psDiagonal μ) ∧
    (∑ μ, M.grossPopulationBasis μ = M.electronNumber) ∧
    (∑ A, M.atomPopulation A = M.electronNumber) ∧
    (∑ A, M.netCharge A = M.totalNuclearCharge - M.electronNumber) :=
  M.mullikenConservation

/-- 公开陈述：$\sum_\mu N_\mu=N$。
Public statement: $\sum_\mu N_\mu=N$. -/
theorem totalGrossPopulation_eq_electronNumber (M : PopulationModel Basis Orbital Atom) :
    (∑ μ, M.grossPopulationBasis μ) = M.electronNumber :=
  M.sum_grossPopulationBasis_eq_electronNumber

/-- 公开陈述：$\sum_A N_A=N$。
Public statement: $\sum_A N_A=N$. -/
theorem totalAtomicPopulation_eq_electronNumber (M : PopulationModel Basis Orbital Atom) :
    (∑ A, M.atomPopulation A) = M.electronNumber :=
  M.sum_atomPopulation_eq_electronNumber

/-- 公开陈述：$N_A=\sum_{\mu\in A}(PS)_{\mu\mu}$。
Public statement: $N_A=\sum_{\mu\in A}(PS)_{\mu\mu}$. -/
theorem atomicPopulation_eq_psDiagonal_sum (M : PopulationModel Basis Orbital Atom) (A : Atom) :
    M.atomPopulation A
      = ∑ μ ∈ (Finset.univ.filter (fun μ => M.atomOf μ = A)), M.psDiagonal μ :=
  M.atomPopulation_eq_atomPsDiagonal A

/-- 公开陈述：$\sum_A Q_A=\sum_A Z_A-N$。
Public statement: $\sum_A Q_A=\sum_A Z_A-N$. -/
theorem totalNetCharge_eq (M : PopulationModel Basis Orbital Atom) :
    (∑ A, M.netCharge A) = M.totalNuclearCharge - M.electronNumber :=
  M.sum_netCharge_eq

end Mulliken
