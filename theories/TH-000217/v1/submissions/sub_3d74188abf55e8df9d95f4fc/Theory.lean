/-
  Entry module for TH-000217: Matrix Product State Variational Energy Bounds
  (version 1).

  TH-000217 入口模块：矩阵乘积态的变分能量界（第 1 版）。

  Main results:
  * `MPS.variational_upper_bound`:
      for a finite-dimensional Hamiltonian `H` with exact ground energy `E_0`,
      every normalized matrix product state of bond dimension `M ≥ 1` has
      expectation at least `E_0`, hence `E_0 ≤ E_M`.
  * `MPS.manifoldEnergy_antitone`:
      if `M₁ ≤ M₂`, zero-padding unused Schmidt channels embeds the
      bond-dimension-`M₁` manifold into the bond-dimension-`M₂` manifold, hence
      `E_{M₂} ≤ E_{M₁}`.
  * `MPS.exact_recovery_of_maxSchmidtRank_le` and
    `MPS.exact_recovery_of_cutRank_bound`:
      if the exact ground state has maximum Schmidt rank `r_max ≤ M` across
      every bipartition (respectively every cut rank is at most `r ≤ M`), then
      the exact ground state belongs to `M_M` and `E_M = E_0`.
  * `MPS.hasFactorRank_mono` and `MPS.hasFactorRank_schmidtRank_le`:
      explicit bond-factorizations with `M` channels are monotone under
      zero-padding and have Schmidt rank at most `M`.
  * `MPS.witnessSystem`, `MPS.witness_exact_recovery`,
    `MPS.witness_antitone_instance`:
      a concrete two-level witness (non-vacuity of the hypotheses and theorem
      instances).

  The statements concern the infimum over the entire normalized MPS manifold
  and make no assertion about DMRG initialization, sweep sequences, local
  minima, global algorithmic convergence, or excited-state selection.

  TH-000217 结论针对整个归一化 MPS 流形上的下确界，不声称任何特定 DMRG
  初始化或扫描序列必然收敛到全局最优，也不声称特定激发态选择。
-/
import Statements
import Proofs
