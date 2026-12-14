/-
  ChemLean — Kato Electron–Nuclear and Electron–Electron Cusp Conditions
  TH-000213 v1, discipline v2.

  Kato 电子–核与电子–电子尖点条件。

  In Hartree atomic units, the first singular coefficient of an exact local
  Coulomb radial equation obeys `(ℓ+1) ψ'(0) = μ q ψ(0)`.  This artifact proves
  the general derivative formula and specializes it to the electron–nuclear
  `(0,1,-Z)`, opposite-spin `(0,1/2,1)`, and parallel-spin rank-one `(1,1/2,1)`
  channels.  The conclusions are precisely the coefficients `-Z`, `1/2`, and
  `1/4`.  The proof is algebraic cancellation of a nonzero positive integer
  factor, not unfolding a definition of the desired cusp conditions.

  在 Hartree 原子单位下，精确局域 Coulomb 径向方程的首个奇异系数满足
  `(ℓ+1) ψ'(0) = μ q ψ(0)`。本工件证明一般导数公式，并实例化到电子–核
  `(0,1,-Z)`、异自旋 `(0,1/2,1)` 与同自旋一阶 `(1,1/2,1)` 通道，得到
  `-Z`、`1/2`、`1/4`。证明是消去正整数因子的代数推导，而非展开目标尖点定义。

  Scope: the radial profiles are scalar projections with spectator coordinates
  fixed.  The local balances and projected radial differentiability are explicit
  model premises; this artifact does not derive them from a fully formalized
  many-body Hamiltonian.  It imposes no nonzero-value condition and proves that
  a node forces zero projected radial derivative.  It also proves the separate
  smooth-even-profile zero-derivative result relevant to Gaussian-only models.
  No claim is made for smeared nuclei, pseudopotentials, or relativistic models.

  范围：径向剖面是其余坐标固定的标量投影。局域平衡与投影径向可微性是显式
  模型前提；本工件不从完整形式化的多体 Hamilton 量推导它们，也不附加非零值
  条件，并证明节点导致零投影径向导数。另证明与 Gaussian-only 模型相关的
  光滑偶剖面零导数结论；不对弥散核、赝势或相对论模型作结论。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

#print axioms ChemLean.KATO.kato_cusp_conditions
#print axioms ChemLean.KATO.kato_cusp_conditions_unpacked
#print axioms ChemLean.KATO.electronNuclear_cusp
#print axioms ChemLean.KATO.oppositeSpin_cusp
#print axioms ChemLean.KATO.parallelSpin_cusp
#print axioms ChemLean.KATO.radialDerivative_eq
#print axioms ChemLean.KATO.radialDerivative_eq_zero_of_value_eq_zero
#print axioms ChemLean.KATO.smooth_even_radial_derivative_zero
#print axioms ChemLean.KATO.Examples.nonempty_electronNuclear
#print axioms ChemLean.KATO.Examples.nonempty_oppositeSpin
#print axioms ChemLean.KATO.Examples.nonempty_parallelSpin
#print axioms ChemLean.KATO.Examples.nodal_channel
