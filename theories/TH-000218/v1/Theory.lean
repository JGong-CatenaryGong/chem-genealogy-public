/-
  ChemLean — Exact Kohn–Sham Ionization-Potential Theorem and Piecewise Linearity
  TH-000218 v1, discipline v2.

  精确 Kohn–Sham 电离势定理与分段线性。

  The exact ground-state energy is represented numerically in joules.  For an
  integer `N` with both required ground states, the model exposes
  $-\epsilon_{\mathrm{HOMO}}=E(N-1)-E(N)=I$ with $I>0$.  On every admissible
  integer interval and for $0\leq\delta\leq1$,
  $$E(M+\delta)=(1-\delta)E(M)+\delta E(M+1).$$

  The mathematical development proves continuity on each admissible closed
  interval and, when all such intervals are admissible, on all of `ℝ`.  The
  global proof uses the locally finite closed cover by `[M,M+1]`; consequently
  the endpoint values agree even though the left and right slopes may differ.
  `rightSlope`, `leftSlope` and `derivativeJump` provide the relational interface
  for that last statement.  No universal nonzero jump is asserted.

  数值能量以焦耳表示。对两个所需基态均存在的整数 `N`，模型给出
  $-\epsilon_{\mathrm{HOMO}}=E(N-1)-E(N)=I$ 且 $I>0$；在每个可容许整数区间上，
  能量满足上述仿射公式。数学部分证明逐区间连续性，并在所有区间可容许时证明全空间
  连续性。端点值一致，但左右斜率可以不同；并不断言所有体系都有非零跳变。

  Scope: the exact HOMO law and the mixed-state constrained-search affine law are
  explicit physical premises of `ExactKSModel`.  This artifact does not derive
  them from a many-body Hamiltonian, assign experimental meaning to every orbital
  level, assert piecewise linearity of approximate functionals, or claim exactness
  of Koopmans' frozen-orbital Hartree–Fock relation.

  范围：精确 HOMO 定律与混合态约束搜索仿射律是 `ExactKSModel` 的显式物理前提。
  本工件不从多体 Hamilton 量推导它们，不赋予每个轨道能级直接实验意义，不断言近似
  泛函分段线性，也不声称 Koopmans 冻结轨道 Hartree–Fock 关系精确成立。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

#print axioms ChemLean.KSIPT.ExactKSModel.exact_kohn_sham_package
#print axioms ChemLean.KSIPT.ExactKSModel.homo_ionization
#print axioms ChemLean.KSIPT.ExactKSModel.energy_affine_of_admissible
#print axioms ChemLean.KSIPT.ExactKSModel.continuousOn_energy_interval
#print axioms ChemLean.KSIPT.ExactKSModel.continuous_energy
#print axioms ChemLean.KSIPT.ExactKSModel.linearModel_global_continuity
#print axioms ChemLean.KSIPT.kink_slope_jump_ne_zero
