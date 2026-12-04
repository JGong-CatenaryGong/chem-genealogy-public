/-
  Cubic correlation-energy basis-set extrapolation (TH-000070), theory root.

  The package formalises the card's inverse-cubic two-point model for
  correlation energies in a correlation-consistent basis hierarchy: under
  `E_n^corr = E_inf^corr + A/n^3` and
  `E_{n-1}^corr = E_inf^corr + A/(n-1)^3` with common `E_inf^corr` and `A`, the
  complete-basis-set limit is the displayed rational combination of the two
  successive cardinal energies.  The result is an exact algebraic consequence
  of the model and is deliberately conditional: it makes no claim about
  arbitrary basis sets or energies outside the asymptotic regime.  The main
  declaration is `CORRCBS.cubicCorrelationExtrapolation` in `Statements.lean`.

  相关能的三次反幂基组外推（TH-000070）理论根文件。

  本包形式化理论卡中相关一致基组序列的相关能三次反幂两点模型：在相同
  `E_inf^corr` 与 `A` 下，若
  `E_n^corr = E_inf^corr + A/n^3` 且
  `E_{n-1}^corr = E_inf^corr + A/(n-1)^3`，则完全基组极限等于两个相邻基数能量的
  所示有理组合。该结果是模型的严格代数推论，并且刻意保持条件性：不对任意基组或
  渐近区之外的能量作任何断言。主声明见 `Statements.lean` 中的
  `CORRCBS.cubicCorrelationExtrapolation`。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
