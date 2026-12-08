/-
  Theory TH-000121 — van der Waals Equation and Critical-Point Constants
  Root module.

  The card describes the one-mole analytic van der Waals equation
  `(p + a/V_m^2)(V_m-b) = R T`, with `a > 0`, `b > 0`, `V_m > b`, and its
  critical point defined by a horizontal inflection of the critical isotherm.
  This artifact formalises the pressure function
  `p = R T/(V_m-b) - a/V_m^2`, its first and second derivatives, the critical
  point predicate comprising positive temperature, the physical domain, and the
  vanishing of both derivatives, and the exact critical constants
  `V_c = 3 b`, `T_c = 8 a/(27 R b)`, `p_c = a/(27 b^2)`, and
  `Z_c = p_c V_c/(R T_c) = 3/8`.

  The main results separate existence from uniqueness:
  `VDW.vdw_critical_constants` proves that the displayed constants do produce a
  critical point and satisfy the pressure and compressibility formulas, while
  `VDW.vdw_critical_point_unique` proves that any critical point in the stated
  domain must have those volume and temperature.  The product and pressure forms
  of the equation are proved equivalent away from `V_m = b`.

  The formalisation is restricted to the analytic equation of state.  The card
  explicitly does not claim that real fluids have `Z_c = 3/8`, and it does not
  claim that the unmodified equation enforces the Maxwell construction below
  `T_c`; neither assertion is formalised here.  The differentiability needed to
  write the two partial derivatives is supplied by the real-analytic form of
  the pressure function.

  理论卡 TH-000121 —— van der Waals状态方程与临界点常数，根模块。

  理论卡描述一摩尔的解析 van der Waals 方程
  `(p + a/V_m^2)(V_m-b) = R T`，其中 `a > 0`、`b > 0`、`V_m > b`，其临界点由
  临界等温线的水平拐点定义。本工件形式化压力函数
  `p = R T/(V_m-b) - a/V_m^2`、它的一阶与二阶导数、由正温度、物理域以及两个
  导数均为零组成的临界点谓词，以及精确临界常数
  `V_c = 3 b`、`T_c = 8 a/(27 R b)`、`p_c = a/(27 b^2)`、
  `Z_c = p_c V_c/(R T_c) = 3/8`。

  主要结果把存在性与唯一性分开：`VDW.vdw_critical_constants` 证明上述常数确实
  给出临界点并满足压力与压缩因子公式，`VDW.vdw_critical_point_unique` 证明在
  所述域内任何临界点都必须具有这些体积与温度。方程乘积形式与压力形式在
  `V_m ≠ b` 处被证明等价。

  形式化限于解析状态方程。理论卡明确不断言真实流体满足 `Z_c = 3/8`，也不断言
  未经修正的方程在 `T_c` 以下实现 Maxwell 构造；本工件不形式化这两项断言。写出
  两个偏导数所需的可微性由压力函数的实解析形式提供。
-/
import Definitions
import Proofs
import Statements
