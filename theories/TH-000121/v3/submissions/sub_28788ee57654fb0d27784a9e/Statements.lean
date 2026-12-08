/-
  Theory TH-000121 — van der Waals Equation and Critical-Point Constants
  Public statements module.

  The model is fixed in `Definitions.lean`: `p = R T/(V_m-b) - a/V_m^2` with
  `a > 0`, `b > 0`, and `V_m > b`.  The public results are:

  * `VDW.vdw_critical_point_unique`: every critical point, defined by
    `(∂p/∂V_m)_T = 0`, `(∂²p/∂V_m²)_T = 0`, `T > 0`, and `V_m > b`, has
    `V_m = 3 b` and `T = 8 a/(27 R b)`;
  * `VDW.vdw_critical_constants`: at `V_c = 3 b`, `T_c = 8 a/(27 R b)` the
    isotherm has a horizontal inflection, the pressure equals
    `p_c = a/(27 b^2)`, and `Z_c = 3/8`;
  * `VDW.vdw_critical_compressibility_factor`: `Z_c = 3/8` for every positive
    `a`, `b`, and gas constant;
  * `VDW.vdWPressure_at_critical`: the pressure value at `(V_c, T_c)` is
    `a/(27 b^2)`;
  * `VDW.vdWEquation_iff_pressure`: the product and pressure forms agree away
    from `V_m = b`.

  These results concern the analytic van der Waals equation only.  In
  particular they do not assert `Z_c = 3/8` for real fluids and do not impose a
  Maxwell phase-equilibrium construction below `T_c`.

  理论卡 TH-000121 —— van der Waals状态方程与临界点常数，公开陈述模块。

  模型由 `Definitions.lean` 固定：`p = R T/(V_m-b) - a/V_m^2`，其中 `a > 0`、
  `b > 0`、`V_m > b`。公开结果为：

  * `VDW.vdw_critical_point_unique`：任何由 `(∂p/∂V_m)_T = 0`、
    `(∂²p/∂V_m²)_T = 0`、`T > 0`、`V_m > b` 定义的临界点都满足
    `V_m = 3 b`、`T = 8 a/(27 R b)`；
  * `VDW.vdw_critical_constants`：在 `V_c = 3 b`、`T_c = 8 a/(27 R b)` 处，
    等温线具有水平拐点，压力等于 `p_c = a/(27 b^2)`，且 `Z_c = 3/8`；
  * `VDW.vdw_critical_compressibility_factor`：对任意正的 `a`、`b` 与气体常数，
    `Z_c = 3/8`；
  * `VDW.vdWPressure_at_critical`：`(V_c, T_c)` 处压力值为 `a/(27 b^2)`；
  * `VDW.vdWEquation_iff_pressure`：在 `V_m ≠ b` 处乘积形式与压力形式一致。

  这些结果只涉及解析 van der Waals 方程。特别地，它们不断言真实流体满足
  `Z_c = 3/8`，也不在 `T_c` 以下施加 Maxwell 相平衡构造。
-/
import Proofs
