/-
  Entry module for the relation between TH-000233 (DECAYID: structural
  identifiability of an ordered two-exponential fluorescence decay) and
  TH-000239 (EXCIMERKIN: dynamic excimer formation and delayed long-wavelength
  emission).

  The main result `ChemRelation.Result` proves a trace-level conditional
  composition on the total excited-state population `N_M + N_D`:

  * `totalOnLeft r` is left-admissible exactly when `k_D < k_M`;
  * under `k_D < k_M`, the left trace equals the right total population and
    `DECAYID.main_uniqueness` identifies any left-admissible representation of
    that total trace as `totalOnLeft r`;
  * every left-admissible trace is realized as the total population of a
    positive right model satisfying `k_D < k_M`;
  * the direct excimer channel is only a *signed* two-exponential record with
    negative fast amplitude, has zero initial value and positive initial
    slope, and never equals a left-admissible trace;
  * the direct-channel no-go persists in the degenerate case.

  This is not a claim of full model equivalence or parameter-tuple equivalence
  between the two theories, nor a claim that the left intensity and the right
  total population are the same physical observable.  The left two-exponential
  components are mathematical components, not identified with the right
  monomer and excimer species.

  入口模块：TH-000233（DECAYID：有序双指数荧光衰减的结构可识别性）与
  TH-000239（EXCIMERKIN：动态激基缔合物形成与延迟长波发射）之间关系。

  主结果 `ChemRelation.Result` 证明总激发态布居 `N_M + N_D` 上的轨迹层条件组合：
  `totalOnLeft r` 恰在 `k_D < k_M` 时左可容许；在该桥条件下左轨迹等于右总布居，
  且 `DECAYID.main_uniqueness` 把其任一左可容许表示识别为 `totalOnLeft r`；每条
  左可容许轨迹都可由满足 `k_D < k_M` 的正参数右模型实现；单个激基缔合物通道只是
  快振幅为负的*带符号*双指数记录，初值为零、初始斜率为正，永不等于左可容许轨迹；
  简并情形同样禁阻。本关系不声称完整模型等价、参数元组等价，也不声称左强度与右
  总布居是同一物理观测量；左双指数组分仍是数学组分，不与右单体/激基缔合物物种
  认同。
-/
import Definitions
import Proofs
import Statements
