import Proofs

/-!
# OU — theory document
-/

namespace OU

/-- Bundle of the proved moment/limit statements. -/
structure Bundle where
  mean_ode : meanOdeStatement
  variance_ode : varianceOdeStatement
  variance_initial : varianceInitialStatement
  mean_limit : meanLimitStatement
  variance_limit : varianceLimitStatement
  stationary_variance : stationaryVarianceStatement
  stationary_preserved : stationaryPreservedStatement
  mean_unique : meanUniqueStatement
  variance_unique : varianceUniqueStatement
  meanDisplacement_ode : meanDisplacementOdeStatement
  msd_asymptotic : msdAsymptoticStatement
  msd_ratio : msdRatioStatement
  fdt : fdtStatement

def composed_bundle : Bundle :=
  { mean_ode := mean_ode
    variance_ode := variance_ode
    variance_initial := variance_initial
    mean_limit := mean_limit
    variance_limit := variance_limit
    stationary_variance := stationary_variance
    stationary_preserved := stationary_preserved
    mean_unique := mean_unique
    variance_unique := variance_unique
    meanDisplacement_ode := meanDisplacement_ode
    msd_asymptotic := msd_asymptotic
    msd_ratio := msd_ratio
    fdt := fdt }

def theory_summary : String :=
  "一维自由 Ornstein–Uhlenbeck 速度模型 `dv = −γ v dt + σ dW_t` 的矩层面形式化：条件均值 " ++
  "`E[v(t)|v₀] = v₀e^{−γt}` 满足 `m' = −γm` 且唯一，趋于 0；条件方差 " ++
  "`Var[v(t)|v₀] = σ²(1 − e^{−2γt})/(2γ)` 满足 `V' = σ² − 2γV`、`V(0)=0`，趋于平稳值 " ++
  "`σ²/(2γ)`；方差 ODE 的任一解由 `V₀` 唯一地为 `e^{−2γt}V₀ + σ²(1−e^{−2γt})/(2γ)`，故从平稳方差出发" ++
  "方差在一切时刻保持 `σ²/(2γ)`。对位移 `x(t) − x₀ = ∫₀ᵗ v`：均值 `v₀(1−e^{−γt})/γ` 的导数等于" ++
  "均值速度；均方位移 `⟨[x(t)−x₀]²⟩` 满足 `⟨[x(t)−x₀]²⟩ − 2Dt → v₀²/γ² − 3σ²/(2γ³)`（即 `= 2Dt + O(1)`），" ++
  "且 `⟨[x(t)−x₀]²⟩/t → 2D = σ²/γ²`，其中 `D = σ²/(2γ²)`。在涨落–耗散选择 `σ² = 2γk_BT/m` 下，" ++
  "平稳动方差为 `k_BT/m`，`D = k_BT/(mγ)`。随机积分/路径构造与 Brown 运动测度未形式化，矩公式取作定义。" ++
  " / Moment-level formalization of the free one-dimensional Ornstein–Uhlenbeck velocity model " ++
  "`dv = −γ v dt + σ dW_t`: the conditional mean `E[v(t)|v₀] = v₀e^{−γt}` satisfies `m' = −γm` " ++
  "uniquely and tends to 0; the conditional variance `Var[v(t)|v₀] = σ²(1 − e^{−2γt})/(2γ)` " ++
  "satisfies `V' = σ² − 2γV`, `V(0)=0` and tends to the stationary value `σ²/(2γ)`; every solution " ++
  "of the variance ODE with initial value `V₀` is uniquely `e^{−2γt}V₀ + σ²(1−e^{−2γt})/(2γ)`, so " ++
  "starting from the stationary variance it stays `σ²/(2γ)` at all times. For the displacement " ++
  "`x(t) − x₀ = ∫₀ᵗ v`: the mean `v₀(1−e^{−γt})/γ` has derivative equal to the mean velocity; the " ++
  "mean-squared displacement satisfies `⟨[x(t)−x₀]²⟩ − 2Dt → v₀²/γ² − 3σ²/(2γ³)` (i.e. `= 2Dt + O(1)`), " ++
  "and `⟨[x(t)−x₀]²⟩/t → 2D = σ²/γ²` with `D = σ²/(2γ²)`. Under the fluctuation–dissipation " ++
  "choice `σ² = 2γk_BT/m`, the stationary kinetic variance is `k_BT/m` and `D = k_BT/(mγ)`. The " ++
  "stochastic integral / path construction and Brownian measure are not formalized; moment formulas " ++
  "are taken as definitions."

end OU
