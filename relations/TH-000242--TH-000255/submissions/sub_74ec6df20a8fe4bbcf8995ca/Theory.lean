import Proofs

/-!
# ChemRelation — theory document

`distinguishability` between TH-000242 (ESIPT two-state population network) and
TH-000255 (finite heterogeneous confinement decay).

The ESIPT normal-state survival `N(t)/N0` embeds as a homogeneous
single-environment AIEHET trace with rate `Γ = k_N + k_PT`, hence has zero
curvature variance. The ESIPT tautomer radiative transient normalized by its
total photon count starts at zero, so it cannot equal any AIEHET normalized
emission trace, which starts at one.
-/

namespace ChemRelation

/-- Bundle of the relation results and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- All fields are supplied by checked theorems in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual summary of the relation and its boundary. -/
def theory_summary : String :=
  "在有限异质衰减模型与不可逆二态 ESIPT 布居网络之间证明 `distinguishability`：" ++
  "ESIPT 正常态生存曲线 `N(t)/N0=exp(-Γ t)`（`Γ=k_N+k_PT`）恰好是 AIEHET 的单环境齐次轨迹 " ++
  "`emission (normalModel p) t`，因此其曲率不变量为零且不满足严格异质性判据（`normalEmbedding`、`normalCurvatureZero`）。" ++
  "相反，按总光子数归一化的 ESIPT 互变异构态辐射轨迹 `k_r T(t)/N_{γ,T}` 是从两个指数函数之差得到的" ++
  "（`tautomerSignedExpansion`），且在 `t=0` 为零（`tautomerNormalizationZero`）；而任意 AIEHET " ++
  "正权重指数混合发射轨迹在 `t=0` 归一化为 1。因此不存在 AIEHET 正权重混合模型能等于该归一化互变异构态轨迹 " ++
  "（`tautomerNoPositiveMixture`）。见证 `ESIPT.witnessParams`（`k_N=k_PT=k_T=1`）、`N0=1`、`k_r=1/2`：" ++
  "正常态同质模型曲率不变量为 0，光子数为 `1/4`，归一化互变异构态轨迹在 `t=0` 为 0 且不等于正常态发射轨迹。" ++
  "所以右端异质约束的曲率判据可识别左端正常态的单指数边界，但一般 ESIPT 互变异构态瞬态不在右端正权重混合类中；" ++
  "该关系不涉及聚集机制、可逆质子转移或真实光谱测量。" ++
  " / A `distinguishability` is proved between the finite heterogeneous-decay model and the irreversible two-state " ++
  "ESIPT population network: the ESIPT normal-state survival `N(t)/N0=exp(-Γ t)` (`Γ=k_N+k_PT`) is exactly the " ++
  "homogeneous one-environment AIEHET trace `emission (normalModel p) t`, so its curvature invariant is zero and it " ++
  "does not satisfy the strict heterogeneity criterion (`normalEmbedding`, `normalCurvatureZero`). Conversely, the " ++
  "ESIPT tautomer radiative transient normalized by its total photon count is a signed difference of two exponentials " ++
  "(`tautomerSignedExpansion`) and starts at zero at `t=0` (`tautomerNormalizationZero`), whereas every positive-weight " ++
  "AIEHET exponential-mixture emission trace is normalized to one at `t=0`. Hence no AIEHET positive-mixture model " ++
  "equals that normalized tautomer trace (`tautomerNoPositiveMixture`). The witness `ESIPT.witnessParams` " ++
  "(`k_N=k_PT=k_T=1`), `N0=1`, `k_r=1/2` has zero normal-model curvature invariant, photon count `1/4`, and a " ++
  "normalized tautomer trace that is zero at `t=0` and unequal to the normal homogeneous emission. Thus the right " ++
  "curvature criterion recognizes the single-exponential boundary of the left normal state, but the general ESIPT " ++
  "tautomer transient lies outside the right positive-mixture class. The relation does not address aggregation " ++
  "mechanisms, reverse proton transfer, or real spectroscopic measurements."

end ChemRelation
