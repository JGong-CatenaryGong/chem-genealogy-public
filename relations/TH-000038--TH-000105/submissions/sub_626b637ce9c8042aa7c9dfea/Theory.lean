import Proofs

/-!
# ChemRelation — theory document

`mathematicalCoincidence` between TH-000038 (Stern–Volmer quenching) and
TH-000105 (Fano lineshape).

Both central formulas share the kernel `AffineResponse` form:
`S(x) = slope * x + intercept`. Stern–Volmer uses `x = q`, slope `K_SV`,
intercept `1`; the Fano peak uses `x = q²`, slope = intercept = `D²`.
The coefficient shapes differ, so the relation is a response-shape coincidence,
not a full model or parameter equivalence.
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

/-- Bilingual summary of the proved coincidence and its boundary. -/
def theory_summary : String :=
  "在共享 kernel 的 `AffineResponse` 骨架内证明 `mathematicalCoincidence`：左端 TH-000038 的 " ++
  "Stern–Volmer 比值在 `k0≠0` 时满足 `sternVolmerRatio k0 kq q = (sternVolmerResponse k0 kq).response q`，" ++
  "即关于浓度 `q` 的仿射响应，截距固定为 `1`、斜率 `K_SV=kq/k0`；右端 TH-000105 的 Fano 线型在 " ++
  "`q≠0` 的极大点 `ε=1/q` 处取 `profile D q (1/q)=D²(1+q²)`，这正是关于平方不对称参数 `x=q²` 的仿射响应 " ++
  "`fanoPeakResponse D`，其斜率与截距均为 `D²`，且对 `D≥0` 该值给出整个 Fano 线型的全局上界。" ++
  "两端共享的是“单变量仿射响应 `slope*x+intercept`”形式；系数结构不同：Fano 峰响应恒有斜率=截距，" ++
  "而 Stern–Volmer 响应截距恒为 `1`、斜率可任意（例如 `k0=1,kq=2` 时斜率 `2≠1`），故不存在将两参数族整体同一的" ++
  "参数映射，Fano 峰的 `x=q²≥0` 定义域也不同于 Stern–Volmer 的任意实浓度 `q`。交集见证为 `K_SV=D²=1`：" ++
  "`k0=kq=D=1,q=1` 时两边响应均为 `x↦x+1`，Stern–Volmer 比值与 Fano 线型均为 `2`。有限 `D`、静态猝灭或多共振" ++
  "不属于该仿射骨架，不能由本关系推出。" ++
  " / A `mathematicalCoincidence` is proved inside the shared kernel `AffineResponse` skeleton: the left " ++
  "TH-000038 Stern–Volmer ratio for `k0≠0` satisfies `sternVolmerRatio k0 kq q = (sternVolmerResponse k0 kq).response q`, " ++
  "an affine response in concentration `q` with fixed intercept `1` and slope `K_SV=kq/k0`; the right " ++
  "TH-000105 Fano profile at its maximum `ε=1/q` (`q≠0`) takes `profile D q (1/q)=D²(1+q²)`, which is an affine " ++
  "response in the squared asymmetry parameter `x=q²`, namely `fanoPeakResponse D`, whose slope and intercept are both " ++
  "`D²`, and for `D≥0` this value bounds the full Fano profile from above. The two endpoints share the " ++
  "single-variable affine-response form `slope*x+intercept`; their coefficient structures differ: the Fano peak " ++
  "response always has slope = intercept, while the Stern–Volmer response has intercept `1` and arbitrary slope " ++
  "(e.g. `k0=1,kq=2` gives slope `2≠1`), so no parameter map identifies the two full families, and the Fano peak " ++
  "domain `x=q²≥0` differs from arbitrary real concentration `q`. They intersect at `K_SV=D²=1`: with " ++
  "`k0=kq=D=1,q=1`, both responses are `x↦x+1` and both the Stern–Volmer ratio and Fano profile equal `2`. Finite `D`, " ++
  "static quenching, or overlapping resonances lie outside this affine skeleton and cannot be inferred from the relation."

end ChemRelation
