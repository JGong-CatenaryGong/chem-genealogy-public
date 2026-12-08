import Definitions

namespace Carothers

open ChemLean.Kernel
open Filter

noncomputable section

/-- 卡片陈述的主句：在理想逐步聚合中，初始不足官能团为 `2N_A`、过量官能团为 `2N_B`、
初始比为 $r=N_A/N_B$（$0<r\le1$）且限量官能团转化率为 $0\le p<1$ 时，
由链数计数得到的数均聚合度等于 Carothers 方程 $X_n=(1+r)/(1+r-2rp)$。
Main claim of the card: in ideal step-growth polymerization with `2N_A` deficient and `2N_B`
excess functional groups, initial ratio $r=N_A/N_B$ ($0<r\le1$), and limiting-group conversion
$0\le p<1$, the number-average degree of polymerization obtained from chain counting equals the
Carothers equation $X_n=(1+r)/(1+r-2rp)$. -/
abbrev CarothersCountingStatement : Prop :=
  ∀ (NA NB r p : ℝ), 0 < NB → 0 < r → r ≤ 1 → NA = r * NB → 0 ≤ p → p < 1 →
    numberAverageDP NA NB (extentOfConversion NA p) = carothersDP r p

/-- 卡片陈述的第二句：化学计量平衡 $r=1$ 时 Carothers 方程退化为 $X_n=1/(1-p)$。
Second claim of the card: at stoichiometric balance $r=1$ the Carothers equation reduces to
$X_n=1/(1-p)$. -/
abbrev CarothersBalancedStatement : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < 1 → carothersDP 1 p = 1 / (1 - p)

/-- 卡片陈述的第三句：理想分散度为 $X_w/X_n=1+p$。
Third claim of the card: the ideal dispersity satisfies $X_w/X_n=1+p$. -/
abbrev FloryDispersityStatement : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < 1 → dispersity p = 1 + p

/-- 卡片陈述的发散结论：$r=1$ 时 $p\to1^-$ 给出 $X_n\to\infty$。
Divergence claim of the card: at $r=1$, $p\to1^-$ gives $X_n\to\infty$. -/
abbrev CarothersDivergenceStatement : Prop :=
  Tendsto (fun p : ℝ => carothersDP 1 p) (nhdsWithin (1 : ℝ) (Set.Iio 1)) atTop

/-- 卡片陈述中分散度的极限结论：$p\to1^-$ 时 $X_w/X_n\to2$（在 $0<p<1$ 内趋近）。
Limit claim for the dispersity in the card: $X_w/X_n\to2$ as $p\to1^-$ within $0<p<1$. -/
abbrev DispersityLimitStatement : Prop :=
  Tendsto (fun p : ℝ => dispersity p) (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds 2)

end

end Carothers
