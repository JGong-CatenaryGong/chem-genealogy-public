import Statements
import Proofs

namespace Carothers

open ChemLean.Kernel

noncomputable section

/-- 入口重述：在理想逐步聚合模型的同一组条件下，一次给出卡片的三项内容——
由链数计数得到的数均聚合度等于 Carothers 方程、化学计量平衡时退化为 $1/(1-p)$、
以及理想分散度 $X_w/X_n=1+p$。
Entry-point restatement: under one set of conditions of the ideal step-growth model, it delivers
the three parts of the card at once — the number-average degree of polymerization obtained from
chain counting equals the Carothers equation, the stoichiometric-balance reduction to
$1/(1-p)$, and the ideal dispersity $X_w/X_n=1+p$. -/
theorem carothers_equation :
    CarothersCountingStatement ∧ CarothersBalancedStatement ∧ FloryDispersityStatement :=
  ⟨fun _ _ _ _ hNB hr0 hr1 hNA hp0 hp1 => xn_from_counts hNB hr0 hr1 hNA hp0 hp1,
   fun _ _ hp1 => carothers_balanced hp1,
   fun _ hp0 hp1 => dispersity_eq hp0 hp1⟩

/-- 入口重述（极限部分）：$r=1$、$p\to1^-$ 时 $X_n\to\infty$，且 $p\to1^-$（在 $0<p<1$ 内）时
$X_w/X_n\to2$。
Entry-point restatement (limits): at $r=1$ and $p\to1^-$ the number-average degree diverges,
$X_n\to\infty$, and $X_w/X_n\to2$ as $p\to1^-$ within $0<p<1$. -/
theorem carothers_limits : CarothersDivergenceStatement ∧ DispersityLimitStatement :=
  ⟨tendsto_xn_atTop, tendsto_dispersity⟩

end

end Carothers
