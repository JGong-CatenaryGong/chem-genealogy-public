/-
理想溶液、Raoult 定律与混合热力学（TH-000120）的待证陈述层。

这里把 Theory Card 的混合热力学结论逐字写成命题：对**任意**组元数 `n`、
**任意**恒温恒压体系 `sys`、**任意**非负物质的量向量 `a`（总量 $N=\sum_i n_i$
为正，否则摩尔分数无定义），由纯组元形成理想溶液时

$$\Delta_{mix}H=0,\qquad \Delta_{mix}S\ge 0,\qquad \Delta_{mix}G\le 0.$$

符号结论所必需的 $R>0$、$T>0$ 作为**显式假设**给出：Card 没有把它们写成
字段，但 $\Delta_{mix}S\ge0$ 与 $\Delta_{mix}G\le0$ 的符号依赖 $R$、$T$ 为正，
这是算术事实而非新的物理前提（见 `report.json` 的 `gaps`）。

量词结构与 Card 一致：「由纯组元形成溶液时」即全称量化所有合法的量向量；
「至少两种初始组元均有非零物质的量」的严格版本不在 `Statement` 内，而是
作为带显式非退化假设的单独定理 `mixing_entropy_pos` / `mixing_gibbs_neg`
（与 Card 的条件句措辞对应）。
-/
import Definitions

namespace Raoult

noncomputable section

/-- 理想溶液混合热力学，按 Theory Card 的表述：

对任意组元数 `n`、任意体系 `sys`（$R>0$、$T>0$）与任意非负物质的量向量 `a`
（总量为正），由纯组元形成理想溶液满足

$$\Delta_{mix}H=0,\qquad \Delta_{mix}S\ge 0,\qquad \Delta_{mix}G\le 0,$$
其中 $\Delta_{mix}S=-R\sum_i n_i\ln x_i$、$\Delta_{mix}G=RT\sum_i n_i\ln x_i$、
$x_i=n_i/N$、$N=\sum_i n_i$，并约定 $0\ln0=0$。 -/
def Statement : Prop :=
  ∀ (n : ℕ) (sys : Parameters) (a : Fin n → ℝ), (∀ i, 0 ≤ a i) →
    0 < sys.R → 0 < sys.T → 0 < totalAmount a →
    deltaMixEnthalpy sys a = 0 ∧ 0 ≤ deltaMixEntropy sys a ∧ deltaMixGibbs sys a ≤ 0

end

end Raoult
