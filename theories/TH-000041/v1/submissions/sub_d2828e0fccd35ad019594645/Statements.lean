/-
Rehm–Weller 方程（TH-000041）的待证陈述层。

这里把 Theory Card 的那一句话逐字写成命题：量词结构与 Card 的
「对于给体–受体对」一致——对**每一个**给体–受体对 `p`，`ΔG_ET` 都等于
氧化电位减还原电位减激发能减库仑功项。不添加任何 Card 未写出的前置条件。
-/
import Definitions

namespace RehmWeller

noncomputable section

/-- Rehm–Weller 方程，按 Theory Card 的表述：

对每个给体–受体对 `p`，
`ΔG_ET = E_ox − E_red − E_00 − e² / (4 π ε₀ ε_s a)`。 -/
def Statement : Prop :=
  ∀ p : Pair,
    deltaG p = p.Eox - p.Ered - p.E00 - p.e ^ 2 / (4 * Real.pi * p.eps0 * p.epsS * p.a)

end

end RehmWeller
