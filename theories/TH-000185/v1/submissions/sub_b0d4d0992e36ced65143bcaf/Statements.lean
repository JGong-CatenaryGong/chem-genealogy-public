/-
MORSE 命题层：把 Theory Card 的每条断言写成显式命题，主命题 `Result` 打包全部结论。
-/
import Definitions

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- 势阱曲率与谐振频率一致：`½ μ ω₀² = D_e a²`。 -/
def curvatureStatement (De a mu : ℝ) : Prop :=
  (1 / 2) * mu * (omega0 De a mu) ^ 2 = De * a ^ 2

/-- 两种能量显示一致：`ħω₀` 形式与 `hν₀` 形式给出同一 `ε_v`。 -/
def formsAgreeStatement (hbar omega De : ℝ) (v : ℕ) : Prop :=
  epsMorse hbar omega De v = epsPlanck hbar omega De v

/-- 相邻能级间距公式。 -/
def spacingStatement (hbar omega De : ℝ) (v : ℕ) : Prop :=
  epsMorse hbar omega De (v + 1) - epsMorse hbar omega De v = spacing hbar omega De v

/-- 参数恒等式 `λ = 1 / (2 x_e)`。 -/
def lambdaStatement (mu De a hbar omega : ℝ) : Prop :=
  lambdaParam mu De a hbar = 1 / (2 * anharmonicity hbar omega De)

/-- 束缚能级构成有限集合：存在上界 `N`，超过它的 `v` 都不是束缚态。 -/
def finitenessStatement (lam : ℝ) : Prop :=
  ∃ N : ℕ, ∀ v : ℕ, v ∈ boundSet lam → v < N

/-- 主命题：在物理参数为正时，Morse 振子的曲率、两种能量显示、能级间距、参数恒等式
与束缚能级的有限性同时成立。 -/
def Result (De a mu re hbar : ℝ) (v : ℕ) : Prop :=
  0 < De → 0 < mu → 0 < a → 0 < hbar → 0 < re →
    curvatureStatement De a mu ∧
    formsAgreeStatement hbar (omega0 De a mu) De v ∧
    spacingStatement hbar (omega0 De a mu) De v ∧
    lambdaStatement mu De a hbar (omega0 De a mu) ∧
    finitenessStatement (lambdaParam mu De a hbar)

end
