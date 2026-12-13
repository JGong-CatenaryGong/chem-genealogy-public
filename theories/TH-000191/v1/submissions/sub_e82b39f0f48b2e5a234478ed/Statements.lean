/-
  Statements of the Fick diffusion formalization (TH-000191).

  Fick 扩散形式化（TH-000191）的命题陈述。
-/
import Definitions

noncomputable section

open MeasureTheory

namespace FICK

/-- ① 质量守恒：传播子是概率测度，故总量恰为 `M`。
    ① Mass conservation: the propagator is a probability measure, so the total
    amount is exactly `M`. -/
def massStatement (d : ℕ) (M D t : ℝ) : Prop :=
  fickPropagator d D t Set.univ = 1 ∧ totalAmount d M D t = M

/-- ② 均方位移：`⟨|X_t|²⟩ = 2 d D t`。
    ② Mean-squared displacement: `⟨|X_t|²⟩ = 2 d D t`. -/
def msdStatement (d : ℕ) (D t : ℝ) : Prop :=
  meanSquaredDisplacement d D t = 2 * (d : ℝ) * D * t

/-- ③ Fick 第二定律：由第一定律与无源连续方程在（线性）场空间上推出
    `∂_t φ = D ∇²φ`，其中 `∇² = ∇·∇`。

    ③ Fick's second law: the first law together with the source-free
    continuity equation yield `∂_t φ = D ∇²φ` on a linear space of fields,
    with `∇² = ∇·∇`. -/
def secondLawStatement : Prop :=
  ∀ {F : Type} [AddCommGroup F] [Module ℝ F] (D : ℝ)
    (nabla div' : F →ₗ[ℝ] F) (phi dtphi J : F),
    dtphi + div' J = 0 → J = -D • nabla phi → dtphi = D • div' (nabla phi)

/-- 关系相关的主命题：正源强度、正扩散率与正时间下，质量守恒与线性均方位移
    同时成立。

    The main proposition: for positive source strength, diffusivity and time,
    mass conservation and the linear mean-squared displacement hold together. -/
def Result (d : ℕ) (M D t : ℝ) : Prop :=
  0 < M → 0 < D → 0 < t → massStatement d M D t ∧ msdStatement d D t

/-- 非空见证：一维 `D = 1, t = 1` 给出 `⟨X²⟩ = 2`；三维 `D = 2, t = 1`
    给出 `⟨|X|²⟩ = 12`。

    Nonempty witness: in one dimension `D = 1, t = 1` gives `⟨X²⟩ = 2`; in
    three dimensions `D = 2, t = 1` gives `⟨|X|²⟩ = 12`. -/
def witnessStatement : Prop :=
  meanSquaredDisplacement 1 1 1 = 2 ∧
  meanSquaredDisplacement 3 2 1 = 12 ∧
  totalAmount 1 5 1 1 = 5

end FICK
