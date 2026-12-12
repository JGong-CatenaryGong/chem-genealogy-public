/-
ChemRelation — relation between TH-000041 (Rehm–Weller Equation) and
TH-000106 (Marcus–Levich–Jortner State-Resolved Vibronic Rate).

This file holds the symbol mapping and the bridge premises of the relation.
Every bridge premise is an explicit `Prop` that appears as a hypothesis of the
main declarations in `Statements.lean`; none of them is an axiom.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-! ### 符号映射 / Symbol mapping -/

/-- 激发能对齐：Rehm–Weller 的激发能 `x` 与 MLJ 的 `ε` 视为同一物理量。

`excitationAlignment x ε` is the symbol mapping that identifies the excitation
energy `x` of the Rehm–Weller equation with the parameter `ε` of the
Marcus–Levich–Jortner profile. -/
def excitationAlignment (x ε : ℝ) : Prop := x = ε

/-- 能隙对齐：MLJ 单个振动电子通道的子系统能隙 `e₁ j - e₀ i` 等于
Rehm–Weller 方程中的氧化还原项减去库仑项。

`gapAlignment e eps0 epsS ox red a e₀ᵢ e₁ⱼ` states that the subsystem energy
gap of one MLJ channel equals the redox term minus the Coulomb term of the
Rehm–Weller equation. -/
def gapAlignment (e eps0 epsS ox red a e₀ᵢ e₁ⱼ : ℝ) : Prop :=
  e₁ⱼ - e₀ᵢ = e * (ox - red) - e ^ 2 / (4 * Real.pi * eps0 * epsS * a)

/-- 以 Rehm–Weller 驱动力 `ΔG` 为自变量的 Marcus 型活化因子。

`activationFactor β Λ ΔG = exp (-β (Λ + ΔG)^2 / (4Λ))` is the classical
Marcus activation factor; the composition result below identifies it with the
MLJ profile under the bridge premises. -/
noncomputable def activationFactor (β Λ ΔG : ℝ) : ℝ :=
  Real.exp (-β * (Λ + ΔG) ^ 2 / (4 * Λ))

end ChemRelation
