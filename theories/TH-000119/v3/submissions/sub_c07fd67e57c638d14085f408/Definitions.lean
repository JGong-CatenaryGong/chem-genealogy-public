import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Clapeyron

open ChemLean.Kernel

noncomputable section

/-- A phase on a coexistence pressure curve, with its composed chemical-potential
derivative given explicitly by the Gibbs--Duhem relations.
沿共存压力曲线的一相；化学势复合导数由 Gibbs--Duhem 关系显式给出。 -/
structure PhaseAlongCurve (pressure : ℝ → ℝ) where
  chemicalPotential : ℝ → ℝ → ℝ
  entropy : ℝ → ℝ
  volume : ℝ → ℝ
  hasDerivAt_chemicalPotential :
    ∀ {T slope : ℝ}, HasDerivAt pressure slope T →
      HasDerivAt (fun t => chemicalPotential t (pressure t))
        (-entropy T + volume T * slope) T

/-- Equality of chemical potentials along the complete coexistence curve.
整条共存曲线上两相化学势相等。 -/
def Coexistence (μα μβ : ℝ → ℝ → ℝ) (pressure : ℝ → ℝ) : Prop :=
  ∀ t, μα t (pressure t) = μβ t (pressure t)

/-- Entropy change in the direction from phase β to phase α.
按 β→α 方向计算的熵变。 -/
def entropyChange {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure) (T : ℝ) : ℝ :=
  α.entropy T - β.entropy T

/-- Volume change in the same β→α transition direction as `entropyChange`.
按与 `entropyChange` 相同的 β→α 相变方向计算的体积变化。 -/
def volumeChange {pressure : ℝ → ℝ} (α β : PhaseAlongCurve pressure) (T : ℝ) : ℝ :=
  α.volume T - β.volume T

/-- An antiderivative used to integrate the constant-enthalpy vapor-pressure law.
用于积分恒定焓变蒸气压定律的一个原函数。 -/
noncomputable def vaporPressurePrimitive (R H : ℝ) (pressure : ℝ → ℝ) (T : ℝ) : ℝ :=
  Real.log (pressure T) + H / (R * T)

end

end Clapeyron
