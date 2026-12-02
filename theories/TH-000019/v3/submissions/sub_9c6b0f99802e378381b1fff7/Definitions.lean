import ChemLean.Kernel.Kinetics

/-!
# Noncompetitive inhibition (NCOMP, TH-000019, v3): definitions

This file carries the local definitions of the noncompetitive-inhibition artifact:
the Michaelis-Menten saturation form, the mixed-inhibition rate law, its pure
noncompetitive (diagonal `α = β`) specialization, and the apparent kinetic
parameters of the mixed law. All quantities are bare reals in a coherent molar
unit system (see `manifest.json` for the unit conventions); positivity
hypotheses are carried explicitly by the theorems, never hidden inside the
definitions.

中文提要：本文件给出非竞争性抑制工件的本地定义——Michaelis-Menten 饱和形式、
混合抑制速率律、其对角线特化（α = β，即纯非竞争速率）以及混合律的表观动力学参数。
所有量取为一致摩尔单位制下的裸实数；正性假设由各定理显式携带，不藏入定义。
-/

namespace NCOMP

/-- Michaelis-Menten saturation rate `v = V · S / (K + S)` with maximum-velocity
parameter `V` and Michaelis-constant parameter `K`. -/
noncomputable def mmRate (V K S : ℝ) : ℝ := V * S / (K + S)

/-- Mixed-inhibition rate law `v = V · S / (α K + β S)`: the factor `α` weights the
free-enzyme substrate affinity and `β` weights the ES-complex pathway. The pure
noncompetitive case is the diagonal `α = β`. -/
noncomputable def mixedRate (V K S α β : ℝ) : ℝ := V * S / (α * K + β * S)

/-- Pure noncompetitive rate law `v = (V / α) · S / (K + S)`: catalytic capacity is
scaled by `1 / α` while the substrate-saturation factor `K + S` is unchanged. -/
noncomputable def noncompetitiveRate (V K S α : ℝ) : ℝ := (V / α) * S / (K + S)

/-- Apparent maximum velocity of the mixed-inhibition law: its substrate
asymptote `V / β`. -/
noncomputable def apparentVmax (V β : ℝ) : ℝ := V / β

/-- Apparent Michaelis constant of the mixed-inhibition law: its half-saturation
substrate concentration `α K / β`. -/
noncomputable def apparentKm (K α β : ℝ) : ℝ := α * K / β

/-- The pure noncompetitive rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def noncompetitiveRateLaw (V K α : ℝ) : ChemLean.Kernel.RateLaw where
  rate S := noncompetitiveRate V K S α
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "pure noncompetitive inhibition; rapid-equilibrium single-site model"
  }

/-- The mixed-inhibition rate packed into the shared kernel `RateLaw`
interface, as a scalar rate law in the substrate concentration `S`. -/
noncomputable def mixedRateLaw (V K α β : ℝ) : ChemLean.Kernel.RateLaw where
  rate S := mixedRate V K S α β
  convention := {
    symbol := "v(S)"
    unit := "mol/(L·s)"
    reference := "mixed inhibition; rapid-equilibrium single-site model"
  }

end NCOMP
