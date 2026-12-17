import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace ChemLean.B2PAIR

open MeasureTheory Set
open ChemLean.Kernel

noncomputable section

/-! ## Pair-potential and second-virial definitions -/

/-- Boltzmann factor `e^{-u(r)/(k_B T)}`. -/
noncomputable def boltzmannFactor (kB T : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.exp (-(u r) / (kB * T))

/-- Mayer function `f(r) = e^{-u(r)/(k_B T)} - 1`. -/
noncomputable def mayerFunction (kB T : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  boltzmannFactor kB T u r - 1

/-- Radial Mayer integral `∫_0^∞ [e^{-u(r)/(k_B T)} - 1] r^2 dr`. -/
noncomputable def secondVirialIntegral (kB T : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ici (0 : ℝ), mayerFunction kB T u r * r ^ 2

/-- Molar second virial coefficient `B_2(T) = -2π N_A ∫_0^∞ [e^{-u/(k_B T)} - 1] r^2 dr`. -/
noncomputable def secondVirialCoefficient
    (C : PhysicalConstants) (T : ℝ) (u : ℝ → ℝ) : ℝ :=
  -2 * Real.pi * C.NA * secondVirialIntegral C.kB T u

/-- Second virial coefficient expressed directly through a Boltzmann weight `w(r)`. -/
noncomputable def secondVirialCoefficientOfWeight
    (C : PhysicalConstants) (w : ℝ → ℝ) : ℝ :=
  -2 * Real.pi * C.NA * ∫ r in Set.Ici (0 : ℝ), (w r - 1) * r ^ 2

theorem secondVirialCoefficient_eq_ofWeight
    (C : PhysicalConstants) (T : ℝ) (u : ℝ → ℝ) :
    secondVirialCoefficient C T u =
      secondVirialCoefficientOfWeight C (boltzmannFactor C.kB T u) := by
  rfl

/-! ## Hard-sphere model -/

/-- Boltzmann weight of hard spheres of diameter `σ`: zero on the excluded core
    (`r < σ`), one outside.  This encodes the card's convention `u = ∞` for
    `r < σ` and `u = 0` for `r ≥ σ`, since `e^{-∞/(k_B T)} = 0` for every `T > 0`. -/
def hardSphereWeight (σ r : ℝ) : ℝ :=
  if r < σ then 0 else 1

/-- Hard-sphere Mayer function. -/
def hardSphereMayer (σ r : ℝ) : ℝ :=
  hardSphereWeight σ r - 1

theorem hardSphereMayer_eq (σ r : ℝ) :
    hardSphereMayer σ r = if r < σ then (-1 : ℝ) else 0 := by
  unfold hardSphereMayer hardSphereWeight
  split_ifs <;> norm_num

/-- Second virial coefficient of hard spheres of diameter `σ` at temperature `T`. -/
noncomputable def hardSphereSecondVirialCoefficient
    (C : PhysicalConstants) (_T σ : ℝ) : ℝ :=
  secondVirialCoefficientOfWeight C (hardSphereWeight σ)

/-! ## Boyle temperature and square-well model -/

/-- `T_B` is a Boyle temperature of `B2`: `B2(T_B) = 0` and `T_B` separates the
    negative (low-temperature) and positive (high-temperature) sign regions. -/
def IsBoyleTemperature (B2 : ℝ → ℝ) (TB : ℝ) : Prop :=
  0 < TB ∧ B2 TB = 0 ∧
    (∀ T : ℝ, 0 < T → T < TB → B2 T < 0) ∧
    (∀ T : ℝ, TB < T → 0 < B2 T)

/-- Boltzmann weight of a square-well potential: hard core of diameter `σ`,
    attraction of depth `ε` on `σ ≤ r < lamσ`, and zero potential for `r ≥ lamσ`. -/
noncomputable def squareWellWeight (kB T σ lam ε r : ℝ) : ℝ :=
  if r < σ then 0
  else if r < lam * σ then Real.exp (ε / (kB * T))
  else 1

noncomputable def squareWellMayer (kB T σ lam ε r : ℝ) : ℝ :=
  squareWellWeight kB T σ lam ε r - 1

noncomputable def squareWellSecondVirialCoefficient
    (C : PhysicalConstants) (T σ lam ε : ℝ) : ℝ :=
  -2 * Real.pi * C.NA *
    ∫ r in Set.Ici (0 : ℝ), squareWellMayer C.kB T σ lam ε r * r ^ 2

/-- Explicit Boyle temperature of the square-well model,
    `T_B = ε / [k_B log(lam^3/(lam^3 - 1))]`. -/
noncomputable def boyleTemperature (C : PhysicalConstants) (lam ε : ℝ) : ℝ :=
  ε / (C.kB * Real.log (lam ^ 3 / (lam ^ 3 - 1)))

/-! ## Virial expansion interface -/

/-- `e(V_m) = O(V_m^{-2})` as `V_m → ∞`, in elementary ε-free form. -/
def IsBigOInvSq (e : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ V₀ : ℝ, 0 < V₀ ∧
    ∀ V : ℝ, V₀ ≤ V → |e V| ≤ M / V ^ 2

/-- `Z(V_m) = 1 + B_2/V_m + O(V_m^{-2})`: `B_2` is the leading `1/V_m` coefficient. -/
def IsSecondVirialExpansion (Z : ℝ → ℝ) (B2 : ℝ) : Prop :=
  ∃ e : ℝ → ℝ,
    (∀ Vm : ℝ, 0 < Vm → Z Vm = 1 + B2 / Vm + e Vm) ∧ IsBigOInvSq e

/-- Compressibility factor `Z = p V_m/(R T)` from a pressure function `p(V_m)`. -/
noncomputable def compressibilityFactor (p : ℝ → ℝ) (R T : ℝ) (Vm : ℝ) : ℝ :=
  p Vm * Vm / (R * T)

/-- Explicit example `Z(V_m) = 1 + B/V_m + C_2/V_m^2`. -/
noncomputable def exampleSecondVirialZ (B C2 : ℝ) : ℝ → ℝ :=
  fun Vm => 1 + B / Vm + C2 / Vm ^ 2

/-! ## Dimension and unit records -/

def avogadroUnit : SIUnit Dimension.invAmount := ⟨"mol^-1", 1, by norm_num⟩
def molarVolumeUnit : SIUnit Dimension.molarVolume := ⟨"m^3 mol^-1", 1, by norm_num⟩

/-- Reference constant record used only for concrete witness values (all constants 1). -/
def unitConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num


end

end ChemLean.B2PAIR
