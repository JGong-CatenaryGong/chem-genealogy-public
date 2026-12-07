import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace KSDFT

abbrev Space := Fin 3 → ℝ
abbrev Density := Space → ℝ
abbrev Orbital := Space → ℂ

noncomputable def density {n : ℕ} (orb : Fin n → Orbital) : Density :=
  fun pos => ∑ idx, Complex.normSq (orb idx pos)

noncomputable def energy (kin hartree xc : Density → ℝ) (ext rho : Density) :
    ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy :=
  ⟨kin rho + hartree rho + (∫ pos, ext pos * rho pos) + xc rho⟩

noncomputable def hamiltonian (lap : Orbital → Orbital) (ext : Density)
    (vj vxc : Density → Density) (rho : Density) (orb : Orbital) : Orbital :=
  fun pos => -(1 / 2 : ℂ) * lap orb pos +
    ((ext pos + vj rho pos + vxc rho pos : ℝ) : ℂ) * orb pos

end KSDFT
