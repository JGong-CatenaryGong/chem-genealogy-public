import ChemLean.Kernel.Kinetics

namespace BIND

open ChemLean.Kernel

noncomputable def dissociationConstant (rates : PreEquilibriumApprox) : ℝ :=
  rates.kReverse / rates.kForward

noncomputable def fractionalOccupancy (Kd ligand : ℝ) : ℝ :=
  ligand / (Kd + ligand)

end BIND
