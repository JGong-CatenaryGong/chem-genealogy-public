import ChemLean.Kernel.Dimensions

namespace BO
open ChemLean.Kernel

structure Model (Geometry State : Type*) where
  energy : Geometry → State → Quantity Dimension.energy
  repulsion : Geometry → Quantity Dimension.energy
  couplingMagnitude : Geometry → State → State → Quantity Dimension.wavenumber
  mass : Quantity Dimension.mass
  hbar : Quantity Dimension.action
  relevant : Geometry → State → State → Prop

variable {Geometry State : Type*} (M : Model Geometry State)

def surface (R : Geometry) (n : State) : Quantity Dimension.energy :=
  M.energy R n + M.repulsion R

def gap (R : Geometry) (n m : State) : Quantity Dimension.energy :=
  surface M R m - surface M R n

noncomputable def eta (R : Geometry) (n m : State) : ℝ :=
  (M.hbar.val ^ 2 / (2 * M.mass.val)) *
    (M.couplingMagnitude R n m).val ^ 2 / (gap M R n m).val

end BO
