import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace EDEN

def forceConvention : ChemLean.Kernel.QuantityConvention :=
  ⟨"F", "Eh/a0", "-dE/dR"⟩

theorem stationary_path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (energy : ℝ × V → ℝ) (state : ℝ → V) (x : ℝ) (velocity : V)
    (L : (ℝ × V) →L[ℝ] ℝ) (hEnergy : HasFDerivAt energy L (x, state x))
    (hState : HasDerivAt state velocity x) (hStationary : L (0, velocity) = 0) :
    HasDerivAt (fun t => energy (t, state t)) (L (1, 0)) x := by
  have hPath := (hasDerivAt_id x).prodMk hState
  have h := hEnergy.comp_hasDerivAt x hPath
  have hsplit : ((1 : ℝ), velocity) = (1, 0) + (0, velocity) := by simp
  change HasDerivAt (fun t => energy (t, state t)) (L (1, velocity)) x at h
  rwa [hsplit, map_add, hStationary, add_zero] at h

theorem nonlocal_observable_witness :
    ∃ (u v : Bool → ℝ),
      (u false ^ 2 + u true ^ 2) / 2 = 1 ∧
      (v false ^ 2 + v true ^ 2) / 2 = 1 ∧
      (∀ i, u i ^ 2 = v i ^ 2) ∧
      (u false * u true + u true * u false) / 2 ≠
        (v false * v true + v true * v false) / 2 := by
  refine ⟨fun _ => 1, fun i => if i then -1 else 1, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro i
    cases i <;> norm_num
  · norm_num

end EDEN

