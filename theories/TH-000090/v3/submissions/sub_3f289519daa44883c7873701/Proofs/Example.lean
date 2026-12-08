import Statements

namespace FGR

theorem resonance_example :
    selectedEnergy 1 1 2 = 3 ∧
    totalRate 1 1 2 (fun E => (E : ℂ)) (fun E => E^2) = 162 * Real.pi := by
  have hE : selectedEnergy 1 1 2 = 3 := by norm_num [selectedEnergy]
  have h := photon_absorption 1 1 2 (fun E => (E : ℂ)) (fun E => E^2)
    (by norm_num) (by norm_num) (sq_nonneg _)
  refine ⟨hE, ?_⟩
  rw [h.2.2.2.1, hE]
  norm_num
  ring

end FGR
