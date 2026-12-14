/-
  Concrete nonzero and nodal checks for the Kato radial interface.
  Kato 径向接口的具体非零与节点检查。
-/
import Statements

namespace ChemLean.KATO.Examples

/-- A nonzero electron–nuclear model: value `1`, derivative `-2` for `Z = 2`. -/
theorem nonempty_electronNuclear :
    ∃ c : CoulombRadialChannel, IsElectronNuclear c 2 ∧
      c.radialProfile 0 = 1 ∧ deriv c.radialProfile 0 = -2 := by
  let c := affineChannel 0 1 (-2) 1 (by norm_num)
  refine ⟨c, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · simp [c, affineChannel, deriv_affineProfile]

/-- A nonzero opposite-spin model: value `2`, derivative `1`. -/
theorem nonempty_oppositeSpin :
    ∃ c : CoulombRadialChannel, IsOppositeSpin c ∧
      c.radialProfile 0 = 2 ∧ deriv c.radialProfile 0 = 1 := by
  let c := affineChannel 0 (1 / 2 : ℝ) 1 2 (by norm_num)
  refine ⟨c, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · simp [c, affineChannel, deriv_affineProfile]

/-- A nonzero rank-one algebraic model: value `4`, derivative `1`. -/
theorem nonempty_parallelSpin :
    ∃ c : CoulombRadialChannel, IsParallelSpin c ∧
      c.radialProfile 0 = 4 ∧ deriv c.radialProfile 0 = 1 := by
  let c := affineChannel 1 (1 / 2 : ℝ) 1 4 (by norm_num)
  refine ⟨c, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · norm_num [c, affineChannel, deriv_affineProfile, div_eq_mul_inv]

/-- Nodes are inhabited and do not create a nonzero-value side condition. -/
theorem nodal_channel :
    ∃ c : CoulombRadialChannel, c.radialProfile 0 = 0 ∧
      deriv c.radialProfile 0 = 0 := by
  let c := affineChannel 0 (1 / 2 : ℝ) 1 0 (by norm_num)
  refine ⟨c, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · simp [c, affineChannel, deriv_affineProfile]

end ChemLean.KATO.Examples
