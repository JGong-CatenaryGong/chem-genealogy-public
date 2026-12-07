import Statements
import Mathlib.LinearAlgebra.StdBasis

namespace CONFINT
open ChemLean.Kernel
variable {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]

theorem fullCI_iff (basis : Module.Basis ι K V) (ham : V →ₗ[K] V) (energy : K) :
    CIRoot (entry basis ham) energy ↔ EigenEnergy ham energy := by
  have repr (coeff : ι → K) : basis.equivFun (expand (basis : ι → V) coeff) = coeff := by
    rw [determinant_coordinates, basis.equivFun.apply_symm_apply]
  constructor
  · rintro ⟨coeff, hn, he⟩
    refine ⟨expand (basis : ι → V) coeff, fun hz => hn ?_, basis.equivFun.injective ?_⟩
    · rw [← repr coeff, hz, map_zero]
    · ext row
      rw [matrix_action, map_smul, repr]; exact he row
  · rintro ⟨state, hn, he⟩
    refine ⟨basis.equivFun state, fun hz => hn (basis.equivFun.injective (hz.trans (map_zero _).symm)), ?_⟩
    intro row
    rw [← matrix_action, determinant_coordinates, basis.equivFun.symm_apply_apply, he, map_smul]; rfl

theorem ground_exact (basis : Module.Basis ι K V) (ham : V →ₗ[K] V) (embed : ℝ →+* K)
    (spectrum : SpectralModel) (ci : ℝ)
    (hExact : IsLeast {e : ℝ | EigenEnergy ham (embed e)} (spectrum.energy 0))
    (hCI : IsLeast {e : ℝ | CIRoot (entry basis ham) (embed e)} ci) : ci = spectrum.energy 0 := by
  have sets : {e : ℝ | CIRoot (entry basis ham) (embed e)} = {e : ℝ | EigenEnergy ham (embed e)} := by
    ext e; exact fullCI_iff basis ham (embed e)
  rw [sets] at hCI
  exact hCI.unique hExact

theorem reference_row_cut (mat : ι → ι → K) (coeff : ι → K) (ref : ι) (rank : ι → ℕ)
    (selection : ∀ col, 2 < rank col → mat ref col = 0) :
    (∑ col, coeff col * mat ref col) = ∑ col ∈ truncation rank 2, coeff col * mat ref col := by
  classical
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro col _ hout
  have high : 2 < rank col := by simpa [truncation, not_le] using hout
  rw [selection col high, mul_zero]

theorem correlation_reconstruct (exactEnergy hf : Quantity Dimension.energy) :
    (correlation exactEnergy hf).val + hf.val = exactEnergy.val := sub_add_cancel _ _

theorem identity_witness (basis : Module.Basis ι K V) (state : V) (hn : state ≠ 0) :
    CIRoot (entry basis (LinearMap.id : V →ₗ[K] V)) 1 ∧ ¬ CIRoot (entry basis LinearMap.id) 0 := by
  rw [fullCI_iff, fullCI_iff]
  constructor
  · exact ⟨state, hn, (one_smul K state).symm⟩
  · rintro ⟨bad, hbad, he⟩; exact hbad (he.trans (zero_smul K bad))

theorem two_config_witness :
    let basis := Pi.basisFun ℝ (Fin 2)
    CIRoot (entry basis LinearMap.id) 1 ∧ ¬ CIRoot (entry basis LinearMap.id) 0 := by
  apply identity_witness _ (fun _ => (1 : ℝ))
  intro hz
  have bad := congrFun hz (0 : Fin 2)
  exact one_ne_zero bad

theorem selection_not_dominance :
    ∃ mat : Fin 4 → Fin 4 → ℝ, (∀ col, 2 < col.val → mat 0 col = 0) ∧
      mat 0 1 = 1 ∧ mat 0 2 = 0 ∧ ∀ row col, mat row col = mat col row := by
  refine ⟨fun row col => if row.val + col.val = 1 then 1 else 0, ?_, rfl, rfl, ?_⟩
  · intro col high; simp [show col.val ≠ 1 by omega]
  · intro row col; dsimp only; rw [Nat.add_comm]

end CONFINT
