import Definitions

namespace CONFINT
variable {ι K V : Type*} [Fintype ι] [Field K] [AddCommGroup V] [Module K V]

theorem determinant_coordinates (basis : Module.Basis ι K V) (coeff : ι → K) :
    expand (basis : ι → V) coeff = basis.equivFun.symm coeff :=
  (basis.equivFun_symm_apply coeff).symm

theorem matrix_action (basis : Module.Basis ι K V) (ham : V →ₗ[K] V) (coeff : ι → K) (row : ι) :
    basis.equivFun (ham (expand (basis : ι → V) coeff)) row = ∑ col, coeff col * entry basis ham row col := by
  simp [expand, entry, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end CONFINT
