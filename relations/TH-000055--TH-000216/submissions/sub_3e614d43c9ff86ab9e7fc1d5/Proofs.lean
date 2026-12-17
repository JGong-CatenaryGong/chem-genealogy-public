/-
  ChemRelation — Proofs.lean

  【中文】辅助引理与主结果的证明主体：
  * 把 HMO 的三碳链基态能量 `Eplus P` 刻画为桥接算符 `hückelOp P` 在
    `HückelSpace = EuclideanSpace ℝ (Fin 3)` 上的 Rayleigh 商下确界；
  * 把 SCI 的有限维变分基态本征值定理 `SCI.variational_ground_is_eigenvalue`
    应用于 `hückelOp P`，得到 `Eplus P` 是 `hückelOp P` 的本征值；
  * 把 SCI 的选择子空间变分上界定理
    `SCI.variational_selected_subspace_ge_ground` 实例化到 `hückelOp P`。

  【English】Auxiliary lemmas and the proof body of the main result:
  * characterize the HMO three-carbon-chain ground energy `Eplus P` as the infimum of
    the Rayleigh quotient of the bridged operator `hückelOp P` on
    `HückelSpace = EuclideanSpace ℝ (Fin 3)`;
  * apply the SCI finite-dimensional variational ground-state eigenvalue theorem
    `SCI.variational_ground_is_eigenvalue` to `hückelOp P`, obtaining that `Eplus P`
    is an eigenvalue of `hückelOp P`;
  * instantiate the SCI selected-subspace variational upper-bound theorem
    `SCI.variational_selected_subspace_ge_ground` at `hückelOp P`.
-/
import Definitions

namespace ChemRelation

open scoped BigOperators
open HMO SCI

/-! ### Norms of the Hückel eigenvectors in `HückelSpace` -/

lemma norm_sq_psiPlusVec : ‖psiPlusVec‖ ^ 2 = 1 := by
  rw [norm_sq_eq_coords]
  simp only [psiPlusVec, hückelVec, PiLp.toLp_apply]
  have h := HMO.psiPlus_normalized
  simp only [Fin.sum_univ_three] at h
  simpa [sq] using h

lemma norm_sq_psiZeroVec : ‖psiZeroVec‖ ^ 2 = 1 := by
  rw [norm_sq_eq_coords]
  simp only [psiZeroVec, hückelVec, PiLp.toLp_apply]
  have h := HMO.psiZero_normalized
  simp only [Fin.sum_univ_three] at h
  simpa [sq] using h

/-! ### The HMO ground energy as a Rayleigh-quotient infimum -/

/-- Lower bound: for every nonzero `x`, the Rayleigh quotient of the bridged Hückel
operator is at least `Eplus P` when `β < 0`.

The proof is a two-square certificate:
`√2 (x₀²+x₁²+x₂²) − 2 x₀ x₁ − 2 x₁ x₂
   = (1/√2) ((√2 x₀ − x₁)² + (√2 x₂ − x₁)²) ≥ 0`,
and `⟨Tx,x⟩ − Eplus ‖x‖² = (−β)·(√2 ‖x‖² − 2 x₀ x₁ − 2 x₁ x₂)`. -/
lemma eplus_le_rayleigh (P : HMO.HückelParameters) (hβ : P.beta < 0)
    (x : HückelSpace) (hx : x ≠ 0) :
    HMO.Eplus P ≤ (hückelOp P).rayleighQuotient x := by
  have hnormpos : 0 < ‖x‖ ^ 2 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  rw [rayleigh_hückelOp_eq_div, le_div_iff₀ hnormpos]
  have hinner : inner ℝ (hückelOp P x) x =
      P.alpha * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        P.beta * (2 * x 0 * x 1 + 2 * x 1 * x 2) := inner_hückelOp_diag P x
  have hxnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_eq_coords x
  have hs1 : 0 ≤ (Real.sqrt 2 * x 0 - x 1) ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ (Real.sqrt 2 * x 2 - x 1) ^ 2 := sq_nonneg _
  have hSOS : Real.sqrt 2 * (Real.sqrt 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
      (2 * x 0 * x 1 + 2 * x 1 * x 2))
      = (Real.sqrt 2 * x 0 - x 1) ^ 2 + (Real.sqrt 2 * x 2 - x 1) ^ 2 := by
    nlinarith [sqrt2_pow_two]
  have hG : 0 ≤ Real.sqrt 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
      (2 * x 0 * x 1 + 2 * x 1 * x 2) := by
    nlinarith [hSOS, hs1, hs2, sqrt2_pos]
  have hβ' : 0 ≤ -P.beta := by linarith
  have hprod : 0 ≤ (-P.beta) * (Real.sqrt 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
      (2 * x 0 * x 1 + 2 * x 1 * x 2)) := mul_nonneg hβ' hG
  rw [hinner, hxnorm]
  simp only [HMO.Eplus]
  nlinarith [hprod]

/-- Upper bound / attainment: the Hückel bonding eigenvector `ψ₊` attains the value
`Eplus P` in the Rayleigh quotient. -/
lemma rayleigh_psiPlus (P : HMO.HückelParameters) :
    (hückelOp P).rayleighQuotient psiPlusVec = HMO.Eplus P := by
  rw [rayleigh_hückelOp_eq_div, hückelOp_psiPlusVec, inner_smul_left]
  simp [real_inner_self_eq_norm_sq, norm_sq_psiPlusVec]

/-- The non-bonding Hückel eigenvector `ψ₀` has Rayleigh quotient `Ezero P = α`. -/
lemma rayleigh_psiZero (P : HMO.HückelParameters) :
    (hückelOp P).rayleighQuotient psiZeroVec = HMO.Ezero P := by
  rw [rayleigh_hückelOp_eq_div, hückelOp_psiZeroVec, inner_smul_left]
  simp [real_inner_self_eq_norm_sq, norm_sq_psiZeroVec]

/-- The Rayleigh-quotient infimum of the bridged Hückel operator equals the HMO
three-carbon-chain ground orbital energy `Eplus P` under `β < 0`. -/
theorem rayleigh_iInf_eq_Eplus (P : HMO.HückelParameters) (hβ : P.beta < 0) :
    (⨅ x : {x : HückelSpace // x ≠ 0},
        (hückelOp P).rayleighQuotient (x : HückelSpace)) = HMO.Eplus P := by
  haveI : Nonempty {x : HückelSpace // x ≠ 0} :=
    ⟨⟨psiPlusVec, psiPlusVec_ne_zero⟩⟩
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun x : {x : HückelSpace // x ≠ 0} =>
        (hückelOp P).rayleighQuotient (x : HückelSpace)) :=
      ⟨HMO.Eplus P, by
        rintro _ ⟨x, rfl⟩
        exact eplus_le_rayleigh P hβ x x.2⟩
    exact (ciInf_le hbdd ⟨psiPlusVec, psiPlusVec_ne_zero⟩).trans_eq (rayleigh_psiPlus P)
  · exact le_ciInf fun x => eplus_le_rayleigh P hβ x x.2

/-! ### Instantiating the SCI variational theorems at the Hückel operator -/

/-- SCI's finite-dimensional variational ground-state eigenvalue theorem
(`SCI.variational_ground_is_eigenvalue`) applied to the bridged Hückel operator:
`Eplus P` is an eigenvalue of `(hückelOp P).toLinearMap`. -/
theorem variational_ground_is_eigenvalue_hückel (P : HMO.HückelParameters)
    (hβ : P.beta < 0) :
    Module.End.HasEigenvalue (hückelOp P).toLinearMap (HMO.Eplus P) := by
  haveI : Nonempty {x : HückelSpace // x ≠ 0} :=
    ⟨⟨psiPlusVec, psiPlusVec_ne_zero⟩⟩
  have hT : (hückelOp P).toLinearMap.IsSymmetric := hückelOp_isSymmetric P
  have h := SCI.variational_ground_is_eigenvalue (hückelOp P).toLinearMap hT
  have hcongr :
      (⨅ x : {x : HückelSpace // x ≠ 0},
          (inner ℝ ((hückelOp P).toLinearMap (x : HückelSpace)) (x : HückelSpace) /
            ‖(x : HückelSpace)‖ ^ 2 : ℝ))
        = (⨅ x : {x : HückelSpace // x ≠ 0},
            (hückelOp P).rayleighQuotient (x : HückelSpace)) := by
    have hfun : (fun x : {x : HückelSpace // x ≠ 0} =>
        (inner ℝ ((hückelOp P).toLinearMap (x : HückelSpace)) (x : HückelSpace) /
          ‖(x : HückelSpace)‖ ^ 2 : ℝ))
        = fun x : {x : HückelSpace // x ≠ 0} =>
          (hückelOp P).rayleighQuotient (x : HückelSpace) := by
      funext x
      exact (rayleigh_hückelOp_eq_div P (x : HückelSpace)).symm
    rw [hfun]
  have h₂ : Module.End.HasEigenvalue (hückelOp P).toLinearMap
      (⨅ x : {x : HückelSpace // x ≠ 0},
        (hückelOp P).rayleighQuotient (x : HückelSpace)) := by
    rwa [hcongr] at h
  rwa [rayleigh_iInf_eq_Eplus P hβ] at h₂

/-- SCI's selected-subspace variational upper-bound theorem
(`SCI.variational_selected_subspace_ge_ground`) instantiated at the bridged Hückel
operator: every nontrivial subspace `S` of `HückelSpace` has variational energy at
least the HMO ground energy `Eplus P`. -/
theorem variational_selected_subspace_ge_ground_hückel (P : HMO.HückelParameters)
    (hβ : P.beta < 0) (S : Submodule ℝ HückelSpace) [Nontrivial S] :
    HMO.Eplus P ≤ ⨅ x : {x : S // x ≠ 0},
      (hückelOp P).rayleighQuotient ((x : S) : HückelSpace) := by
  have h := SCI.variational_selected_subspace_ge_ground (hückelOp P) S
  rwa [rayleigh_iInf_eq_Eplus P hβ] at h

/-! ### Proof body of the main result -/

/-- Unified proof of the main conjunction `ChemRelation.Result`. -/
theorem result_holds (P : HMO.HückelParameters) (hβ : P.beta < 0) :
    bridgePremise P ∧
    (⨅ x : {x : HückelSpace // x ≠ 0},
        (hückelOp P).rayleighQuotient (x : HückelSpace)) = HMO.Eplus P ∧
    Module.End.HasEigenvalue (hückelOp P).toLinearMap (HMO.Eplus P) ∧
    (∀ (S : Submodule ℝ HückelSpace) [Nontrivial S],
      HMO.Eplus P ≤ ⨅ x : {x : S // x ≠ 0},
        (hückelOp P).rayleighQuotient ((x : S) : HückelSpace)) ∧
    (hückelOp P).rayleighQuotient psiPlusVec = HMO.Eplus P ∧
    hückelOp P psiPlusVec = HMO.Eplus P • psiPlusVec := by
  refine ⟨bridgePremise_holds P, rayleigh_iInf_eq_Eplus P hβ,
    variational_ground_is_eigenvalue_hückel P hβ, ?_, rayleigh_psiPlus P,
    hückelOp_psiPlusVec P⟩
  intro S hS
  exact variational_selected_subspace_ge_ground_hückel P hβ S

end ChemRelation