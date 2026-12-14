/-
  Bridge proofs, boundary/exclusion lemmas, and concrete witnesses for the
  explored relation between TH-000213 (KATO) and TH-000218 (KSIPT).
-/
import Definitions

namespace ChemRelation

open ChemLean.KATO ChemLean.KSIPT

/-- The quadratic electron–nuclear channel at `Z = 1` has value `1` and radial
derivative `-1` at coalescence. -/
theorem quadraticCuspChannel_one_value_deriv :
    (quadraticCuspChannel 1).radialProfile 0 = 1 ∧
      deriv (quadraticCuspChannel 1).radialProfile 0 = -1 := by
  have hd : deriv (quadraticCuspProfile 1) 0 = -1 := by
    simpa using (hasDerivAt_quadraticCuspProfile 1 0).deriv
  refine ⟨?_, ?_⟩
  · simp [quadraticCuspChannel, quadraticCuspProfile]
  · simpa [quadraticCuspChannel] using hd

/-- Exclusion of the direct bridge `profile = energy`: for every `Z`, the
quadratic channel satisfies the left singular balance but its radial profile
fails the right unit-interval affine interpolation rule at `δ = 1/2`.
Indeed `f(1/2) = 5/4 - Z/2` whereas `(1/2) f(0) + (1/2) f(1) = 3/2 - Z/2`. -/
theorem exclusion_profile_not_affine (Z : ℝ) :
    ¬ UnitIntervalAffine (quadraticCuspProfile Z) := by
  intro h
  have hhalf := h (1 / 2) (by norm_num) (by norm_num)
  have hv : quadraticCuspProfile Z (1 / 2) = 5 / 4 - Z / 2 := by
    unfold quadraticCuspProfile
    ring
  have h0 : quadraticCuspProfile Z 0 = 1 := by
    unfold quadraticCuspProfile
    ring
  have h1 : quadraticCuspProfile Z 1 = 2 - Z := by
    unfold quadraticCuspProfile
    ring
  rw [hv, h0, h1] at hhalf
  linarith

/-- Concrete exclusion witness: a left electron–nuclear channel satisfying the
cusp balance whose radial profile is not a right affine energy curve. -/
theorem exclusion_profile_as_energy_fails :
    ∃ c : CoulombRadialChannel, IsElectronNuclear c 1 ∧
      ¬ UnitIntervalAffine (ProfileAsEnergy c) := by
  refine ⟨quadraticCuspChannel 1, quadraticCuspChannel_isElectronNuclear 1, ?_⟩
  exact exclusion_profile_not_affine 1

/-- Derivative of the right concrete linear model energy `E(x) = -x` at zero. -/
theorem deriv_linearModel_energy_zero :
    deriv (ExactKSModel.linearModel.energy) 0 = -1 := by
  have h : HasDerivAt (fun x : ℝ => -x) (-1) 0 := hasDerivAt_neg' (x := (0 : ℝ))
  have h' : HasDerivAt (ExactKSModel.linearModel.energy) (-1) 0 := by
    simpa [ExactKSModel.linearModel] using h
  exact h'.deriv

/-- Reverse exclusion: the right linear model energy has value `0` and
derivative `-1` at zero, so it cannot be read as a left singular-balance
radial profile at coalescence for any parameters `ℓ, μ, q` with `μ > 0`. -/
theorem exclusion_linearEnergy_not_cusp_balance :
    ¬ ∃ (ℓ : ℕ) (μ q : ℝ), 0 < μ ∧
      ((ℓ : ℝ) + 1) * deriv (ExactKSModel.linearModel.energy) 0 =
        μ * q * ExactKSModel.linearModel.energy 0 := by
  rintro ⟨ℓ, μ, q, hμ, hbal⟩
  rw [deriv_linearModel_energy_zero] at hbal
  have hval : ExactKSModel.linearModel.energy 0 = 0 := by
    simp [ExactKSModel.linearModel]
  rw [hval, mul_zero] at hbal
  have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  linarith

/-- Nonempty concrete witness: an explicit left electron–nuclear channel and
an explicit right exact-KS model coexist and satisfy their own main laws. The
right model is `ExactKSModel.linearModel`, and the left channel is the quadratic
`Z = 1` channel. -/
theorem witness_coexisting_instances :
    ∃ (c : CoulombRadialChannel) (S : ExactKSModel),
      IsElectronNuclear c 1 ∧
      deriv c.radialProfile 0 = (-1 : ℝ) * c.radialProfile 0 ∧
      (∀ M : ℤ, ExactKSModel.IntervalAdmissible S M) ∧
      Continuous S.energy ∧
      (∀ N : ℤ, S.GroundState N → S.GroundState (N - 1) →
        -S.homoEnergy N =
          S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) ∧
        0 < S.ionizationEnergy N) := by
  refine ⟨quadraticCuspChannel 1, ExactKSModel.linearModel, ?_, ?_, ?_, ?_, ?_⟩
  · exact quadraticCuspChannel_isElectronNuclear 1
  · have hcusp := electronNuclear_cusp (quadraticCuspChannel 1) 1
      (quadraticCuspChannel_isElectronNuclear 1)
    have hv : (quadraticCuspChannel 1).radialProfile 0 = 1 :=
      quadraticCuspChannel_one_value_deriv.1
    rw [hv] at hcusp
    simpa [hv] using hcusp
  · exact ExactKSModel.linearModel_all_admissible
  · exact (ExactKSModel.exact_kohn_sham_package ExactKSModel.linearModel
      ExactKSModel.linearModel_all_admissible).2.2
  · intro N hN hNm1
    have hpkg := (ExactKSModel.exact_kohn_sham_package ExactKSModel.linearModel
      ExactKSModel.linearModel_all_admissible).1 N hN hNm1
    exact ⟨hpkg.1, hpkg.2.2⟩

end ChemRelation
