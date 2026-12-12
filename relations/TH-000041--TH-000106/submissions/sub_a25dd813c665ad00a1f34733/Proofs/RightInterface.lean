/-
Source / 来源 : TH-000106 "Marcus–Levich–Jortner State-Resolved Vibronic Rate",
version 3. Submission `sub_ec6b453d306103d654ee3066`, repo commit
`fc9899de17f28b1ee306b3f0736e64ef7cb00041`.

Interface copy: declaration names and signatures are preserved verbatim
(`MLJ.prefactor`, `MLJ.profile`, `MLJ.overlapSq`, `MLJ.reactant`, `MLJ.channel`,
`MLJ.totalRate`, `MLJ.state_resolved_rate`).
-/
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MLJ
open ChemLean.Kernel
noncomputable section
variable {I J H : Type*}

def prefactor (β Λ Δ ℏ : ℝ) : ℝ := Δ^2 / ℏ * Real.sqrt (Real.pi * β / Λ)

def profile (β Λ ε e₀ e₁ : ℝ) : ℝ :=
  Real.exp (-β * (Λ - ε + e₁ - e₀)^2 / (4 * Λ))

def overlapSq [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) : ℝ :=
  ‖inner ℂ u v‖^2

def reactant [Fintype I] [Nonempty I] (β : ℝ) (hβ : 0 < β) (e : I → ℝ) :
    DiscreteEnsemble I where
  energy := e
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => zero_lt_one
  beta := β
  beta_pos := hβ
  nonempty := inferInstance

variable [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def channel (E : DiscreteEnsemble I) (Λ Δ ℏ ε : ℝ) (e : J → ℝ)
    (u : I → H) (v : J → H) (i : I) (j : J) : ℝ :=
  prefactor E.beta Λ Δ ℏ * E.prob i * overlapSq (u i) (v j) *
    profile E.beta Λ ε (E.energy i) (e j)

def totalRate [Fintype J] (E : DiscreteEnsemble I) (Λ Δ ℏ ε : ℝ) (e : J → ℝ)
    (u : I → H) (v : J → H) : ℝ :=
  prefactor E.beta Λ Δ ℏ * E.ensembleAverage (fun i =>
    ∑ j, overlapSq (u i) (v j) * profile E.beta Λ ε (E.energy i) (e j))

end

theorem state_resolved_rate {I J H : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (β Λ Δ ℏ ε : ℝ) (hβ : 0 < β) (hΛ : 0 < Λ) (hℏ : 0 < ℏ)
    (e₀ : I → ℝ) (e₁ : J → ℝ) (u : I → H) (v : J → H) :
    let E := reactant β hβ e₀
    let k := channel E Λ Δ ℏ ε e₁ u v
    totalRate E Λ Δ ℏ ε e₁ u v = ∑ i, ∑ j, k i j ∧
    (∀ i j, k i j =
      (Δ^2 / ℏ * Real.sqrt (Real.pi * β / Λ)) *
      (Real.exp (-(β * e₀ i)) / ∑ m, Real.exp (-(β * e₀ m))) *
      ‖inner ℂ (u i) (v j)‖^2 *
      Real.exp (-β * (Λ - ε + e₁ j - e₀ i)^2 / (4*Λ))) ∧
    (∑ i, E.prob i) = 1 ∧ (∀ i j, 0 ≤ k i j) ∧ 0 ≤ totalRate E Λ Δ ℏ ε e₁ u v := by
  dsimp only
  let E := reactant β hβ e₀
  have hsum : totalRate E Λ Δ ℏ ε e₁ u v =
      ∑ i, ∑ j, channel E Λ Δ ℏ ε e₁ u v i j := by
    unfold totalRate DiscreteEnsemble.ensembleAverage channel
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hn (i : I) (j : J) : 0 ≤ channel E Λ Δ ℏ ε e₁ u v i j := by
    unfold channel prefactor overlapSq profile
    have hp := (E.prob_pos i).le
    have hs := (Real.sqrt_pos.2 (div_pos (mul_pos Real.pi_pos E.beta_pos) hΛ)).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hℏ.le) hs) hp)
      (sq_nonneg _)) (Real.exp_pos _).le
  refine ⟨hsum, ?_, E.sum_prob_eq_one, hn, ?_⟩
  · intro i j
    simp [channel, prefactor, overlapSq, profile, reactant,
      DiscreteEnsemble.prob, DiscreteEnsemble.partitionFunction, DiscreteEnsemble.boltzmannWeight]
  · rw [hsum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j

end MLJ
