
/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000090
  title: Fermi Golden Rule for Photon Absorption (FGR)
  version: 3
  submission_id: sub_3f289519daa44883c7873701
  repo_commit: 15f029b5c5f4a185f31eeeb10d151b9ad2c55da0
  Source modules copied: Definitions.lean, Statements.lean, Proofs/Example.lean, Proofs/Window.lean
  Local source imports removed so both interfaces can be imported together.
-/


import ChemLean.Kernel.Spectral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- ===== copied from accepted module: Definitions.lean ===== -/

namespace FGR
open MeasureTheory

def selectedEnergy (Ei ℏ ω : ℝ) : ℝ := Ei + ℏ * ω

noncomputable def transition (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (φ : ℝ → ℝ) : ℝ :=
  (2 * Real.pi / ℏ) * ∫ E, ‖V E‖^2 * φ E ∂Measure.dirac (selectedEnergy Ei ℏ ω)

noncomputable def totalRate (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (ρ : ℝ → ℝ) : ℝ :=
  transition Ei ℏ ω V ρ

theorem transition_eval (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (φ : ℝ → ℝ) :
    transition Ei ℏ ω V φ =
      (2 * Real.pi / ℏ) * ‖V (selectedEnergy Ei ℏ ω)‖^2 * φ (selectedEnergy Ei ℏ ω) := by
  rw [transition, integral_dirac, mul_assoc]

end FGR

/- ===== copied from accepted module: Statements.lean ===== -/

namespace FGR
open ChemLean.Kernel

theorem photon_absorption (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hℏ : 0 < ℏ) (hω : 0 < ω) (hρ : 0 ≤ ρ (selectedEnergy Ei ℏ ω)) :
    let Ef := selectedEnergy Ei ℏ ω
    Ei < Ef ∧ Ef - Ei - ℏ * ω = 0 ∧
    (∀ φ : ℝ → ℝ, transition Ei ℏ ω V φ = (2 * Real.pi / ℏ) * ‖V Ef‖^2 * φ Ef) ∧
    totalRate Ei ℏ ω V ρ = (2 * Real.pi / ℏ) * ‖V Ef‖^2 * ρ Ef ∧
    0 ≤ totalRate Ei ℏ ω V ρ ∧
    (totalRate Ei ℏ ω V ρ = 0 ↔ V Ef = 0 ∨ ρ Ef = 0) := by
  dsimp only
  have hpre : 0 < 2 * Real.pi / ℏ := div_pos (mul_pos (by norm_num) Real.pi_pos) hℏ
  have ht := transition_eval Ei ℏ ω V ρ
  change totalRate Ei ℏ ω V ρ = _ at ht
  refine ⟨lt_add_of_pos_right _ (mul_pos hℏ hω), by unfold selectedEnergy; ring,
    transition_eval Ei ℏ ω V, ht, ?_, ?_⟩
  · rw [ht]
    exact mul_nonneg (mul_nonneg hpre.le (sq_nonneg _)) hρ
  · rw [ht]
    simp [mul_eq_zero, hpre.ne']

theorem spectral_level_rate (M : SpectralModel) (i : ℕ) (ℏ ω : ℝ)
    (V : ℝ → ℂ) (ρ : ℝ → ℝ) :
    totalRate (M.energy i) ℏ ω V ρ =
      (2 * Real.pi / ℏ) * ‖V (M.energy i + ℏ * ω)‖^2 * ρ (M.energy i + ℏ * ω) :=
  transition_eval _ _ _ _ _

end FGR

/- ===== copied from accepted module: Proofs/Example.lean ===== -/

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

/- ===== copied from accepted module: Proofs/Window.lean ===== -/

namespace FGR

noncomputable def windowResponse (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (s : Set ℝ) (φ : ℝ → ℝ) : ℝ :=
  transition Ei ℏ ω V (s.indicator φ)

theorem window_selection (Ei ℏ ω : ℝ) (V : ℝ → ℂ) (s : Set ℝ) (φ : ℝ → ℝ) :
    let e := selectedEnergy Ei ℏ ω
    (e ∈ s → windowResponse Ei ℏ ω V s φ =
      (2 * Real.pi / ℏ) * ‖V e‖ ^ 2 * φ e) ∧
    (e ∉ s → windowResponse Ei ℏ ω V s φ = 0) := by
  dsimp only
  unfold windowResponse
  rw [transition_eval]
  constructor
  · intro h
    rw [Set.indicator_of_mem h]
  · intro h
    rw [Set.indicator_of_notMem h, mul_zero]

end FGR
