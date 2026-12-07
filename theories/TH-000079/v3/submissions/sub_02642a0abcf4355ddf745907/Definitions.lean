import ChemLean.Kernel.Spectral
import Mathlib.Data.Set.Finite.Lemmas

namespace HMOSPEC

private theorem hasLowest {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    ∃ i, ∀ j, e i ≤ e j := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ e Set.finite_univ
    ⟨⟨0, hn⟩, Set.mem_univ _⟩
  exact ⟨i, fun j => hi j (Set.mem_univ _)⟩

noncomputable def finiteLadder {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    ChemLean.Kernel.SpectralModel where
  energy
    | 0 => e (Classical.choose (hasLowest hn e))
    | t + 1 => if h : t < n then e ⟨t, h⟩ else e (Classical.choose (hasLowest hn e))
  ground_le t := by
    cases t with
    | zero => exact le_rfl
    | succ t =>
      dsimp only
      split
      · exact Classical.choose_spec (hasLowest hn e) _
      · exact le_rfl
  convention := ⟨"E", "common energy unit of α and β", "on-site energy α"⟩

theorem ladder_range {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    Set.range (finiteLadder hn e).energy = Set.range e := by
  ext x
  constructor
  · rintro ⟨_ | t, rfl⟩
    · exact ⟨_, rfl⟩
    · simp only [finiteLadder]
      split <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val + 1, by simp [finiteLadder, i.isLt]⟩

end HMOSPEC
