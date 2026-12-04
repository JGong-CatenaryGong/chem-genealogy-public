/-
  TH-000075 — from Hessian eigenvalues to harmonic frequencies.

  Frequency-analysis side of the card: a real harmonic frequency exists exactly
  for non-negative curvatures; a negative eigenvalue has no real frequency and is
  reported as an imaginary frequency; a transition-state spectrum therefore has
  exactly one imaginary frequency and real frequencies for all remaining modes.
  Frequencies are reported in the shared kernel unit `SIUnit.hertz`.

  TH-000075 —— 从 Hessian 本征值到谐振频率。

  卡片的频率分析一侧：实谐振频率恰好对应非负曲率；负本征值没有实频率，以虚频率
  报告；因此过渡态谱恰有一个虚频率，其余模的频率为实。频率使用共享 kernel 单位
  `SIUnit.hertz` 报告。
-/
import Proofs.Curvature

namespace PESStat

namespace StationaryModel

variable {n : ℕ}

/-- A real harmonic frequency exists exactly for non-negative curvature:
`ω² = c` is solvable in `ℝ` iff `c ≥ 0`.

实谐振频率恰好对应非负曲率：`ω² = c` 在 `ℝ` 中有解当且仅当 `c ≥ 0`。 -/
theorem hasRealHarmonicFrequency_iff_nonneg (c : ℝ) :
    HasRealHarmonicFrequency c ↔ 0 ≤ c := by
  constructor
  · rintro ⟨ω, rfl⟩
    exact sq_nonneg ω
  · intro hc
    exact ⟨Real.sqrt c, Real.sq_sqrt hc⟩

/-- A negative curvature is an imaginary frequency and admits no real harmonic
frequency.

负曲率是虚频率，且不存在实谐振频率。 -/
theorem negativeCurvature_imaginaryFrequency (M : StationaryModel n) (i : Fin n)
    (h : M.curvature i < 0) :
    IsImaginaryFrequency (M.curvature i) ∧ ¬ HasRealHarmonicFrequency (M.curvature i) := by
  refine ⟨h, ?_⟩
  rw [hasRealHarmonicFrequency_iff_nonneg]
  linarith

/-- A positive curvature has a real harmonic frequency.

正曲率存在实谐振频率。 -/
theorem positiveCurvature_realFrequency (M : StationaryModel n) (i : Fin n)
    (h : 0 < M.curvature i) : HasRealHarmonicFrequency (M.curvature i) := by
  rw [hasRealHarmonicFrequency_iff_nonneg]
  linarith

/-- A transition-state spectrum has exactly one imaginary frequency (the unique
negative mode) and real frequencies for every other mode.

过渡态谱恰有一个虚频率（唯一的负模），其余模的频率均为实。 -/
theorem transitionState_spectrum_frequencies (M : StationaryModel n)
    (h : M.HasTransitionStateSpectrum) :
    ∃ i₀ : Fin n,
      IsImaginaryFrequency (M.curvature i₀) ∧
      ¬ HasRealHarmonicFrequency (M.curvature i₀) ∧
      ∀ j : Fin n, j ≠ i₀ →
        0 < M.curvature j ∧ HasRealHarmonicFrequency (M.curvature j) := by
  obtain ⟨i₀, hi₀neg, hpos⟩ := exists_unique_negativeMode M h.1 h.2
  refine ⟨i₀, (negativeCurvature_imaginaryFrequency M i₀ hi₀neg).1,
    (negativeCurvature_imaginaryFrequency M i₀ hi₀neg).2, ?_⟩
  intro j hj
  exact ⟨hpos j hj, positiveCurvature_realFrequency M j (hpos j hj)⟩

/-- The frequency interface converts a numerical value in `Hz` into the shared
coherent-SI `Quantity` of dimension `frequency` and back without loss.

频率接口把以 `Hz` 表示的数值与共享的一致 SI 量（量纲 `frequency`）互相转换且无损。 -/
theorem frequencyUnit_valueIn_ofValue (ν : ℝ) :
    frequencyUnit.valueIn (frequencyUnit.ofValue ν) = ν :=
  ChemLean.Kernel.SIUnit.valueIn_ofValue frequencyUnit ν

end StationaryModel

end PESStat
