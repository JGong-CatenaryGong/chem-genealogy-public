import Statements
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses for TH-000232

The numerical witness `N0 = 2`, `kr = 3`, `knr = 5` has total decay rate
`8`, lifetime `1/8`, photon count `3/4`, and quantum yield `3/8`.  The
two-channel product witness writes the same decay as a product of rates `3` and
`5`; the uniqueness theorem then identifies that product trajectory with the
single-state population trajectory.
-/

namespace PHOTONQY

noncomputable section

theorem witness_instance_exists :
    0 < (2 : ℝ) ∧ 0 < (3 : ℝ) ∧ 0 ≤ (5 : ℝ) := by
  norm_num

theorem witness_parameters :
    totalRate 3 5 = 8 ∧ lifetime 3 5 = 1 / 8 ∧
    photonCount 2 3 5 = 3 / 4 ∧ quantumYield 2 3 5 = 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold totalRate
    norm_num
  · unfold lifetime totalRate
    norm_num
  · rw [photonCount_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [quantumYield_eq_rateRatio (by norm_num) (by norm_num) (by norm_num)]
    norm_num

theorem witness_main_instantiation :
    photonCount 2 3 5 = 3 / 4 ∧
    quantumYield 2 3 5 = 3 / 8 ∧
    lifetime 3 5 = 1 / 8 ∧
    3 = quantumYield 2 3 5 / lifetime 3 5 ∧
    5 = (1 - quantumYield 2 3 5) / lifetime 3 5 := by
  obtain ⟨-, -, -, hlife, hphot, hqy, -, -, -⟩ :=
    quantumYield_from_population (N0 := 2) (kr := 3) (knr := 5)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hphot
    norm_num at h
    exact h
  · have h := hqy
    norm_num at h
    exact h
  · have h := hlife
    norm_num at h
    exact h
  · rw [hqy, hlife]
    norm_num
  · rw [hqy, hlife]
    norm_num

theorem witness_two_channel_product (t : ℝ) (ht : 0 ≤ t) :
    2 * (Real.exp (-3 * t) * Real.exp (-5 * t)) = population 2 3 5 t := by
  have hf : ∀ s, 0 ≤ s →
      HasDerivAt (fun u : ℝ => 2 * (Real.exp (-3 * u) * Real.exp (-5 * u)))
        (-(3 + 5) * (2 * (Real.exp (-3 * s) * Real.exp (-5 * s)))) s := by
    intro s _hs
    have hfpop : (fun u : ℝ => 2 * (Real.exp (-3 * u) * Real.exp (-5 * u))) =
        population 2 3 5 := by
      funext u
      unfold population totalRate
      rw [← Real.exp_add]
      have harg : (-3) * u + (-5) * u = (-(3 + 5)) * u := by ring
      rw [harg]
    have hfs_eq : 2 * (Real.exp (-3 * s) * Real.exp (-5 * s)) =
        population 2 3 5 s := congrFun hfpop s
    rw [hfpop]
    rw [hfs_eq]
    exact population_hasDerivAt 2 3 5 s
  have h0 : (fun u : ℝ => 2 * (Real.exp (-3 * u) * Real.exp (-5 * u))) 0 = 2 := by
    norm_num
  have h := population_unique_nonneg (kr := 3) (knr := 5) (N0 := 2) hf h0 t ht
  simpa using h

end

end PHOTONQY
