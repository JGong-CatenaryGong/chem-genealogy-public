/-
  Proofs for the relation between TH-000240 (Two-Site Frenkel Exciton Bright
  and Dark State Selection) and TH-000232 (Photon-Counting Quantum Yield of a
  Single Prompt Emitting State).

  [English] The left selection theorem gives the bright-channel rate
  `k_bright = 2 * monomerRef` and the dark-channel rate `0`.  The right
  quantum-yield theorem, applied at the positive bright-channel rate, gives
  `Φ_bright = k_bright/(k_bright + knr)`.  Since the same added nonradiative
  rate `knr` is shared by the monomer reference, `Φ_monomer =
  monomerRef/(monomerRef + knr) ≤ Φ_bright`, with strict inequality exactly
  when `knr > 0`; at `knr = 0` both ideal yields saturate at `1` and the
  factor-of-two radiative enhancement becomes invisible to the quantum yield.
  The dark channel has `kr = 0`, so the right-hand hypothesis `kr > 0` fails;
  its definitional yield is `0` and it remains distinguishable from the bright
  channel for every `knr ≥ 0`.  All bridges are explicit hypotheses.

  [中文] 左选择定理给出亮通道速率 `k_bright = 2 * monomerRef` 与暗通道速率
  `0`。把右工产量子产率定理用于正的亮通道速率，得到
  `Φ_bright = k_bright/(k_bright + knr)`。由于单体参考与亮通道共享同一个新增
  非辐射速率 `knr`，`Φ_monomer = monomerRef/(monomerRef + knr) ≤ Φ_bright`，
  且严格不等价恰在 `knr > 0` 时成立；在 `knr = 0` 时两个理想产率都饱和为
  `1`，因子二的辐射增强对量子产率不可见。暗通道 `kr = 0`，右工件假设
  `kr > 0` 失效；其定义性产率为 `0`，且对任意 `knr ≥ 0` 都与亮通道可区分。
  所有桥均为显式假设。
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChemRelation

noncomputable section

/-! ## Left-hand rate dictionary and positivity -/

/-- The parallel bright channel is twice the monomer reference rate. -/
lemma brightRate_eq_twice_monomer (kappa : ℝ) (mu : Dipole) :
    brightRate kappa mu = 2 * monomerRef kappa mu :=
  (FRENKEL2.parallel_radiative_rates kappa mu).1

/-- The parallel dark channel has zero radiative rate. -/
lemma darkRate_eq_zero (kappa : ℝ) (mu : Dipole) :
    darkRate kappa mu = 0 :=
  (FRENKEL2.parallel_radiative_rates kappa mu).2

/-- The bright channel rate is positive under the bridge hypotheses. -/
lemma brightRate_pos {kappa : ℝ} {mu : Dipole}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu) :
    0 < brightRate kappa mu :=
  FRENKEL2.bright_channel_rate_positive kappa mu hκ hμ

/-- The monomer reference rate is positive under the bridge hypotheses. -/
lemma monomerRef_pos {kappa : ℝ} {mu : Dipole}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu) :
    0 < monomerRef kappa mu := by
  unfold monomerRef FRENKEL2.monomerRate
  exact mul_pos hκ hμ

/-- The antiparallel bright channel rate equals the parallel bright channel
    rate, since both are `2 κ |μ|²`. -/
lemma antiBrightRate_eq_twice_monomer (kappa : ℝ) (mu : Dipole) :
    antiBrightRate kappa mu = 2 * monomerRef kappa mu :=
  (FRENKEL2.antiparallel_radiative_rates kappa mu).2

/-- The antiparallel dark channel rate is zero. -/
lemma antiDarkRate_eq_zero (kappa : ℝ) (mu : Dipole) :
    antiDarkRate kappa mu = 0 :=
  (FRENKEL2.antiparallel_radiative_rates kappa mu).1

lemma antiBrightRate_eq_brightRate (kappa : ℝ) (mu : Dipole) :
    antiBrightRate kappa mu = brightRate kappa mu := by
  rw [antiBrightRate_eq_twice_monomer, brightRate_eq_twice_monomer]

lemma antiDarkRate_eq_darkRate (kappa : ℝ) (mu : Dipole) :
    antiDarkRate kappa mu = darkRate kappa mu := by
  rw [antiDarkRate_eq_zero, darkRate_eq_zero]

lemma antiBrightRate_pos {kappa : ℝ} {mu : Dipole}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu) :
    0 < antiBrightRate kappa mu := by
  rw [antiBrightRate_eq_twice_monomer]
  have hm := monomerRef_pos hκ hμ
  linarith

/-! ## Right-hand definitions at zero radiative rate -/

/-- At zero radiative rate the right-hand photon count integral is zero,
    for every `N0` and `knr`.  This uses only the right-hand definition. -/
lemma photonCount_zero_rate (N0 knr : ℝ) :
    PHOTONQY.photonCount N0 0 knr = 0 := by
  unfold PHOTONQY.photonCount
  have hfun : (fun t : ℝ => (0 : ℝ) * PHOTONQY.population N0 0 knr t) =
      (fun _ : ℝ => (0 : ℝ)) := by
    funext t
    ring
  rw [hfun]
  simp

/-- At zero radiative rate the right-hand quantum yield is zero for nonzero
    `N0`.  The right-hand positive-rate theorem cannot be applied here; this
    is the definitional zero-rate value. -/
lemma quantumYield_zero_rate (N0 knr : ℝ) :
    PHOTONQY.quantumYield N0 0 knr = 0 := by
  unfold PHOTONQY.quantumYield
  rw [photonCount_zero_rate]
  simp

/-! ## Composed yields -/

/-- The composed bright yield is `kr/(kr + knr)` at `kr = brightRate`. -/
lemma brightYield_eq {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    brightYield N0 kappa knr mu =
      brightRate kappa mu / (brightRate kappa mu + knr) := by
  unfold brightYield
  exact PHOTONQY.quantumYield_eq_rateRatio hN0 (brightRate_pos hκ hμ) hknr

/-- The monomer-reference yield is `kr/(kr + knr)` at `kr = monomerRef`. -/
lemma monomerYield_eq {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    monomerYield N0 kappa knr mu =
      monomerRef kappa mu / (monomerRef kappa mu + knr) := by
  unfold monomerYield
  exact PHOTONQY.quantumYield_eq_rateRatio hN0 (monomerRef_pos hκ hμ) hknr

/-- The dark-channel yield is zero, evaluated from the right-hand definition
    at `kr = darkRate = 0`. -/
lemma darkYield_eq_zero {N0 kappa knr : ℝ} {mu : Dipole} :
    darkYield N0 kappa knr mu = 0 := by
  unfold darkYield
  rw [darkRate_eq_zero]
  exact quantumYield_zero_rate N0 knr

/-- The antiparallel bright yield equals the parallel bright yield. -/
lemma antiBrightYield_eq_brightYield (N0 kappa knr : ℝ) (mu : Dipole) :
    antiBrightYield N0 kappa knr mu = brightYield N0 kappa knr mu := by
  unfold antiBrightYield brightYield
  rw [antiBrightRate_eq_brightRate]

/-- The antiparallel dark yield equals the parallel dark yield. -/
lemma antiDarkYield_eq_darkYield (N0 kappa knr : ℝ) (mu : Dipole) :
    antiDarkYield N0 kappa knr mu = darkYield N0 kappa knr mu := by
  unfold antiDarkYield darkYield
  rw [antiDarkRate_eq_darkRate]

/-- The bright-channel yield is strictly positive. -/
lemma brightYield_pos {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    0 < brightYield N0 kappa knr mu := by
  rw [brightYield_eq hN0 hκ hμ hknr]
  have hb := brightRate_pos hκ hμ
  have hden : 0 < brightRate kappa mu + knr := by linarith
  exact div_pos hb hden

/-- The monomer-reference yield is strictly positive. -/
lemma monomerYield_pos {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    0 < monomerYield N0 kappa knr mu := by
  rw [monomerYield_eq hN0 hκ hμ hknr]
  have hm := monomerRef_pos hκ hμ
  have hden : 0 < monomerRef kappa mu + knr := by linarith
  exact div_pos hm hden

/-- **Yield ordering.**  With the same nonradiative rate, the monomer reference
    has yield at most the bright channel yield. -/
lemma monomerYield_le_brightYield {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    monomerYield N0 kappa knr mu ≤ brightYield N0 kappa knr mu := by
  rw [monomerYield_eq hN0 hκ hμ hknr, brightYield_eq hN0 hκ hμ hknr]
  have hm := monomerRef_pos hκ hμ
  have hden1 : 0 < monomerRef kappa mu + knr := by linarith
  have hden2 : 0 < brightRate kappa mu + knr := by
    have hb := brightRate_pos hκ hμ
    linarith
  rw [div_le_div_iff₀ hden1 hden2, brightRate_eq_twice_monomer]
  have hmn : 0 ≤ monomerRef kappa mu * knr := mul_nonneg (le_of_lt hm) hknr
  nlinarith [hm, hknr, hmn]

/-- **Strict yield ordering.**  When the nonradiative rate is positive, the
    factor-of-two bright-channel rate gives a strictly larger yield than the
    monomer reference. -/
lemma monomerYield_lt_brightYield_of_pos {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) (hknrpos : 0 < knr) :
    monomerYield N0 kappa knr mu < brightYield N0 kappa knr mu := by
  rw [monomerYield_eq hN0 hκ hμ hknr, brightYield_eq hN0 hκ hμ hknr]
  have hm := monomerRef_pos hκ hμ
  have hden1 : 0 < monomerRef kappa mu + knr := by linarith
  have hden2 : 0 < brightRate kappa mu + knr := by
    have hb := brightRate_pos hκ hμ
    linarith
  rw [div_lt_div_iff₀ hden1 hden2, brightRate_eq_twice_monomer]
  have hmn : 0 < monomerRef kappa mu * knr := mul_pos hm hknrpos
  nlinarith [hm, hknr, hmn]

/-- **Ideal limit.**  At `knr = 0` both the bright and the monomer-reference
    yields saturate at `1`, so the factor-of-two radiative enhancement is
    invisible to the ideal quantum yield. -/
lemma yields_ideal {N0 kappa : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu) :
    brightYield N0 kappa 0 mu = 1 ∧ monomerYield N0 kappa 0 mu = 1 := by
  constructor
  · rw [brightYield_eq hN0 hκ hμ (le_refl 0), add_zero,
      div_self (ne_of_gt (brightRate_pos hκ hμ))]
  · rw [monomerYield_eq hN0 hκ hμ (le_refl 0), add_zero,
      div_self (ne_of_gt (monomerRef_pos hκ hμ))]

/-- The bright yield equals `k_bright * τ_bright` (right-hand identity). -/
lemma brightYield_eq_rate_mul_lifetime {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    brightYield N0 kappa knr mu =
      brightRate kappa mu * PHOTONQY.lifetime (brightRate kappa mu) knr :=
  PHOTONQY.quantumYield_eq_rate_mul_lifetime hN0 (brightRate_pos hκ hμ) hknr

/-- The bright photon count is `N0 * k_bright/(k_bright + knr)`. -/
lemma brightPhotonCount_eq {N0 kappa knr : ℝ} {mu : Dipole}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu) (hknr : 0 ≤ knr) :
    PHOTONQY.photonCount N0 (brightRate kappa mu) knr =
      N0 * brightRate kappa mu / (brightRate kappa mu + knr) :=
  PHOTONQY.photonCount_eq (brightRate_pos hκ hμ) hknr

/-- The bright radiative rate is reconstructed from the composed yield and
    lifetime (right-hand identity). -/
lemma brightRate_reconstructed {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    brightRate kappa mu =
      PHOTONQY.radiativeRateFromYield
        (PHOTONQY.quantumYield N0 (brightRate kappa mu) knr)
        (PHOTONQY.lifetime (brightRate kappa mu) knr) :=
  PHOTONQY.radiativeRate_from_yield hN0 (brightRate_pos hκ hμ) hknr

/-- **Exact yield difference.**  The bright-minus-monomer yield is
    `monomerRef * knr / ((brightRate + knr)(monomerRef + knr))`. -/
lemma yield_diff {N0 kappa knr : ℝ} {mu : Dipole}
    (hN0 : 0 < N0) (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hknr : 0 ≤ knr) :
    brightYield N0 kappa knr mu - monomerYield N0 kappa knr mu =
      monomerRef kappa mu * knr /
        ((brightRate kappa mu + knr) * (monomerRef kappa mu + knr)) := by
  rw [brightYield_eq hN0 hκ hμ hknr, monomerYield_eq hN0 hκ hμ hknr,
    brightRate_eq_twice_monomer]
  have hm := monomerRef_pos hκ hμ
  have hd1 : 2 * monomerRef kappa mu + knr ≠ 0 := by
    have : 0 < 2 * monomerRef kappa mu := by linarith
    linarith
  have hd2 : monomerRef kappa mu + knr ≠ 0 := by linarith
  field_simp [hd1, hd2]
  ring

/-! ## Main result core -/

/-- Core conjunction of the conditional composition.  All bridge hypotheses
    are explicit arguments. -/
lemma resultCore {kappa : ℝ} {mu : Dipole} {N0 knr : ℝ}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hN0 : 0 < N0) (hknr : 0 ≤ knr) :
    (FRENKEL2.ParallelRadiativeSelection kappa mu ∧
     brightRate kappa mu = 2 * monomerRef kappa mu ∧
     darkRate kappa mu = 0 ∧
     0 < brightRate kappa mu ∧
     0 < monomerRef kappa mu) ∧
    (brightYield N0 kappa knr mu =
        brightRate kappa mu / (brightRate kappa mu + knr) ∧
     monomerYield N0 kappa knr mu =
        monomerRef kappa mu / (monomerRef kappa mu + knr) ∧
     darkYield N0 kappa knr mu = 0 ∧
     0 < brightYield N0 kappa knr mu ∧
     brightYield N0 kappa knr mu =
        brightRate kappa mu * PHOTONQY.lifetime (brightRate kappa mu) knr ∧
     PHOTONQY.photonCount N0 (brightRate kappa mu) knr =
        N0 * brightRate kappa mu / (brightRate kappa mu + knr) ∧
     brightRate kappa mu =
        PHOTONQY.radiativeRateFromYield
          (PHOTONQY.quantumYield N0 (brightRate kappa mu) knr)
          (PHOTONQY.lifetime (brightRate kappa mu) knr)) ∧
    (monomerYield N0 kappa knr mu ≤ brightYield N0 kappa knr mu ∧
     (0 < knr →
        monomerYield N0 kappa knr mu < brightYield N0 kappa knr mu) ∧
     (knr = 0 → brightYield N0 kappa knr mu = 1 ∧
        monomerYield N0 kappa knr mu = 1) ∧
     darkYield N0 kappa knr mu < brightYield N0 kappa knr mu ∧
     (brightYield N0 kappa knr mu - monomerYield N0 kappa knr mu =
        monomerRef kappa mu * knr /
          ((brightRate kappa mu + knr) *
            (monomerRef kappa mu + knr)))) ∧
    (¬ (0 < darkRate kappa mu)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact FRENKEL2.parallel_radiative_rates kappa mu
  · exact brightRate_eq_twice_monomer kappa mu
  · exact darkRate_eq_zero kappa mu
  · exact brightRate_pos hκ hμ
  · exact monomerRef_pos hκ hμ
  · exact brightYield_eq hN0 hκ hμ hknr
  · exact monomerYield_eq hN0 hκ hμ hknr
  · exact darkYield_eq_zero (kappa := kappa) (knr := knr) (mu := mu)
  · exact brightYield_pos hN0 hκ hμ hknr
  · exact brightYield_eq_rate_mul_lifetime hN0 hκ hμ hknr
  · exact brightPhotonCount_eq hκ hμ hknr
  · exact brightRate_reconstructed hN0 hκ hμ hknr
  · exact monomerYield_le_brightYield hN0 hκ hμ hknr
  · intro hknrpos
    exact monomerYield_lt_brightYield_of_pos hN0 hκ hμ hknr hknrpos
  · intro hzero
    have h := yields_ideal (N0 := N0) (kappa := kappa) (mu := mu) hN0 hκ hμ
    rw [hzero]
    exact h
  · rw [darkYield_eq_zero (kappa := kappa) (mu := mu) (knr := knr)]
    exact brightYield_pos hN0 hκ hμ hknr
  · exact yield_diff hN0 hκ hμ hknr
  · rw [darkRate_eq_zero]
    exact lt_irrefl 0

/-- Core conjunction for the antiparallel orientation.  The left-hand
    selection rules exchange the bright and dark labels, but the composed
    yield structure is identical because the bright rate is again
    `2 * monomerRef` and the dark rate is again `0`. -/
lemma antiparallelResultCore {kappa : ℝ} {mu : Dipole} {N0 knr : ℝ}
    (hκ : 0 < kappa) (hμ : 0 < FRENKEL2.dipoleNormSq mu)
    (hN0 : 0 < N0) (hknr : 0 ≤ knr) :
    (FRENKEL2.AntiparallelRadiativeSelection kappa mu ∧
     antiBrightRate kappa mu = 2 * monomerRef kappa mu ∧
     antiDarkRate kappa mu = 0 ∧
     0 < antiBrightRate kappa mu) ∧
    (antiBrightYield N0 kappa knr mu =
        antiBrightRate kappa mu / (antiBrightRate kappa mu + knr) ∧
     antiDarkYield N0 kappa knr mu = 0 ∧
     0 < antiBrightYield N0 kappa knr mu) ∧
    (antiBrightYield N0 kappa knr mu =
        brightYield N0 kappa knr mu ∧
     antiDarkYield N0 kappa knr mu =
        darkYield N0 kappa knr mu ∧
     antiDarkYield N0 kappa knr mu < antiBrightYield N0 kappa knr mu) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact FRENKEL2.antiparallel_radiative_rates kappa mu
  · exact antiBrightRate_eq_twice_monomer kappa mu
  · exact antiDarkRate_eq_zero kappa mu
  · exact antiBrightRate_pos hκ hμ
  · unfold antiBrightYield
    exact PHOTONQY.quantumYield_eq_rateRatio hN0 (antiBrightRate_pos hκ hμ) hknr
  · unfold antiDarkYield
    rw [antiDarkRate_eq_zero]
    exact quantumYield_zero_rate N0 knr
  · rw [antiBrightYield_eq_brightYield]
    exact brightYield_pos hN0 hκ hμ hknr
  · rw [antiBrightYield_eq_brightYield]
  · rw [antiDarkYield_eq_darkYield]
  · rw [antiBrightYield_eq_brightYield, antiDarkYield_eq_darkYield,
      darkYield_eq_zero (kappa := kappa) (mu := mu) (knr := knr)]
    exact brightYield_pos hN0 hκ hμ hknr

end

end ChemRelation
