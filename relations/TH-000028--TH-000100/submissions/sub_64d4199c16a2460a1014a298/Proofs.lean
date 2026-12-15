/-
  Proofs for the conditional composition between TH-000028 (Förster resonance
  energy transfer) and TH-000100 (Strickler–Berg integrated absorption–emission
  relation).

  The substantive content is: if the FRET donor decay rate `k_D` is identified
  with the Strickler–Berg total donor decay rate `k_r + k_nr` (the explicit
  bridge premise), then the left weak-coupling transfer efficiency equals the
  card's distance law, attains `1/2` exactly at `R = R₀` where `k_T = k_D`,
  halves the right-hand residual fluorescence yield, and splits the donor decay
  channels with transfer-to-radiative ratio `k_T/k_r`.

  此处证明 TH-000028 与 TH-000100 之间的条件组合：若把 Förster 供体衰变速率
  `k_D` 识别为 Strickler–Berg 供体总衰变速率 `k_r + k_nr`（显式桥前提），则
  左侧弱耦合转移效率等于理论卡距离律，在 `R=R₀`（`k_T=k_D`）处取 `1/2`，使右
  侧剩余荧光产率减半，并与辐射/非辐射通道共同构成归一化分拆，转移与辐射产率
  之比为 `k_T/k_r`。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section

namespace ChemRelation

open ChemLean.Kernel

/-- **Definitional branching-ratio agreement.**  The left interface's rate
efficiency `rateEfficiency kD kT = kT/(kT+kD)`, with the donor decay role
played by the right nonradiative rate `k_nr` and the transfer role played by
the right radiative rate `k_r`, is definitionally the right interface's
fluorescence yield `fluorescenceYield kr knr = kr/(kr+knr)`.

**定义性分支比一致。** 把左接口速率效率 `rateEfficiency kD kT = kT/(kT+kD)`
中的供体衰变角色换成右工件的非辐射速率 `k_nr`、转移角色换成右工件的辐射速率
`k_r`，恰按定义为右接口的荧光产率
`fluorescenceYield kr knr = kr/(kr+knr)`。 -/
theorem rateEfficiency_eq_fluorescenceYield (kr knr : ℝ) :
    Forster.rateEfficiency knr kr = SB.fluorescenceYield kr knr := rfl

/-- Half-point characterization on the left: for positive `k_D`, the rate
efficiency equals `1/2` iff the transfer rate equals the donor decay rate.
(left: `Forster.rateEfficiency_self` provides the reverse implication).

左侧半分点刻画：当 `k_D > 0` 时，速率效率为 `1/2` 当且仅当转移速率等于供体
衰变速率（反向蕴含由 `Forster.rateEfficiency_self` 给出）。 -/
theorem rateEfficiency_eq_half_iff {kD kT : ℝ} (hkD : 0 < kD) :
    Forster.rateEfficiency kD kT = 1 / 2 ↔ kT = kD := by
  constructor
  · intro h
    have hden : kT + kD ≠ 0 := by
      intro h0
      unfold Forster.rateEfficiency at h
      rw [h0, div_zero] at h
      norm_num at h
    unfold Forster.rateEfficiency at h
    field_simp [hden] at h
    linarith
  · intro h
    rw [h]
    exact Forster.rateEfficiency_self hkD

/-- Half-point characterization on the right: for positive `k_r`, the
Strickler–Berg fluorescence yield equals `1/2` iff the radiative and
nonradiative rates are equal.

右侧半分点刻画：当 `k_r > 0` 时，Strickler–Berg 荧光产率为 `1/2` 当且仅当
辐射速率与非辐射速率相等。 -/
theorem fluorescenceYield_eq_half_iff {kr knr : ℝ} (hkr : 0 < kr) :
    SB.fluorescenceYield kr knr = 1 / 2 ↔ kr = knr := by
  constructor
  · intro h
    have hden : kr + knr ≠ 0 := by
      intro h0
      unfold SB.fluorescenceYield at h
      rw [h0, div_zero] at h
      norm_num at h
    unfold SB.fluorescenceYield at h
    field_simp [hden] at h
    linarith
  · intro h
    unfold SB.fluorescenceYield
    rw [← h]
    have h2 : kr + kr ≠ 0 := by linarith
    field_simp [h2]
    ring

/-- The bridge premise is equivalently the statement that `k_D` is the inverse
of the Strickler–Berg observed lifetime.

桥前提等价于 `k_D` 是 Strickler–Berg 实测寿命的倒数。 -/
theorem bridgePremise_iff_observedLifetime (kr knr kD : ℝ) :
    bridgePremise kr knr kD ↔ kD = (SB.observedLifetime kr knr)⁻¹ := by
  unfold bridgePremise SB.observedLifetime
  rw [inv_inv]

/-- At the Förster radius with `k_D = k_r + k_nr`, the donor's residual
radiative yield is exactly half of its transfer-free fluorescence yield.

在 Förster 半径且 `k_D = k_r + k_nr` 时，供体剩余辐射产率恰为无转移荧光产率的
一半。 -/
theorem fretResidualYield_at_R0 {kr knr : ℝ} (hsum : kr + knr ≠ 0) :
    fretResidualYield kr knr (kr + knr) = SB.fluorescenceYield kr knr / 2 := by
  unfold fretResidualYield SB.fluorescenceYield
  have hden : kr + (knr + (kr + knr)) ≠ 0 := by
    intro h
    apply hsum
    linarith
  field_simp [hden, hsum]
  ring

/-- Channel partition: with the bridge `k_D = k_r + k_nr`, the FRET efficiency
`k_T/(k_T + k_D)`, the residual radiative branching `k_r/(k_r+k_nr+k_T)` and
the nonradiative branching `k_nr/(k_r+k_nr+k_T)` sum to one.

通道分拆：在桥前提 `k_D = k_r + k_nr` 下，FRET 效率
`k_T/(k_T + k_D)`、剩余辐射分支 `k_r/(k_r+k_nr+k_T)` 与非辐射分支
`k_nr/(k_r+k_nr+k_T)` 之和为 1。 -/
theorem fret_channel_partition {kr knr kT : ℝ}
    (hden : kr + knr + kT ≠ 0) :
    Forster.rateEfficiency (kr + knr) kT +
      fretResidualYield kr knr kT + knr / (kr + knr + kT) = 1 := by
  unfold Forster.rateEfficiency fretResidualYield SB.fluorescenceYield
  have h1 : kT + (kr + knr) ≠ 0 := by
    intro h
    apply hden
    linarith
  have h2 : kr + (knr + kT) ≠ 0 := by
    intro h
    apply hden
    linarith
  field_simp [h1, h2, hden]
  ring

/-- Transfer-to-radiative observable ratio: under the bridge, the ratio of the
FRET efficiency to the residual donor fluorescence yield is `k_T/k_r`.

转移/辐射可观测比值：在桥前提下，FRET 效率与剩余供体荧光产率之比为
`k_T/k_r`。 -/
theorem fret_efficiency_ratio_residualYield {kr knr kT : ℝ}
    (hkr : 0 < kr) (hden : kr + knr + kT ≠ 0) :
    Forster.rateEfficiency (kr + knr) kT /
        fretResidualYield kr knr kT = kT / kr := by
  unfold Forster.rateEfficiency fretResidualYield SB.fluorescenceYield
  have h1 : kT + (kr + knr) ≠ 0 := by
    intro h
    apply hden
    linarith
  have h2 : kr + (knr + kT) ≠ 0 := by
    intro h
    apply hden
    linarith
  have hkrne : kr ≠ 0 := ne_of_gt hkr
  have hY : kr / (kr + (knr + kT)) ≠ 0 := div_ne_zero hkrne h2
  field_simp [h1, h2, hden, hkrne, hY]
  ring

/-- Special case of no nonradiative channel: when `k_nr = 0` the FRET
efficiency and the residual donor fluorescence yield add to one.

无非辐射通道特例：当 `k_nr = 0` 时，FRET 效率与剩余供体荧光产率之和为 1。 -/
theorem fret_efficiency_add_yield_of_nonradiative_zero {kr kT : ℝ}
    (_hkr : 0 < kr) (hden : kr + kT ≠ 0) :
    Forster.rateEfficiency kr kT + SB.fluorescenceYield kr kT = 1 := by
  unfold Forster.rateEfficiency SB.fluorescenceYield
  have h1 : kT + kr ≠ 0 := by
    intro h
    apply hden
    linarith
  field_simp [h1, hden]
  ring

/-- **Main relation theorem.**  Under the explicit bridge premise
`bridgePremise kr knr kD : k_D = k_r + k_nr` and positivity/nonnegativity
hypotheses, both accepted interfaces compose to give `ResultStatement`.

**主关系定理。** 在显式桥前提 `bridgePremise kr knr kD : k_D = k_r + k_nr` 与
正性/非负性假设下，双方已接受接口条件组合得到 `ResultStatement`。 -/
theorem result {kr knr kD R0 R : ℝ}
    (hbridge : bridgePremise kr knr kD)
    (hkr : 0 < kr) (hknr : 0 ≤ knr) (hR0 : 0 < R0) (hR : 0 < R) :
    ResultStatement kr knr kD R0 R := by
  have hD : kD = kr + knr := hbridge
  have hkD : 0 < kD := by rw [hD]; linarith
  have hsum : kr + knr ≠ 0 := by linarith
  have hTpos : 0 < Forster.transferRate kD R R0 := by
    unfold Forster.transferRate
    exact mul_pos hkD (pow_pos (div_pos hR0 hR) 6)
  have hTpos' : 0 < Forster.transferRate (kr + knr) R R0 := by
    rw [← hD]
    exact hTpos
  have hden : kr + knr + Forster.transferRate (kr + knr) R R0 ≠ 0 := by
    linarith
  have htau : kD = (SB.observedLifetime kr knr)⁻¹ :=
    (bridgePremise_iff_observedLifetime kr knr kD).mp hbridge
  have hE : Forster.rateEfficiency kD (Forster.transferRate kD R R0) =
      Forster.transferEfficiency R R0 :=
    Forster.rateEfficiency_forsterRate hkD hR hR0
  have hcard : Forster.transferEfficiency R R0 =
      1 / (1 + (R / R0) ^ 6) := rfl
  have hcrit := Forster.forster_rate_criterion (kD := kD) (R0 := R0) hkD hR0
  have hrate : Forster.transferRate kD R0 R0 = kD := hcrit.1
  have hhalf : Forster.rateEfficiency kD (Forster.transferRate kD R0 R0) =
      1 / 2 := hcrit.2
  have hresHalf : fretResidualYield kr knr (Forster.transferRate kD R0 R0) =
      SB.fluorescenceYield kr knr / 2 := by
    rw [hrate, hD]
    exact fretResidualYield_at_R0 hsum
  have hpart : Forster.rateEfficiency kD (Forster.transferRate kD R R0) +
      fretResidualYield kr knr (Forster.transferRate kD R R0) +
      knr / (kr + knr + Forster.transferRate kD R R0) = 1 := by
    rw [hD]
    exact fret_channel_partition (kr := kr) (knr := knr)
      (kT := Forster.transferRate (kr + knr) R R0) hden
  have hratio : Forster.rateEfficiency kD (Forster.transferRate kD R R0) /
      fretResidualYield kr knr (Forster.transferRate kD R R0) =
      Forster.transferRate kD R R0 / kr := by
    rw [hD]
    exact fret_efficiency_ratio_residualYield (kr := kr) (knr := knr)
      (kT := Forster.transferRate (kr + knr) R R0) hkr hden
  exact ⟨htau, hE, hcard, hhalf, hrate, hresHalf, hpart, hratio⟩

/-- **Band-level specialization.**  When the Strickler–Berg radiative rate
`k_r` is itself computed from an accepted constant-moment absorption band
(`SB.bandRate` with `constMomentShape`), it is positive by `SB.bandRate_pos`,
equals the sum of the single-line rates by the accepted band identity
`SB.strickler_berg_theorem`, and the bridge `k_D = k_r + k_nr` composes it with
the Förster efficiency law.

**带级特化。** 当 Strickler–Berg 辐射速率 `k_r` 由已接受的恒定矩吸收带
（`constMomentShape` 下的 `SB.bandRate`）计算时，由 `SB.bandRate_pos` 得其为正，
由已接受的带恒等式 `SB.strickler_berg_theorem` 得它等于各单线速率之和，并由桥
`k_D = k_r + k_nr` 与 Förster 效率律组合。 -/
theorem result_band {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    {kappa n gl gu g knr R0 R : ℝ}
    (hg : 0 < g) (hκ : 0 < kappa) (hn : 0 < n) (hgl : 0 < gl) (hgu : 0 < gu)
    (hknr : 0 ≤ knr) (hR0 : 0 < R0) (hR : 0 < R) :
    ResultStatement
        (SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g))
        knr
        (SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) + knr)
        R0 R ∧
      SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) =
        ∑ i, SB.lineRate kappa n gl gu g (nu i) := by
  have hkr :
      0 < SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) :=
    SB.bandRate_pos hN hnu (fun _ => hg) hκ hn hgl hgu
  have hres : ResultStatement
      (SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g))
      knr
      (SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) + knr)
      R0 R :=
    result
      (kr := SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g))
      (knr := knr)
      (kD := SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) + knr)
      (R0 := R0) (R := R) rfl hkr hknr hR0 hR
  have hid :
      SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) =
        ∑ i, SB.lineRate kappa n gl gu g (nu i) :=
    SB.strickler_berg_theorem hN nu hnu kappa n gl gu g
  exact ⟨hres, hid⟩

/-- **No-nonradiative specialization.**  With `k_nr = 0`, the bridge reduces to
`k_D = k_r`, the SB observed and radiative lifetimes coincide
(`SB.observedLifetime_eq_radiativeLifetime_iff`), the FRET efficiency agrees
with the card law, and it sums with the residual donor fluorescence yield to
one.

**无非辐射特化。** 当 `k_nr = 0` 时，桥简化为 `k_D = k_r`，SB 实测寿命与辐射
寿命相等（`SB.observedLifetime_eq_radiativeLifetime_iff`），FRET 效率与理论卡
效率律一致，并与剩余供体荧光产率之和为 1。 -/
theorem result_zero_nonradiative {kr R0 R : ℝ}
    (hkr : 0 < kr) (hR0 : 0 < R0) (hR : 0 < R) :
    bridgePremise kr 0 kr ∧
    SB.observedLifetime kr 0 = SB.radiativeLifetime kr ∧
    Forster.rateEfficiency kr (Forster.transferRate kr R R0) =
      Forster.transferEfficiency R R0 ∧
    Forster.rateEfficiency kr (Forster.transferRate kr R R0) +
      SB.fluorescenceYield kr (Forster.transferRate kr R R0) = 1 := by
  have hb : bridgePremise kr 0 kr := by
    unfold bridgePremise
    ring
  have hlife : SB.observedLifetime kr 0 = SB.radiativeLifetime kr :=
    (SB.observedLifetime_eq_radiativeLifetime_iff hkr 0).mpr rfl
  have hE : Forster.rateEfficiency kr (Forster.transferRate kr R R0) =
      Forster.transferEfficiency R R0 :=
    Forster.rateEfficiency_forsterRate hkr hR hR0
  have hTpos : 0 < Forster.transferRate kr R R0 := by
    unfold Forster.transferRate
    exact mul_pos hkr (pow_pos (div_pos hR0 hR) 6)
  have hpart := fret_efficiency_add_yield_of_nonradiative_zero
    (kr := kr) (kT := Forster.transferRate kr R R0) hkr (by linarith)
  exact ⟨hb, hlife, hE, hpart⟩

end ChemRelation
