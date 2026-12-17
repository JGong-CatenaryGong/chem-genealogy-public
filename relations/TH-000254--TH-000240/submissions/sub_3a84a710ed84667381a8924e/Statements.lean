/-
  Primary statement, compatibility boundaries, and a non-empty numerical
  witness for the relation between TH-000254 (AIEMORPH) and TH-000240
  (FRENKEL2).

  TH-000254（AIEMORPH）与 TH-000240（FRENKEL2）关系的主声明、相容性边界与
  非空数值见证。
-/
import Proofs
import Mathlib.Tactic.NormNum

noncomputable section

namespace ChemRelation

/-- **Primary relation declaration.**  Under `bridgePremise`, the right
parallel bright channel has twice the monomer radiative rate, and the left
exact sign criterion consequently gives a strictly positive aggregation
response and discriminant for the decoded rate family.  The same right
selection theorem makes the parallel dark channel zero, so it is outside the
left strict-positive-rate interface.

**主关系声明。** 在 `bridgePremise` 下，右侧平行亮通道的辐射速率为单体两倍；
左侧精确符号判据因而给出解码速率族的严格正聚集响应与严格正判别式。同一右侧
选择定则使平行暗通道速率为零，故暗通道位于左侧严格正速率接口之外。 -/
theorem Result (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ)
    (hbridge : bridgePremise kappa mu n) : ResultStatement kappa mu n :=
  result kappa mu n hbridge

/-- Compatibility boundary at zero nonradiative rate: the response is zero,
not strictly positive. / 零非辐射速率处的相容性边界：响应为零而非严格为正。 -/
theorem zero_nonradiative_boundary (kappa : ℝ) (mu : FRENKEL2.Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < FRENKEL2.dipoleNormSq mu) :
    AIEMORPH.responseAt (parallelBrightKr kappa mu) (sharedKnr 0) () = 0 :=
  zero_shared_nonradiative kappa mu hkappa hmu

/-- Compatibility boundary for the ideal dark channel: its zero rate cannot be
used where the left interface requires strict radiative positivity.
/ 理想暗通道的相容性边界：其零速率不能用于左侧要求严格辐射正性的接口。 -/
theorem dark_state_boundary {M : Type*} (kr : M → AIEMORPH.Env → ℝ)
    (m : M) (kappa : ℝ) (mu : FRENKEL2.Dipole)
    (hkr : ∀ m s, 0 < kr m s)
    (hmap : kr m AIEMORPH.Env.agg =
      FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu)) : False :=
  dark_mapping_incompatible kr m kappa mu hkr hmap

namespace Witness

/-- Concrete non-empty bridge parameters: `kappa = 3`, the right unit dipole
`(1,0,0)`, and shared nonradiative rate `3`. / 具体非空桥参数：`kappa = 3`、
右侧单位偶极 `(1,0,0)` 与共享非辐射速率 `3`。 -/
theorem witness_bridge : bridgePremise 3 FRENKEL2.witnessDipole 3 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [FRENKEL2.witnessDipole_normSq]
  norm_num

/-- Non-empty concrete instance of the primary relation. / 主关系的非空具体实例。 -/
theorem witness_Result : ResultStatement 3 FRENKEL2.witnessDipole 3 :=
  Result 3 FRENKEL2.witnessDipole 3 witness_bridge

/-- Numerical response at the witness: monomer rate `3`, bright rate `6`, and
shared nonradiative rate `3` give `6/(6+3) - 3/(3+3) = 1/6`.
/ 见证处的数值响应：单体速率 `3`、亮通道速率 `6`、共享非辐射速率 `3`，故
`6/(6+3) - 3/(3+3) = 1/6`。 -/
theorem witness_response_value :
    AIEMORPH.responseAt (parallelBrightKr 3 FRENKEL2.witnessDipole)
      (sharedKnr 3) () = (1 : ℝ) / 6 := by
  rw [canonical_response_eq_doubled]
  have hm : FRENKEL2.monomerRate 3 FRENKEL2.witnessDipole = 3 :=
    FRENKEL2.witness_radiative_values.2.2
  rw [hm]
  norm_num [AIEMORPH.delta, AIEMORPH.phi]

/-- Explicit numerical non-vacuity: the right bright/dark rates are `6` and
`0`, the monomer rate is `3`, and the composed left response is strictly
positive with value `1/6`. / 显式数值非空性：右侧亮/暗速率为 `6` 与 `0`，
单体速率为 `3`，组合后的左侧响应严格为正且等于 `1/6`。 -/
theorem witness_values :
    FRENKEL2.radiativeRate 3
        (FRENKEL2.muPlus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 6 ∧
    FRENKEL2.radiativeRate 3
        (FRENKEL2.muMinus FRENKEL2.witnessDipole FRENKEL2.witnessDipole) = 0 ∧
    FRENKEL2.monomerRate 3 FRENKEL2.witnessDipole = 3 ∧
    AIEMORPH.responseAt (parallelBrightKr 3 FRENKEL2.witnessDipole)
      (sharedKnr 3) () = (1 : ℝ) / 6 ∧
    0 < AIEMORPH.responseAt (parallelBrightKr 3 FRENKEL2.witnessDipole)
      (sharedKnr 3) () := by
  refine ⟨FRENKEL2.witness_radiative_values.1,
    FRENKEL2.witness_radiative_values.2.1,
    FRENKEL2.witness_radiative_values.2.2, witness_response_value, ?_⟩
  rw [witness_response_value]
  norm_num

end Witness

end ChemRelation
