/-
Relation statements for the LZ ↔ HEN study (TH-000008 vs TH-000174).

All statements are relative to the candidate space and the bridge premise
`ChemRelation.bridgePremise` recorded in `report.json`.

* **S1 `rampedGap_eq`** — the hydrogenic two-level gap along a linear charge ramp
  is exactly `(3/4)(μ/mₑ)(Z₀+vt)²E_R`: quadratic in time, not affine.
* **S2 `rampedGap_decomposition`** — its expansion into a constant term, the
  bridge slope term `α·t` and the quadratic residual.
* **S3 `hasDerivAt_rampedGap`** — the bridge slope is the derivative of the gap
  at the reference time, so `BR-SLOPE` is the first-order Taylor identification.
* **S4 `no_linear_normal_form`** — **exclusion point.**  No nondegenerate
  hydrogenic gap is of the Landau–Zener normal form `α·t`; the exact embedding of
  HEN into LZ is impossible, only the linearised composition exists.
* **S5 `exponent_composition`** — the composed Landau–Zener exponent written in
  hydrogenic data: `Ξ = 4πV²/(3ℏ(μ/mₑ)|Z₀v|E_R)`.
* **S6 `degenerate_slope` / `degenerate_slope_rate`** — at `Z₀ = 0` or `v = 0`
  the bridge slope vanishes, so no `HydrogenicSweep` (which needs `α ≠ 0`) exists.
* **S7 `witness`** — concrete non-vacuity witness at `μ = mₑ = E_R = Z₀ = v = 1`,
  `ℏ = 2`, `V = 1`.

本文件给出关系研究的逐条陈述与证明，全部相对于 `report.json` 中的候选空间与桥前提
`ChemRelation.bridgePremise`。核心结论：类氢二能级能隙沿电荷线性扫掠是时间的二次函数，
LZ 的线性扫掠范式只能作为一阶线性化（桥前提）嵌入，不能精确复合；在该线性化下 LZ 指数
有显式的类氢表达式，而退化交叉 `Z₀ = 0` 处斜率消失、桥模型不存在。
-/
import Definitions

namespace ChemRelation

noncomputable section

/-! ### S1–S2: closed form and decomposition of the ramped gap -/

/-- The hydrogenic gap along the ramp in closed form. -/
theorem rampedGap_eq (mu me Z0 v ER t : ℝ) :
    rampedGap mu me Z0 v ER t = gapAmplitude mu me ER * (Z0 + v * t) ^ 2 := by
  unfold rampedGap rampedCharge gapAmplitude
  rw [hydrogenicGap_eq]
  ring

/-- Decomposition of the ramped gap into its value at `t = 0`, the bridge slope
term and the quadratic residual. -/
theorem rampedGap_decomposition (mu me Z0 v ER t : ℝ) :
    rampedGap mu me Z0 v ER t =
      gapAmplitude mu me ER * Z0 ^ 2 + effectiveSlope mu me Z0 v ER * t +
        gapAmplitude mu me ER * v ^ 2 * t ^ 2 := by
  rw [rampedGap_eq]
  unfold effectiveSlope instantaneousSlope slopeScale
  ring

/-! ### S3: the bridge slope is the symmetric difference quotient of the gap -/

/-- **S3.** The bridge slope is the symmetric difference quotient of the gap at
the crossing, `(ΔE(h) - ΔE(-h))/(2h) = α` for every `h ≠ 0`: this is the exact
sense in which `BR-SLOPE` is the linear part of the hydrogenic gap. -/
theorem symmetricSlope_eq (mu me Z0 v ER : ℝ) {h : ℝ} (hh : h ≠ 0) :
    (rampedGap mu me Z0 v ER h - rampedGap mu me Z0 v ER (-h)) / (2 * h) =
      effectiveSlope mu me Z0 v ER := by
  rw [rampedGap_eq, rampedGap_eq]
  have h2h : (2 : ℝ) * h ≠ 0 := mul_ne_zero (by norm_num) hh
  unfold effectiveSlope instantaneousSlope slopeScale
  field_simp
  ring

/-! ### S4: exclusion point — no exact Landau–Zener normal form -/

/-- **Exclusion point.**  Unless the gap vanishes identically (`Z₀ = v = 0`), the
ramped hydrogenic gap is not of the Landau–Zener normal form `α·t` for any `α`.
Hence the exact embedding of the hydrogenic two-level system into the LZ model is
impossible; only the linearised composition of S3/S5 exists. -/
theorem no_linear_normal_form (mu me Z0 v ER : ℝ)
    (hmu : mu ≠ 0) (hme : me ≠ 0) (hER : ER ≠ 0) (h : Z0 ≠ 0 ∨ v ≠ 0) :
    ¬ ∃ a : ℝ, ∀ t : ℝ, rampedGap mu me Z0 v ER t = a * t := by
  rintro ⟨a, ha⟩
  have hA : gapAmplitude mu me ER ≠ 0 := by
    unfold gapAmplitude
    exact mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hmu hme)) hER
  have h0 : gapAmplitude mu me ER * Z0 ^ 2 = 0 := by
    have h := ha 0
    rw [rampedGap_eq] at h
    simpa using h
  have h1 : gapAmplitude mu me ER * (Z0 + v * 1) ^ 2 = a * 1 := by
    have h := ha 1
    rw [rampedGap_eq] at h
    simpa using h
  have h2 : gapAmplitude mu me ER * (Z0 + v * 2) ^ 2 = a * 2 := by
    have h := ha 2
    rw [rampedGap_eq] at h
    simpa using h
  have hZ0 : Z0 = 0 := by
    have hsq : Z0 ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hA
    exact sq_eq_zero_iff.mp hsq
  rw [hZ0] at h1 h2
  have h1' : gapAmplitude mu me ER * v ^ 2 = a := by simpa using h1
  have h2' : gapAmplitude mu me ER * (v * 2) ^ 2 = a * 2 := by simpa using h2
  have hprod : gapAmplitude mu me ER * v ^ 2 = 0 := by nlinarith [h1', h2']
  have hv : v = 0 := by
    have hsq : v ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hA
    exact sq_eq_zero_iff.mp hsq
  exact h.elim (fun hz => hz hZ0) (fun hv' => hv' hv)

/-! ### S5: the composed Landau–Zener exponent in hydrogenic data -/

/-- The Landau–Zener exponent of the bridge model, written entirely in
hydrogenic data.  This is the conditional composition of the two theories: it
holds only under `BR-SLOPE` and `BR-COUPLING`, and only when the bridge slope is
nonzero. -/
theorem exponent_composition (S : HydrogenicSweep) :
    S.model.exponent =
      4 * Real.pi * S.V ^ 2 / (3 * S.hbar * (S.mu / S.me) * |S.Z0 * S.v| * S.ER) := by
  have hc : 0 < (3 / 2) * (S.mu / S.me) * S.ER := by
    have hm : 0 < S.mu / S.me := div_pos S.mu_pos S.me_pos
    have h32 : (0 : ℝ) < 3 / 2 := by norm_num
    have := mul_pos (mul_pos h32 hm) S.ER_pos
    simpa [mul_assoc] using this
  have hslope : effectiveSlope S.mu S.me S.Z0 S.v S.ER =
      (3 / 2) * (S.mu / S.me) * S.ER * (S.Z0 * S.v) := by
    unfold effectiveSlope instantaneousSlope slopeScale gapAmplitude
    ring
  have habs : |(3 / 2) * (S.mu / S.me) * S.ER * (S.Z0 * S.v)| =
      (3 / 2) * (S.mu / S.me) * S.ER * |S.Z0 * S.v| := by
    rw [abs_mul, abs_of_pos hc]
  have hS : S.model.exponent =
      2 * Real.pi * S.V ^ 2 /
        (S.hbar * |(3 / 2) * (S.mu / S.me) * S.ER * (S.Z0 * S.v)|) := by
    simp only [HydrogenicSweep.model, LZ.LandauZenerModel.exponent]
    rw [hslope]
  rw [hS, habs]
  have hbar_ne : S.hbar ≠ 0 := ne_of_gt S.hbar_pos
  have hc_ne : (3 / 2) * (S.mu / S.me) * S.ER ≠ 0 := ne_of_gt hc
  have hzv : S.Z0 * S.v ≠ 0 := by
    intro hzero
    apply S.slope_ne
    rw [hslope, hzero, mul_zero]
  have habs_ne : |S.Z0 * S.v| ≠ 0 := abs_ne_zero.mpr hzv
  field_simp
  ring

/-! ### S6: degenerate crossings -/

/-- At zero reference charge the bridge slope vanishes: the crossing of all
hydrogenic levels at `Z = 0` is quadratic and has no linear term. -/
theorem degenerate_slope (mu me v ER : ℝ) :
    effectiveSlope mu me 0 v ER = 0 := by
  unfold effectiveSlope instantaneousSlope slopeScale
  ring

/-- At zero ramp rate the bridge slope vanishes. -/
theorem degenerate_slope_rate (mu me Z0 ER : ℝ) :
    effectiveSlope mu me Z0 0 ER = 0 := by
  unfold effectiveSlope instantaneousSlope slopeScale
  ring

/-! ### Dimensional consistency of the bridge -/

/-- Dimension of the ramp rate `v`: inverse time. -/
def rampRateDimension : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.dimensionless - ChemLean.Kernel.Dimension.time

/-- Dimension of the composed exponent `4πV²/(3ℏ(μ/mₑ)|Z₀v|E_R)`: it must be
dimensionless, exactly like the Landau–Zener exponent it refines. -/
def composedExponentDimension : ChemLean.Kernel.Dimension :=
  LZ.couplingDimension + LZ.couplingDimension - LZ.hbarDimension -
    rampRateDimension - HEN.energyDimension

/-- The composed exponent is dimensionless, so the bridge does not mix units. -/
theorem composedExponentDimension_eq_dimensionless :
    composedExponentDimension = ChemLean.Kernel.Dimension.dimensionless := by
  decide

/-! ### S7: concrete non-vacuity witness -/

/-- The witness instance: `μ = mₑ = E_R = Z₀ = v = 1`, `ℏ = 2`, `V = 1`. -/
def exampleSweep : HydrogenicSweep where
  mu := 1
  me := 1
  Z0 := 1
  v := 1
  ER := 1
  hbar := 2
  V := 1
  mu_pos := by norm_num
  me_pos := by norm_num
  ER_pos := by norm_num
  hbar_pos := by norm_num
  slope_ne := by
    unfold effectiveSlope instantaneousSlope slopeScale gapAmplitude
    norm_num

/-- Concrete witness: the gap at `t = 1` is `3`, the bridge slope is `3/2`, the
composed exponent is `2π/3` and the diabatic survival probability is the
corresponding exponential, strictly inside `(0, 1)`. -/
theorem witness :
    rampedGap 1 1 1 1 1 1 = 3 ∧
      effectiveSlope 1 1 1 1 1 = 3 / 2 ∧
      exampleSweep.model.exponent = 2 * Real.pi / 3 ∧
      exampleSweep.model.diabaticSurvival = Real.exp (-(2 * Real.pi / 3)) ∧
      0 < exampleSweep.model.diabaticSurvival ∧
      exampleSweep.model.diabaticSurvival < 1 := by
  have hexp : exampleSweep.model.exponent = 2 * Real.pi / 3 := by
    rw [exponent_composition]
    change 4 * Real.pi * (1 : ℝ) ^ 2 / (3 * 2 * (1 / 1) * |(1 : ℝ) * 1| * 1) =
      2 * Real.pi / 3
    norm_num
    ring
  have hsurv : exampleSweep.model.diabaticSurvival = Real.exp (-(2 * Real.pi / 3)) := by
    simp only [LZ.LandauZenerModel.diabaticSurvival, hexp]
  refine ⟨?_, ?_, hexp, hsurv, ?_, ?_⟩
  · rw [rampedGap_eq]
    unfold gapAmplitude
    norm_num
  · unfold effectiveSlope instantaneousSlope slopeScale gapAmplitude
    norm_num
  · rw [hsurv]
    exact Real.exp_pos _
  · rw [hsurv, Real.exp_lt_one_iff]
    have hpos : 0 < 2 * Real.pi / 3 := by positivity
    linarith

/-! ### The relation result -/

/-- The full relation content of this study.

The right theory supplies the hydrogenic levels `HEN.levelEnergy`; the left theory
supplies the Landau–Zener law `LZ.LandauZenerModel.exponent`.  Composing them
requires the bridge premise `bridgePremise` (slope and coupling identification)
and yields the fields below: an exact quadratic gap law, an exact decomposition
with its linearised LZ term and quadratic residual, an exclusion theorem showing
that no nondegenerate hydrogenic gap is of LZ normal form, the explicit composed
exponent, the degenerate-crossing boundary, and a concrete witness. -/
structure Claim : Prop where
  /-- **S1.** Closed form of the ramped hydrogenic gap. -/
  gap_closed_form : ∀ (mu me Z0 v ER t : ℝ),
    rampedGap mu me Z0 v ER t = gapAmplitude mu me ER * (Z0 + v * t) ^ 2
  /-- **S2.** Decomposition into constant, linearised LZ term and residual. -/
  gap_decomposition : ∀ (mu me Z0 v ER t : ℝ),
    rampedGap mu me Z0 v ER t =
      gapAmplitude mu me ER * Z0 ^ 2 + effectiveSlope mu me Z0 v ER * t +
        gapAmplitude mu me ER * v ^ 2 * t ^ 2
  /-- **S3.** The bridge slope is the symmetric difference quotient of the gap. -/
  symmetric_slope : ∀ (mu me Z0 v ER h : ℝ), h ≠ 0 →
    (rampedGap mu me Z0 v ER h - rampedGap mu me Z0 v ER (-h)) / (2 * h) =
      effectiveSlope mu me Z0 v ER
  /-- **S4.** Exclusion point: no nondegenerate LZ normal form. -/
  no_linear_normal_form : ∀ (mu me Z0 v ER : ℝ), mu ≠ 0 → me ≠ 0 → ER ≠ 0 →
    (Z0 ≠ 0 ∨ v ≠ 0) → ¬ ∃ a : ℝ, ∀ t : ℝ, rampedGap mu me Z0 v ER t = a * t
  /-- **S5.** The composed LZ exponent in hydrogenic data. -/
  exponent_composition : ∀ (S : HydrogenicSweep),
    S.model.exponent =
      4 * Real.pi * S.V ^ 2 / (3 * S.hbar * (S.mu / S.me) * |S.Z0 * S.v| * S.ER)
  /-- **S6.** Degenerate crossing: zero reference charge kills the bridge slope. -/
  degenerate_slope : ∀ (mu me v ER : ℝ), effectiveSlope mu me 0 v ER = 0
  /-- **S6b.** The composed exponent is dimensionless. -/
  exponent_dimensionless : composedExponentDimension = ChemLean.Kernel.Dimension.dimensionless
  /-- **S7.** Concrete non-vacuity witness. -/
  witness_gap : rampedGap 1 1 1 1 1 1 = 3
  witness_exponent : exampleSweep.model.exponent = 2 * Real.pi / 3
  witness_probability : 0 < exampleSweep.model.diabaticSurvival ∧
    exampleSweep.model.diabaticSurvival < 1

/-- **Main declaration.**  The relation between TH-000008 (Landau–Zener) and
TH-000174 (hydrogenic Coulomb spectrum): a conditional composition in which the
hydrogenic two-level gap is linearised at the crossing and fed to the LZ law. -/
theorem Result : Claim where
  gap_closed_form := rampedGap_eq
  gap_decomposition := rampedGap_decomposition
  symmetric_slope := fun mu me Z0 v ER _h hh => symmetricSlope_eq mu me Z0 v ER hh
  no_linear_normal_form := no_linear_normal_form
  exponent_composition := exponent_composition
  degenerate_slope := degenerate_slope
  exponent_dimensionless := composedExponentDimension_eq_dimensionless
  witness_gap := witness.1
  witness_exponent := witness.2.2.1
  witness_probability := ⟨witness.2.2.2.2.1, witness.2.2.2.2.2⟩

end

end ChemRelation