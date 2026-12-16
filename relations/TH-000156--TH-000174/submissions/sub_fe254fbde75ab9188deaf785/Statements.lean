/-
Relation statements for the CCR ↔ HEN study (TH-000156 vs TH-000174).

All statements are relative to the candidate space and the bridge premises
recorded in `report.json`.

* **S1 `heisenberg_positive`** — left theorem `CCR.heisenberg_of_ccr` in the form
  used below: under the state-level CCR `⟨[A,B]⟩ = iℏ` with `ℏ > 0`, both
  standard deviations are strictly positive and `σ_A σ_B ≥ ℏ/2`.
* **S2 `bohrPair_product` / `bohrPair_twice_heisenbergBound`** — the hydrogenic
  Bohr pair satisfies `a_μ · p_μ = ℏ = 2·(ℏ/2)`: its product is exactly twice the
  left theory's lower bound `CCR.heisenbergBound ℏ`.
* **S3 `groundLevel_eq_bohrMomentum`** — `E₁ = −Z² p_μ²/(2μ)`.
* **S4 `tradeoff_sub_groundLevel` / `groundLevel_le_tradeoff` /
  `tradeoff_eq_groundLevel_iff`** — exact square decomposition
  `tradeoff(r) − E₁ = ℏ²/(2μ)(1/r − Z/a_μ)²`, hence `E₁` is attained as the
  unique minimum of the trade-off with product `Δx·Δp = ℏ` at `r = a_μ/Z`.
* **S5 `sharpTradeoff_sub_four_groundLevel` / `four_groundLevel_le_sharp` /
  `sharpTradeoff_eq_four_groundLevel_iff`** — exact square decomposition of the
  Robertson-sharpened trade-off: `sharpTradeoff(r) − 4E₁ = ℏ²/(8μ)(1/r − 4Z/a_μ)²`,
  hence the sharp `ℏ/2` bound certifies only the floor `4E₁`, at `r = a_μ/(4Z)`.
* **S6 `uncertainty_energy_floor`** — the composed theorem: for any Hilbert-space
  state satisfying the left hypothesis, `σ_B²/(2μ) − Zk/σ_A ≥ 4E₁`.
* **S7 `floor_strictly_below`** — `4E₁ < E₁`: the certified floor is strictly
  below the exact hydrogenic ground level (factor-4 gap).
* **S8 dimension layer** — kernel `Dimension` arithmetic: the Bohr radius has
  dimension length, `bohrMomentum` has the left `CCR.momentumDim`, the Rydberg
  energy has the right `HEN.energyDimension`, and the pair product is an action
  by `CCR.length_add_momentumDim`.
* **S9 `witness`** — concrete non-vacuity witness at `mₑ = M = 1` (`μ = 1/2`),
  `Z = e = ε₀ = 1`, `ℏ = 2`: the same `ℏ = 2` at which the left two-level model
  saturates `σ_z σ_y = 1 = ℏ/2`.

本文件逐条给出并证明关系陈述，全部相对于 `report.json` 的候选空间与桥前提。核心：
右侧基态能级 `E₁` 恰是「Δx·Δp = ℏ」不确定性–Coulomb 权衡函数 `ℏ²/(2μr²) − Zk/r`
在 `r = a_μ/Z` 处的唯一最小值；左侧 `σ_x σ_p ≥ ℏ/2` 的锐界只保证 `ℏ²/(8μr²) − Zk/r`
的最小值 `4E₁`（严格低于 `E₁`）。
-/
import Definitions

namespace ChemRelation

noncomputable section

open scoped ComplexInnerProductSpace ComplexConjugate
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

/-! ### S1: the left Heisenberg inequality and positivity of the deviations -/

/-- **S1.**  If `A, B` are self-adjoint bounded operators on a complex Hilbert
space, `ψ` is a unit vector and the state-level CCR `⟨[A,B]⟩ = iℏ` holds with
`ℏ > 0`, then both standard deviations are strictly positive and
`σ_A σ_B ≥ ℏ/2` (left theorem `CCR.heisenberg_of_ccr`). -/
theorem heisenberg_positive {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ψ : H} (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪CCR.commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    0 < CCR.stdDev A ψ ∧ 0 < CCR.stdDev B ψ ∧
      hbar / 2 ≤ CCR.stdDev A ψ * CCR.stdDev B ψ := by
  have hmain : hbar / 2 ≤ CCR.stdDev A ψ * CCR.stdDev B ψ :=
    CCR.heisenberg_of_ccr hA hB hψ hpos.le hCCR
  have hA0 : 0 ≤ CCR.stdDev A ψ := CCR.stdDev_nonneg A ψ
  have hB0 : 0 ≤ CCR.stdDev B ψ := CCR.stdDev_nonneg B ψ
  have hApos : 0 < CCR.stdDev A ψ := by
    rcases lt_or_eq_of_le hA0 with h | h
    · exact h
    · exfalso
      rw [← h] at hmain
      simp at hmain
      linarith
  have hBpos : 0 < CCR.stdDev B ψ := by
    rcases lt_or_eq_of_le hB0 with h | h
    · exact h
    · exfalso
      rw [← h] at hmain
      simp at hmain
      linarith
  exact ⟨hApos, hBpos, hmain⟩

/-! ### S2: the Bohr pair product -/

/-- **S2.** `a_μ · p_μ = ℏ`. -/
theorem bohrProduct {mu e eps0 hbar : ℝ} (hmu : 0 < mu) (he : 0 < e)
    (heps : 0 < eps0) (hh : 0 < hbar) :
    HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar = hbar :=
  bohrPair_product hmu he heps hh

/-- **S2.** `a_μ · p_μ = 2·(ℏ/2) = 2·CCR.heisenbergBound ℏ`. -/
theorem bohrProductBound {mu e eps0 hbar : ℝ} (hmu : 0 < mu) (he : 0 < e)
    (heps : 0 < eps0) (hh : 0 < hbar) :
    HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar =
      2 * CCR.heisenbergBound hbar :=
  bohrPair_twice_heisenbergBound hmu he heps hh

/-! ### S3–S4: exact trade-off identities for `Δx·Δp = ℏ` -/

/-- **S3.** `E₁ = −Z² p_μ²/(2μ)`. -/
theorem groundLevel_bohrMomentum {mu me Z e eps0 hbar : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) :
    groundLevel mu me Z e eps0 hbar =
      -((Z * bohrMomentum mu e eps0 hbar) ^ 2) / (2 * mu) :=
  groundLevel_eq_bohrMomentum hmu hme he heps hh

/-- **S4.** Exact square decomposition of the `Δx·Δp = ℏ` trade-off. -/
theorem tradeoff_decomp {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) (hr : r ≠ 0) :
    tradeoff hbar mu Z e eps0 r - groundLevel mu me Z e eps0 hbar =
      hbar ^ 2 / (2 * mu) * (1 / r - Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 :=
  tradeoff_sub_groundLevel (Z := Z) hmu hme he heps hh hr

/-- **S4.** `E₁` is a lower bound of the trade-off for every `r > 0`. -/
theorem groundLevel_le_tradeoff {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) (hr : 0 < r) :
    groundLevel mu me Z e eps0 hbar ≤ tradeoff hbar mu Z e eps0 r := by
  have h := tradeoff_sub_groundLevel (Z := Z) hmu hme he heps hh hr.ne'
  have hsq : 0 ≤ hbar ^ 2 / (2 * mu) *
      (1 / r - Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 := by positivity
  linarith

/-- **S4.** `E₁` is attained at `r = a_μ/Z` and only there. -/
theorem tradeoff_eq_iff {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (hZ : Z ≠ 0) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar)
    (hr : 0 < r) :
    tradeoff hbar mu Z e eps0 r = groundLevel mu me Z e eps0 hbar ↔
      r = HEN.bohrRadius mu e eps0 hbar / Z := by
  have ha : 0 < HEN.bohrRadius mu e eps0 hbar := bohrRadius_pos hmu he heps hh
  have ha' : HEN.bohrRadius mu e eps0 hbar ≠ 0 := ha.ne'
  have hr' : r ≠ 0 := hr.ne'
  rw [← sub_eq_zero, tradeoff_sub_groundLevel (Z := Z) hmu hme he heps hh hr']
  constructor
  · intro h
    have hc : hbar ^ 2 / (2 * mu) ≠ 0 := by positivity
    have hsq : (1 / r - Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 hc
      · exact h2
    have hlin : 1 / r - Z / HEN.bohrRadius mu e eps0 hbar = 0 := sq_eq_zero_iff.mp hsq
    field_simp [ha', hr', hZ] at hlin
    field_simp [hZ]
    linarith
  · intro h
    rw [h]
    field_simp [ha', hZ] <;> ring

/-! ### S5: exact trade-off identities for the sharp `ℏ/2` bound -/

/-- **S5.** Exact square decomposition of the Robertson-sharpened trade-off. -/
theorem sharp_decomp {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) (hr : r ≠ 0) :
    sharpTradeoff hbar mu Z e eps0 r - 4 * groundLevel mu me Z e eps0 hbar =
      hbar ^ 2 / (8 * mu) * (1 / r - 4 * Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 :=
  sharpTradeoff_sub_four_groundLevel (Z := Z) hmu hme he heps hh hr

/-- **S5.** `4E₁` is a lower bound of the sharp trade-off for every `r > 0`. -/
theorem four_groundLevel_le_sharp {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) (hr : 0 < r) :
    4 * groundLevel mu me Z e eps0 hbar ≤ sharpTradeoff hbar mu Z e eps0 r := by
  have h := sharpTradeoff_sub_four_groundLevel (Z := Z) hmu hme he heps hh hr.ne'
  have hsq : 0 ≤ hbar ^ 2 / (8 * mu) *
      (1 / r - 4 * Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 := by positivity
  linarith

/-- **S5.** `4E₁` is attained at `r = a_μ/(4Z)` and only there. -/
theorem sharp_eq_iff {mu me Z e eps0 hbar r : ℝ} (hmu : 0 < mu)
    (hme : 0 < me) (hZ : Z ≠ 0) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar)
    (hr : 0 < r) :
    sharpTradeoff hbar mu Z e eps0 r = 4 * groundLevel mu me Z e eps0 hbar ↔
      r = HEN.bohrRadius mu e eps0 hbar / (4 * Z) := by
  have ha : 0 < HEN.bohrRadius mu e eps0 hbar := bohrRadius_pos hmu he heps hh
  have ha' : HEN.bohrRadius mu e eps0 hbar ≠ 0 := ha.ne'
  have hr' : r ≠ 0 := hr.ne'
  have h4Z : 4 * Z ≠ 0 := mul_ne_zero (by norm_num) hZ
  rw [← sub_eq_zero, sharpTradeoff_sub_four_groundLevel (Z := Z) hmu hme he heps hh hr']
  constructor
  · intro h
    have hc : hbar ^ 2 / (8 * mu) ≠ 0 := by positivity
    have hsq : (1 / r - 4 * Z / HEN.bohrRadius mu e eps0 hbar) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 hc
      · exact h2
    have hlin : 1 / r - 4 * Z / HEN.bohrRadius mu e eps0 hbar = 0 := sq_eq_zero_iff.mp hsq
    field_simp [ha', hr', h4Z] at hlin
    field_simp [h4Z]
    linarith
  · intro h
    rw [h]
    field_simp [ha', h4Z] <;> ring

/-! ### S6: the conditional composition with a Hilbert-space state -/

/-- **S6 (composed theorem).**  Let `A, B` be bounded self-adjoint operators on a
complex Hilbert space, `ψ` a unit vector satisfying the state-level CCR
`⟨[A,B]⟩ = iℏ` with `ℏ > 0`, and let `μ, mₑ, Z, e, ε₀` be hydrogenic data with
`μ, mₑ, e, ε₀ > 0`.  Then the uncertainty-certified energy estimate built from
the momentum variance `σ_B²/(2μ)` and the Coulomb potential at the position
spread `−Zk/σ_A` is bounded below by `4E₁`:

`σ_B²/(2μ) − Zk/σ_A ≥ 4·E₁`. -/
theorem uncertainty_energy_floor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {ψ : H} (hψ : ‖ψ‖ = 1) {hbar mu me Z e eps0 : ℝ} (hpos : 0 < hbar) (hmu : 0 < mu)
    (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0)
    (hCCR : ⟪CCR.commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    4 * groundLevel mu me Z e eps0 hbar ≤
      CCR.variance B ψ / (2 * mu) - Z * coulombK e eps0 / CCR.stdDev A ψ := by
  obtain ⟨hApos, hBpos, hbound⟩ := heisenberg_positive hA hB hψ hpos hCCR
  have hstep : hbar / (2 * CCR.stdDev A ψ) ≤ CCR.stdDev B ψ := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * CCR.stdDev A ψ)]
    nlinarith [hbound]
  have hsq : (hbar / (2 * CCR.stdDev A ψ)) ^ 2 ≤ (CCR.stdDev B ψ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hstep 2
  have hsq' : hbar ^ 2 / (4 * (CCR.stdDev A ψ) ^ 2) ≤ (CCR.stdDev B ψ) ^ 2 := by
    have heq : (hbar / (2 * CCR.stdDev A ψ)) ^ 2 =
        hbar ^ 2 / (4 * (CCR.stdDev A ψ) ^ 2) := by
      field_simp <;> ring
    rwa [heq] at hsq
  have hkin : hbar ^ 2 / (8 * mu * (CCR.stdDev A ψ) ^ 2) ≤
      CCR.variance B ψ / (2 * mu) := by
    have heq : hbar ^ 2 / (8 * mu * (CCR.stdDev A ψ) ^ 2) =
        (hbar ^ 2 / (4 * (CCR.stdDev A ψ) ^ 2)) / (2 * mu) := by
      field_simp <;> ring
    rw [heq, CCR.variance_eq_stdDev_sq]
    exact div_le_div_of_nonneg_right hsq' (by positivity)
  have hfloor : 4 * groundLevel mu me Z e eps0 hbar ≤
      sharpTradeoff hbar mu Z e eps0 (CCR.stdDev A ψ) :=
    four_groundLevel_le_sharp hmu hme he heps hpos hApos
  have hrew : sharpTradeoff hbar mu Z e eps0 (CCR.stdDev A ψ) =
      hbar ^ 2 / (8 * mu * (CCR.stdDev A ψ) ^ 2) -
        Z * coulombK e eps0 / CCR.stdDev A ψ := rfl
  rw [hrew] at hfloor
  linarith

/-! ### S7: the certified floor is strictly below the exact level -/

/-- **S7.**  `4E₁ < E₁`: the floor certified by the state-level CCR alone is
strictly weaker (more negative) than the exact hydrogenic ground level. -/
theorem floor_strictly_below {mu me Z e eps0 hbar : ℝ} (hmu : 0 < mu) (hme : 0 < me)
    (hZ : Z ≠ 0) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) :
    4 * groundLevel mu me Z e eps0 hbar < groundLevel mu me Z e eps0 hbar := by
  have hER : 0 < HEN.rydbergEnergy me e eps0 hbar :=
    HEN.rydberg_pos hme he.ne' heps hh.ne'
  have hneg : HEN.levelEnergy mu me Z (HEN.rydbergEnergy me e eps0 hbar) 1 < 0 :=
    HEN.levelEnergy_neg (n := 1) hmu hme hZ hER (by norm_num)
  unfold groundLevel
  linarith

/-! ### S9: concrete non-vacuity witness -/

/-- **S9.**  Concrete witness: `mₑ = M = 1` (so `μ = HEN.reducedMass 1 1 = 1/2`),
`Z = e = ε₀ = 1` and `ℏ = 2` — the same `ℏ = 2` at which the left two-level model
(`CCR.zOp`, `CCR.yOp`, `CCR.psi`) saturates `σ_z σ_y = 1 = ℏ/2`. -/
theorem witness :
    HEN.reducedMass 1 1 = 1 / 2 ∧
    HEN.bohrRadius (1 / 2) 1 1 2 = 32 * Real.pi ∧
    bohrMomentum (1 / 2) 1 1 2 = 1 / (16 * Real.pi) ∧
    HEN.bohrRadius (1 / 2) 1 1 2 * bohrMomentum (1 / 2) 1 1 2 = 2 ∧
    HEN.rydbergEnergy 1 1 1 2 = 1 / (128 * Real.pi ^ 2) ∧
    groundLevel (1 / 2) 1 1 1 1 2 = -(1 / (256 * Real.pi ^ 2)) ∧
    tradeoff 2 (1 / 2) 1 1 1 (32 * Real.pi) = -(1 / (256 * Real.pi ^ 2)) ∧
    sharpTradeoff 2 (1 / 2) 1 1 1 (8 * Real.pi) = -(1 / (64 * Real.pi ^ 2)) ∧
    4 * groundLevel (1 / 2) 1 1 1 1 2 < groundLevel (1 / 2) 1 1 1 1 2 ∧
    CCR.stdDev CCR.zOp CCR.psi = 1 ∧
    CCR.stdDev CCR.yOp CCR.psi = 1 ∧
    CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi = CCR.heisenbergBound 2 ∧
    CCR.heisenbergBound 2 = 1 ∧
    (0 < (2 : ℝ) ∧
      ⟪CCR.commutator CCR.zOp CCR.yOp CCR.psi, CCR.psi⟫ = ((2 : ℝ) : ℂ) * Complex.I) := by
  have hred : HEN.reducedMass 1 1 = 1 / 2 := by
    unfold HEN.reducedMass
    norm_num
  have hbohr : HEN.bohrRadius (1 / 2) 1 1 2 = 32 * Real.pi := by
    unfold HEN.bohrRadius
    field_simp [Real.pi_ne_zero] <;> ring
  have hmom : bohrMomentum (1 / 2) 1 1 2 = 1 / (16 * Real.pi) := by
    unfold bohrMomentum
    field_simp [Real.pi_ne_zero] <;> ring
  have hprod : HEN.bohrRadius (1 / 2) 1 1 2 * bohrMomentum (1 / 2) 1 1 2 = 2 := by
    rw [hbohr, hmom]
    field_simp [Real.pi_ne_zero] <;> ring
  have hryd : HEN.rydbergEnergy 1 1 1 2 = 1 / (128 * Real.pi ^ 2) := by
    unfold HEN.rydbergEnergy
    field_simp [Real.pi_ne_zero] <;> ring
  have hground : groundLevel (1 / 2) 1 1 1 1 2 = -(1 / (256 * Real.pi ^ 2)) := by
    unfold groundLevel HEN.levelEnergy HEN.rydbergEnergy
    field_simp [Real.pi_ne_zero] <;> ring
  have htrade : tradeoff 2 (1 / 2) 1 1 1 (32 * Real.pi) =
      -(1 / (256 * Real.pi ^ 2)) := by
    unfold tradeoff coulombK
    field_simp [Real.pi_ne_zero] <;> ring
  have hsharp : sharpTradeoff 2 (1 / 2) 1 1 1 (8 * Real.pi) =
      -(1 / (64 * Real.pi ^ 2)) := by
    unfold sharpTradeoff coulombK
    field_simp [Real.pi_ne_zero] <;> ring
  have hgap : 4 * groundLevel (1 / 2) 1 1 1 1 2 < groundLevel (1 / 2) 1 1 1 1 2 :=
    floor_strictly_below (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hz : CCR.stdDev CCR.zOp CCR.psi = 1 := CCR.stdDev_zOp
  have hy : CCR.stdDev CCR.yOp CCR.psi = 1 := CCR.stdDev_yOp
  have hsharp2 : CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi =
      CCR.heisenbergBound 2 := by
    rw [hz, hy]
    unfold CCR.heisenbergBound
    norm_num
  have hbound : CCR.heisenbergBound 2 = 1 := by
    unfold CCR.heisenbergBound
    norm_num
  exact ⟨hred, hbohr, hmom, hprod, hryd, hground, htrade, hsharp, hgap, hz, hy,
    hsharp2, hbound, CCR.ccr_hypothesis_satisfiable⟩

/-! ### The relation result -/

/-- The full relation content of this study, as a proposition.

The left interface supplies the Heisenberg–Robertson inequality
(`CCR.heisenberg_of_ccr`), the Heisenberg lower bound `CCR.heisenbergBound` and
the dimension theorem `CCR.length_add_momentumDim`; the right interface supplies
the hydrogenic scales `HEN.bohrRadius`, `HEN.rydbergEnergy`, `HEN.levelEnergy`
and `HEN.energyDimension`. -/
structure Claim : Prop where
  /-- **S1.** Left Heisenberg inequality and positivity of both deviations. -/
  heisenberg_positive :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {A B : H →L[ℂ] H} {ψ : H} {hbar : ℝ},
      IsSelfAdjoint A → IsSelfAdjoint B → ‖ψ‖ = 1 → 0 < hbar →
      ⟪CCR.commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I →
      0 < CCR.stdDev A ψ ∧ 0 < CCR.stdDev B ψ ∧
        hbar / 2 ≤ CCR.stdDev A ψ * CCR.stdDev B ψ
  /-- **S2.** `a_μ · p_μ = ℏ`. -/
  bohr_product :
    ∀ {mu e eps0 hbar : ℝ}, 0 < mu → 0 < e → 0 < eps0 → 0 < hbar →
      HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar = hbar
  /-- **S2.** `a_μ · p_μ = 2·CCR.heisenbergBound ℏ`. -/
  bohr_product_bound :
    ∀ {mu e eps0 hbar : ℝ}, 0 < mu → 0 < e → 0 < eps0 → 0 < hbar →
      HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar =
        2 * CCR.heisenbergBound hbar
  /-- **S3.** `E₁ = −Z² p_μ²/(2μ)`. -/
  groundLevel_bohrMomentum :
    ∀ {mu me Z e eps0 hbar : ℝ}, 0 < mu → 0 < me → 0 < e → 0 < eps0 → 0 < hbar →
      groundLevel mu me Z e eps0 hbar =
        -((Z * bohrMomentum mu e eps0 hbar) ^ 2) / (2 * mu)
  /-- **S4.** Square decomposition of the `Δx·Δp = ℏ` trade-off. -/
  tradeoff_decomposition :
    ∀ {mu me Z e eps0 hbar r : ℝ}, 0 < mu → 0 < me → 0 < e → 0 < eps0 → 0 < hbar →
      r ≠ 0 →
      tradeoff hbar mu Z e eps0 r - groundLevel mu me Z e eps0 hbar =
        hbar ^ 2 / (2 * mu) * (1 / r - Z / HEN.bohrRadius mu e eps0 hbar) ^ 2
  /-- **S4.** `E₁ ≤ tradeoff r` for every `r > 0`. -/
  groundLevel_le_tradeoff :
    ∀ {mu me Z e eps0 hbar r : ℝ}, 0 < mu → 0 < me → 0 < e → 0 < eps0 → 0 < hbar →
      0 < r → groundLevel mu me Z e eps0 hbar ≤ tradeoff hbar mu Z e eps0 r
  /-- **S4.** Equality holds exactly at `r = a_μ/Z`. -/
  tradeoff_eq_iff :
    ∀ {mu me Z e eps0 hbar r : ℝ}, 0 < mu → 0 < me → Z ≠ 0 → 0 < e → 0 < eps0 →
      0 < hbar → 0 < r →
      (tradeoff hbar mu Z e eps0 r = groundLevel mu me Z e eps0 hbar ↔
        r = HEN.bohrRadius mu e eps0 hbar / Z)
  /-- **S5.** Square decomposition of the sharp `ℏ/2` trade-off. -/
  sharp_decomposition :
    ∀ {mu me Z e eps0 hbar r : ℝ}, 0 < mu → 0 < me → 0 < e → 0 < eps0 → 0 < hbar →
      r ≠ 0 →
      sharpTradeoff hbar mu Z e eps0 r - 4 * groundLevel mu me Z e eps0 hbar =
        hbar ^ 2 / (8 * mu) * (1 / r - 4 * Z / HEN.bohrRadius mu e eps0 hbar) ^ 2
  /-- **S5.** `4E₁ ≤ sharpTradeoff r` for every `r > 0`. -/
  four_groundLevel_le_sharp :
    ∀ {mu me Z e eps0 hbar r : ℝ}, 0 < mu → 0 < me → 0 < e → 0 < eps0 → 0 < hbar →
      0 < r → 4 * groundLevel mu me Z e eps0 hbar ≤ sharpTradeoff hbar mu Z e eps0 r
  /-- **S5.** Equality holds exactly at `r = a_μ/(4Z)`. -/
  sharp_eq_iff :
    ∀ {mu me Z e eps0 hbar r : ℝ}, 0 < mu → 0 < me → Z ≠ 0 → 0 < e → 0 < eps0 →
      0 < hbar → 0 < r →
      (sharpTradeoff hbar mu Z e eps0 r = 4 * groundLevel mu me Z e eps0 hbar ↔
        r = HEN.bohrRadius mu e eps0 hbar / (4 * Z))
  /-- **S6.** Composed uncertainty–energy floor for a Hilbert-space state. -/
  uncertainty_energy_floor :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {A B : H →L[ℂ] H} {ψ : H} {hbar mu me Z e eps0 : ℝ},
      IsSelfAdjoint A → IsSelfAdjoint B → ‖ψ‖ = 1 → 0 < hbar → 0 < mu → 0 < me →
      0 < e → 0 < eps0 →
      ⟪CCR.commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I →
      4 * groundLevel mu me Z e eps0 hbar ≤
        CCR.variance B ψ / (2 * mu) - Z * coulombK e eps0 / CCR.stdDev A ψ
  /-- **S7.** The certified floor is strictly below the exact level. -/
  floor_strictly_below :
    ∀ {mu me Z e eps0 hbar : ℝ}, 0 < mu → 0 < me → Z ≠ 0 → 0 < e → 0 < eps0 →
      0 < hbar → 4 * groundLevel mu me Z e eps0 hbar < groundLevel mu me Z e eps0 hbar
  /-- **S8.** Dimension of the Bohr radius is length. -/
  bohrRadius_dim :
    eps0Dim + Dimension.action + Dimension.action - Dimension.mass -
      Dimension.charge - Dimension.charge = Dimension.length
  /-- **S8.** Dimension of `bohrMomentum` is the left `CCR.momentumDim`. -/
  bohrMomentum_dim :
    Dimension.mass + Dimension.charge + Dimension.charge - eps0Dim -
      Dimension.action = CCR.momentumDim
  /-- **S8.** Dimension of the Rydberg energy is the right `HEN.energyDimension`. -/
  rydberg_dim :
    Dimension.mass + Dimension.charge + Dimension.charge + Dimension.charge +
      Dimension.charge - (eps0Dim + eps0Dim) -
      (Dimension.action + Dimension.action) = HEN.energyDimension
  /-- **S8.** The Bohr pair product has the action dimension (left theorem). -/
  bohrPair_dim : Dimension.length + CCR.momentumDim = Dimension.action
  /-- **S9.** Witness: `HEN.reducedMass 1 1 = 1/2`. -/
  witness_reducedMass : HEN.reducedMass 1 1 = 1 / 2
  /-- **S9.** Witness: `a_μ = 32π` at `μ = 1/2, ℏ = 2`. -/
  witness_bohrRadius : HEN.bohrRadius (1 / 2) 1 1 2 = 32 * Real.pi
  /-- **S9.** Witness: `p_μ = 1/(16π)`. -/
  witness_bohrMomentum : bohrMomentum (1 / 2) 1 1 2 = 1 / (16 * Real.pi)
  /-- **S9.** Witness: `a_μ p_μ = 2 = ℏ`. -/
  witness_product : HEN.bohrRadius (1 / 2) 1 1 2 * bohrMomentum (1 / 2) 1 1 2 = 2
  /-- **S9.** Witness: `E_R = 1/(128π²)`. -/
  witness_rydberg : HEN.rydbergEnergy 1 1 1 2 = 1 / (128 * Real.pi ^ 2)
  /-- **S9.** Witness: `E₁ = −1/(256π²)`. -/
  witness_groundLevel : groundLevel (1 / 2) 1 1 1 1 2 = -(1 / (256 * Real.pi ^ 2))
  /-- **S9.** Witness: `tradeoff(32π) = E₁`. -/
  witness_tradeoff :
    tradeoff 2 (1 / 2) 1 1 1 (32 * Real.pi) = -(1 / (256 * Real.pi ^ 2))
  /-- **S9.** Witness: `sharpTradeoff(8π) = 4E₁`. -/
  witness_sharp :
    sharpTradeoff 2 (1 / 2) 1 1 1 (8 * Real.pi) = -(1 / (64 * Real.pi ^ 2))
  /-- **S9.** Witness: `4E₁ < E₁`. -/
  witness_strict_gap :
    4 * groundLevel (1 / 2) 1 1 1 1 2 < groundLevel (1 / 2) 1 1 1 1 2
  /-- **S9.** Witness: `CCR.heisenbergBound 2 = 1`. -/
  witness_left_bound : CCR.heisenbergBound 2 = 1
  /-- **S9.** Witness: `σ_z = 1` in the left two-level model. -/
  witness_left_stdDev_z : CCR.stdDev CCR.zOp CCR.psi = 1
  /-- **S9.** Witness: `σ_y = 1` in the left two-level model. -/
  witness_left_stdDev_y : CCR.stdDev CCR.yOp CCR.psi = 1
  /-- **S9.** Witness: `σ_z σ_y = CCR.heisenbergBound 2` (saturation). -/
  witness_left_sharp :
    CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi = CCR.heisenbergBound 2
  /-- **S9.** Witness: the left CCR hypothesis is satisfiable at `ℏ = 2`. -/
  witness_left_ccr :
    0 < (2 : ℝ) ∧
      ⟪CCR.commutator CCR.zOp CCR.yOp CCR.psi, CCR.psi⟫ = ((2 : ℝ) : ℂ) * Complex.I

/-- **Main declaration.** The relation between TH-000156 (CCR and Heisenberg
uncertainty) and TH-000174 (hydrogenic Coulomb spectrum): a conditional
composition in which the hydrogenic ground level `E₁` is identified with the
minimum of the uncertainty–Coulomb trade-off at product `Δx·Δp = ℏ`, while the
left theory's sharp `σ_x σ_p ≥ ℏ/2` certifies only the floor `4E₁ < E₁`. -/
theorem Result : Claim := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := witness
  exact
    { heisenberg_positive := fun hA hB hψ hpos hCCR =>
        heisenberg_positive hA hB hψ hpos hCCR
      bohr_product := fun hmu he heps hh => bohrProduct hmu he heps hh
      bohr_product_bound := fun hmu he heps hh => bohrProductBound hmu he heps hh
      groundLevel_bohrMomentum := fun hmu hme he heps hh =>
        groundLevel_bohrMomentum hmu hme he heps hh
      tradeoff_decomposition := fun hmu hme he heps hh hr =>
        tradeoff_decomp hmu hme he heps hh hr
      groundLevel_le_tradeoff := fun hmu hme he heps hh hr =>
        groundLevel_le_tradeoff hmu hme he heps hh hr
      tradeoff_eq_iff := fun hmu hme hZ he heps hh hr =>
        tradeoff_eq_iff hmu hme hZ he heps hh hr
      sharp_decomposition := fun hmu hme he heps hh hr =>
        sharp_decomp hmu hme he heps hh hr
      four_groundLevel_le_sharp := fun hmu hme he heps hh hr =>
        four_groundLevel_le_sharp hmu hme he heps hh hr
      sharp_eq_iff := fun hmu hme hZ he heps hh hr =>
        sharp_eq_iff hmu hme hZ he heps hh hr
      uncertainty_energy_floor := fun hA hB hψ hpos hmu hme he heps hCCR =>
        uncertainty_energy_floor hA hB hψ hpos hmu hme he heps hCCR
      floor_strictly_below := fun hmu hme hZ he heps hh =>
        floor_strictly_below hmu hme hZ he heps hh
      bohrRadius_dim := bohrRadius_dim
      bohrMomentum_dim := bohrMomentum_dim
      rydberg_dim := rydberg_dim
      bohrPair_dim := bohrPair_dim
      witness_reducedMass := h1
      witness_bohrRadius := h2
      witness_bohrMomentum := h3
      witness_product := h4
      witness_rydberg := h5
      witness_groundLevel := h6
      witness_tradeoff := h7
      witness_sharp := h8
      witness_strict_gap := h9
      witness_left_stdDev_z := h10
      witness_left_stdDev_y := h11
      witness_left_sharp := h12
      witness_left_bound := h13
      witness_left_ccr := h14 }

end

end ChemRelation
