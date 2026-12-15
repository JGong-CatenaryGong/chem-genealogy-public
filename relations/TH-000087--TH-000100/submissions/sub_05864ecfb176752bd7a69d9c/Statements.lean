/-
  Relation statements for TH-000087 (FCPOIS) ↔ TH-000100 (SB).

  All statements are relative to the candidate space and to the bridge premise
  `ChemRelation.FCBandBridge` recorded in `report.json`.

  * **S1 `fcShape_uniform_eq_constMomentShape`** — the right theory's shape `SB.constMomentShape`
    (`F ∝ ν̃³`) is the `w ≡ 1` instance of the Franck–Condon-weighted shape `fcShape`; i.e. it
    silently assumes a *uniform* vibronic envelope.
  * **S2 `avgInvCube_fcShape`** — the card's inverse-cube average in closed form for a band whose
    weights are `w`: `⟨ν̃⁻³⟩_Av = (∑ w)/(∑ w ν̃³)`.
  * **S3 `fcBandRate_eq_sum_lineRates`** — **main relation.**  With the same weights `w` in the
    emission shape and in the band integral, the right theory's band formula reproduces the sum of
    the single-line Einstein rates, for *every* weight vector: the Franck–Condon envelope cancels
    between the numerator and the denominator of the spectral average.  This is the composition of
    the two theories: neither side alone states it (the right theory proves it only for `w ≡ const`,
    the left theory has no rates).
  * **S4 `fcBandRate_zero_displacement`** — **regime limit.**  At `S = 0` the Poisson envelope is a
    delta at `v = 0`; the composed band rate collapses to the right theory's single-line rate.
  * **S5 `fcBand_centroid` / `fcBand_variance`** — the band's wavenumber centroid and width in terms
    of the Huang–Rhys factor: `⟨ν̃⟩ = ν̃₀₀ - S ω̃`, `Var = S ω̃²`.  These are exactly the inputs the
    right theory's `⟨ν̃_f⁻³⟩_Av` needs but does not determine.
  * **S6 `demo_constMoment_lt`** — **exclusion point / distinguishability.**  If the right theory's
    uniform shape is combined with a genuinely Franck–Condon-weighted band integral, the band
    formula under-counts the summed line rates; the two predictions are separated by a concrete
    rational gap on the demo band.  Hence `w ≡ 1` is a substantive restriction, not a convention.
  * **S7 witness** — the identity of S3 evaluated on the demo band at `S = 2`
    (`w = (1/3, 2/3)`, `ν̃ = (20000, 25000) cm⁻¹`), plus the concrete bridge premise `demoBridge`.

  `ChemRelation.Result` assembles S1–S7.

  本文件给出 TH-000087 与 TH-000100 之间关系研究的逐条陈述与证明，全部相对于候选空间与桥前提
  `ChemRelation.FCBandBridge`。核心结论：把左理论的 Franck–Condon 权重同时放进右理论的发射谱形与
  带积分后，右理论的带速率公式精确等于单线速率之和（S3）；`S = 0` 时退化为单线（S4）；而右理论
  原有的均匀谱形与 FC 加权的带积分组合会系统性低估（S6），故 `w ≡ 1` 是实质性限制。
-/
import Definitions

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ## Basic shape lemmas -/

/-- The cube-weighted total of the uniform envelope is the right theory's `∑_j ν̃_j³`. -/
theorem fcCubeTotal_uniform {N : ℕ} (nu : Fin N → ℝ) :
    fcCubeTotal nu (fun _ => 1) = ∑ j, (nu j) ^ 3 := by
  unfold fcCubeTotal
  simp

/-- **S1.**  The right theory's `SB.constMomentShape` is the uniform-envelope instance of the
Franck–Condon-weighted shape: `fcShape nu (fun _ => 1) = SB.constMomentShape nu`.  Hence
`SB.constMomentShape` is the shape of a band *without* a Franck–Condon envelope.

**S1。** 右理论的 `SB.constMomentShape` 是 FC 加权谱形在权重全等时的特例：
`fcShape nu (fun _ => 1) = SB.constMomentShape nu`。 -/
theorem fcShape_uniform_eq_constMomentShape {N : ℕ} (nu : Fin N → ℝ) :
    fcShape nu (fun _ => 1) = SB.constMomentShape nu := by
  funext i
  unfold fcShape fcCubeTotal SB.constMomentShape
  simp

/-- The numerator of the spectral average of `fcShape`: `∑_i F_i ν̃_i⁻³ = (∑_i w_i)/(∑_j w_j ν̃_j³)`. -/
theorem sum_fcShape_div_cube {N : ℕ} (nu w : Fin N → ℝ) (hnu : ∀ i, 0 < nu i) :
    (∑ i, fcShape nu w i / (nu i) ^ 3) = (∑ i, w i) / fcCubeTotal nu w := by
  have hterm : ∀ i : Fin N, fcShape nu w i / (nu i) ^ 3 = w i / fcCubeTotal nu w := by
    intro i
    unfold fcShape
    rw [div_div]
    exact mul_div_mul_right (w i) (fcCubeTotal nu w) (pow_ne_zero 3 (ne_of_gt (hnu i)))
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_div]

/-- The shape `fcShape nu w` is normalized to one whenever its cube-weighted total is nonzero. -/
theorem sum_fcShape {N : ℕ} (nu w : Fin N → ℝ) (hT : fcCubeTotal nu w ≠ 0) :
    (∑ i, fcShape nu w i) = 1 := by
  have hterm : ∀ i : Fin N, fcShape nu w i = w i * nu i ^ 3 / fcCubeTotal nu w := fun _ => rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div]
  exact div_self hT

/-- **S2.**  The card's inverse-cube spectral average for a band with weights `w`, in closed form:
`⟨ν̃_f⁻³⟩_Av = (∑_i w_i)/(∑_i w_i ν̃_i³)`.  For the uniform envelope this is the right theory's
`N/∑_j ν̃_j³` (`SB.avgInvCube_constMomentShape`).

**S2。** 权重为 `w` 的带的反三次方谱平均闭式：`⟨ν̃_f⁻³⟩_Av = (∑ w)/(∑ w ν̃³)`。 -/
theorem avgInvCube_fcShape {N : ℕ} (nu w : Fin N → ℝ) (hnu : ∀ i, 0 < nu i) :
    SB.avgInvCube nu (fcShape nu w) = (∑ i, w i) / fcCubeTotal nu w := by
  unfold SB.avgInvCube
  rw [sum_fcShape_div_cube nu w hnu]
  by_cases hT : fcCubeTotal nu w = 0
  · simp [hT]
  · rw [sum_fcShape nu w hT, div_one]

/-- The band integral of the uniform-envelope band is the constant `g` on every line. -/
theorem fcBandEps_uniform {N : ℕ} (g : ℝ) : fcBandEps (N := N) g (fun _ => 1) = fun _ => g := by
  funext i
  simp [fcBandEps]

/-- The band integral of the Franck–Condon-weighted band: `∫ε dlnν̃ = ∑_i g w_i = g ∑_i w_i`. -/
theorem integratedAbsorption_fcBandEps {N : ℕ} (g : ℝ) (w : Fin N → ℝ) :
    SB.integratedAbsorption (fcBandEps g w) = g * ∑ i, w i := by
  unfold SB.integratedAbsorption fcBandEps
  rw [Finset.mul_sum]

/-! ## S3: the composed band identity -/

/-- **S3 (main relation).**  Let a band of `N` components have positive wavenumbers, nonzero total
weight `∑_i w_i ≠ 0` and nonzero cube-weighted total `∑_i w_i ν̃_i³ ≠ 0`.  If the *same* weights
`w` control both the emission shape (`fcShape nu w`) and the per-component band integral
(`fcBandEps g w`), then the right theory's band formula equals the sum of its single-line rates:

`k_r = κ n² ⟨ν̃_f⁻³⟩_Av⁻¹ (g_l/g_u) ∫ε dlnν̃ = ∑_i κ n² (g_l/g_u) g w_i ν̃_i³`.

The Franck–Condon envelope cancels between the numerator and the denominator of
`⟨ν̃_f⁻³⟩_Av`, so no condition on `w` is needed beyond making the two totals nonzero.  This is the
composition of the two theories: the left theory supplies `w` (and, for the full band, its
normalization), the right theory supplies the band formula; neither alone states the identity.

**S3（主关系）。** 若同一组权重 `w` 同时控制发射谱形与各分量的带积分，则右理论的带速率公式精确等于
其单线速率之和；Franck–Condon 包络在谱平均的分子分母间相消，故除两个总和不为零外不需要对 `w` 加
任何条件。 -/
theorem fcBandRate_eq_sum_lineRates {N : ℕ} (nu w : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    (hT : fcCubeTotal nu w ≠ 0) (hW : (∑ i, w i) ≠ 0) (kappa n gl gu g : ℝ) :
    fcBandRate kappa n gl gu g nu w = ∑ i, SB.lineRate kappa n gl gu (g * w i) (nu i) := by
  have havg : SB.avgInvCube nu (fcShape nu w) = (∑ i, w i) / fcCubeTotal nu w :=
    avgInvCube_fcShape nu w hnu
  have hint : SB.integratedAbsorption (fcBandEps g w) = g * ∑ i, w i :=
    integratedAbsorption_fcBandEps g w
  have hrhs : (∑ i, SB.lineRate kappa n gl gu (g * w i) (nu i)) =
      kappa * n ^ 2 * (gl / gu) * g * fcCubeTotal nu w := by
    unfold SB.lineRate fcCubeTotal
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold fcBandRate SB.bandRate SB.sbRate
  rw [havg, hint, hrhs, inv_div]
  field_simp
  all_goals ring

/-- **S3″ (the right theory's own band identity as the uniform-envelope case).**  Setting
`w ≡ 1` in S3 gives `fcShape nu (fun _ => 1) = SB.constMomentShape nu` and
`fcBandEps g (fun _ => 1) = fun _ => g`, i.e. exactly the right theory's
`SB.bandRate_eq_sum_lineRates_constFun`.  Hence S3 is a strict generalisation of the right
theory's band identity: the right theory proves it for a flat envelope only, the composition with
the left theory extends it to every Franck–Condon envelope.

**S3″（右理论自身带恒等式作为均匀包络特例）。** 在 S3 中取 `w ≡ 1` 即得 `SB.constMomentShape`
与常数带积分，正是右理论的 `SB.bandRate_eq_sum_lineRates_constFun`：S3 是它的严格推广。 -/
theorem sb_band_identity_is_uniform_case {N : ℕ} (hN : 0 < N) (nu : Fin N → ℝ)
    (hnu : ∀ i, 0 < nu i) (kappa n gl gu g : ℝ) :
    SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) =
      ∑ i, SB.lineRate kappa n gl gu g (nu i) := by
  have hT : fcCubeTotal nu (fun _ => (1 : ℝ)) ≠ 0 := by
    rw [fcCubeTotal_uniform]
    exact ne_of_gt (SB.sum_cube_pos hN hnu)
  have hW : (∑ i : Fin N, (1 : ℝ)) ≠ 0 := by
    simp [Finset.sum_const, Finset.card_univ, hN.ne']
  have h := fcBandRate_eq_sum_lineRates nu (fun _ => (1 : ℝ)) hnu hT hW kappa n gl gu g
  rw [fcBandRate, fcShape_uniform_eq_constMomentShape, fcBandEps_uniform] at h
  simpa using h

/-! ## The Franck–Condon weights of a finite band -/

/-- The finite total of the Poisson weights of a band is positive at a positive Huang–Rhys factor. -/
theorem poissonWeightSum_pos {N : ℕ} (hN : 0 < N) {S : ℝ} (hS : 0 < S) (v : Fin N → ℕ) :
    0 < poissonWeightSum S v := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  unfold poissonWeightSum
  exact Finset.sum_pos (fun j _ => FCPOIS.fcIntensity_pos S hS (v j)) Finset.univ_nonempty

/-- The normalised Franck–Condon weights of a finite band sum to one — the finite-band shadow of
the left theory's sum rule `FCPOIS.fcIntensity_tsum_sum`.

归一化 Franck–Condon 权重之和为一，即左理论求和定则的有限带版本。 -/
theorem fcBandWeight_sum_one {N : ℕ} (hN : 0 < N) {S : ℝ} (hS : 0 < S) (v : Fin N → ℕ) :
    (∑ i, fcBandWeight S v i) = 1 := by
  have hT : poissonWeightSum S v ≠ 0 := ne_of_gt (poissonWeightSum_pos hN hS v)
  have hsum : (∑ i, fcBandWeight S v i) = poissonWeightSum S v / poissonWeightSum S v := by
    unfold fcBandWeight poissonWeightSum
    rw [Finset.sum_div]
  rw [hsum, div_self hT]

/-- The normalised Franck–Condon weights are positive at a positive Huang–Rhys factor. -/
theorem fcBandWeight_pos {N : ℕ} (hN : 0 < N) {S : ℝ} (hS : 0 < S) (v : Fin N → ℕ) (i : Fin N) :
    0 < fcBandWeight S v i :=
  div_pos (FCPOIS.fcIntensity_pos S hS (v i)) (poissonWeightSum_pos hN hS v)

/-- Poisson intensities of the first two levels, `P_0 = e^{-S}`. -/
theorem fcIntensity_zero (S : ℝ) : FCPOIS.fcIntensity S 0 = Real.exp (-S) := by
  unfold FCPOIS.fcIntensity
  simp

/-- Poisson intensities of the first two levels, `P_1 = S e^{-S}`. -/
theorem fcIntensity_one (S : ℝ) : FCPOIS.fcIntensity S 1 = Real.exp (-S) * S := by
  unfold FCPOIS.fcIntensity
  simp

/-- The two-component band `v = (0,1)` carries the weights `(1/(1+S), S/(1+S))`: the truncated
Poisson distribution whose mean is the normalised Huang–Rhys factor `S/(1+S)`.

二分量的带 `v = (0,1)` 承载权重 `(1/(1+S), S/(1+S))`。 -/
theorem fcBandWeight_two_zero (S : ℝ) (hS : 1 + S ≠ 0) :
    fcBandWeight S ![0, 1] (0 : Fin 2) = 1 / (1 + S) := by
  have he : Real.exp (-S) ≠ 0 := Real.exp_ne_zero (-S)
  have h0 : (![0, 1] : Fin 2 → ℕ) 0 = 0 := by simp
  have h1 : (![0, 1] : Fin 2 → ℕ) 1 = 1 := by simp
  unfold fcBandWeight poissonWeightSum
  rw [Fin.sum_univ_two, h0, h1, fcIntensity_zero, fcIntensity_one]
  field_simp
  all_goals ring

/-- The second component of the same two-level band, `w_1 = S/(1+S)`. -/
theorem fcBandWeight_two_one (S : ℝ) (hS : 1 + S ≠ 0) :
    fcBandWeight S ![0, 1] (1 : Fin 2) = S / (1 + S) := by
  have he : Real.exp (-S) ≠ 0 := Real.exp_ne_zero (-S)
  have h0 : (![0, 1] : Fin 2 → ℕ) 0 = 0 := by simp
  have h1 : (![0, 1] : Fin 2 → ℕ) 1 = 1 := by simp
  unfold fcBandWeight poissonWeightSum
  rw [Fin.sum_univ_two, h0, h1, fcIntensity_zero, fcIntensity_one]
  field_simp
  all_goals ring

/-! ## S4: the zero-displacement regime limit -/

/-- At `S = 0` the Poisson envelope of the two-level band is the delta at `v = 0`: `w = (1,0)`. -/
theorem fcBandWeight_zero : fcBandWeight 0 ![0, 1] = ![1, 0] := by
  funext i
  fin_cases i <;>
    simp [fcBandWeight, poissonWeightSum, FCPOIS.fcIntensity, Fin.sum_univ_two]

/-- **S4 (regime limit).**  At zero displacement (`S = 0`) the Franck–Condon envelope collapses to
the single line `v = 0`, and the composed band rate collapses to the right theory's single-line
rate `SB.lineRate κ n (g_l/g_u) g ν̃₀₀³`.  The two theories therefore meet exactly at `S = 0`:
the right theory's band formula becomes the left theory's delta limit.

**S4（极限退化）。** `S = 0` 时 FC 包络退化为 `v = 0` 的单线，组合带速率退化为右理论的单线速率。 -/
theorem fcBandRate_zero_displacement {nu0 nu1 kappa n gl gu g : ℝ} (hnu0 : 0 < nu0)
    (hnu1 : 0 < nu1) :
    fcBandRate kappa n gl gu g (![nu0, nu1] : Fin 2 → ℝ) (fcBandWeight 0 ![0, 1]) =
      SB.lineRate kappa n gl gu g nu0 := by
  have hν0 : (![nu0, nu1] : Fin 2 → ℝ) 0 = nu0 := by simp
  have hν1 : (![nu0, nu1] : Fin 2 → ℝ) 1 = nu1 := by simp
  have hnu : ∀ i : Fin 2, 0 < (![nu0, nu1] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · simpa [hν0] using hnu0
    · simpa [hν1] using hnu1
  have hT : fcCubeTotal (![nu0, nu1] : Fin 2 → ℝ) (fcBandWeight 0 ![0, 1]) ≠ 0 := by
    rw [fcBandWeight_zero]
    simp [fcCubeTotal, Fin.sum_univ_two, ne_of_gt hnu0]
  have hW : (∑ i, fcBandWeight 0 ![0, 1] i) ≠ 0 := by
    rw [fcBandWeight_zero]
    norm_num [Fin.sum_univ_two]
  rw [fcBandRate_eq_sum_lineRates _ _ hnu hT hW, fcBandWeight_zero]
  rw [Fin.sum_univ_two, hν0, hν1]
  simp [SB.lineRate]
  try ring

/-! ## S5: band centroid and width from the Huang–Rhys factor -/

/-- **S5a.**  The mean wavenumber of the vibrational progression `ν̃_v = ν̃₀₀ - v ω̃` under the
Poisson envelope is shifted from the 0–0 line by the Huang–Rhys factor:
`∑_v ν̃_v P_v = ν̃₀₀ - S ω̃`.  This is the input the right theory's `⟨ν̃_f⁻³⟩_Av` needs and does
not determine.

**S5a。** 振动序列 `ν̃_v = ν̃₀₀ - v ω̃` 在 Poisson 包络下的平均波数相对 0–0 线移动 `S ω̃`。 -/
theorem fcBand_centroid (S nu00 omega : ℝ) :
    ∑' v : ℕ, fcLineWavenumber nu00 omega v * FCPOIS.fcIntensity S v = nu00 - S * omega := by
  have hA : HasSum (fun v : ℕ => nu00 * FCPOIS.fcIntensity S v) (nu00 * 1) :=
    (FCPOIS.hasSum_fcIntensity S).mul_left nu00
  have hB : HasSum (fun v : ℕ => omega * ((v : ℝ) * FCPOIS.fcIntensity S v)) (omega * S) :=
    (FCPOIS.hasSum_fcIntensity_mean S).mul_left omega
  have hsub : HasSum
      (fun v : ℕ =>
        nu00 * FCPOIS.fcIntensity S v - omega * ((v : ℝ) * FCPOIS.fcIntensity S v))
      (nu00 * 1 - omega * S) := hA.sub hB
  have hfun : (fun v : ℕ => fcLineWavenumber nu00 omega v * FCPOIS.fcIntensity S v) =
      fun v : ℕ =>
        nu00 * FCPOIS.fcIntensity S v - omega * ((v : ℝ) * FCPOIS.fcIntensity S v) := by
    funext v
    unfold fcLineWavenumber
    ring
  rw [hfun, hsub.tsum_eq]
  ring

/-- **S5b.**  The variance of the same progression is `S ω̃²`: the band width is fixed by the
Huang–Rhys factor and the vibrational spacing.

**S5b。** 同一序列的方差为 `S ω̃²`：谱带宽度由 Huang–Rhys 因子与振动间距确定。 -/
theorem fcBand_variance (S nu00 omega : ℝ) :
    ∑' v : ℕ,
        (fcLineWavenumber nu00 omega v - (nu00 - S * omega)) ^ 2 * FCPOIS.fcIntensity S v =
      omega ^ 2 * S := by
  have hfun : (fun v : ℕ =>
        (fcLineWavenumber nu00 omega v - (nu00 - S * omega)) ^ 2 * FCPOIS.fcIntensity S v) =
      fun v : ℕ => omega ^ 2 * (((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v) := by
    funext v
    unfold fcLineWavenumber
    ring
  rw [hfun, tsum_mul_left, FCPOIS.fcIntensity_tsum_variance]

/-! ## S6: exclusion point — the uniform shape is not the Franck–Condon shape -/

/-- The normalised Poisson weights of the demo band at `S = 2`: `(1/3, 2/3)`. -/
theorem demoWeights_eq : demoWeights = ![1 / 3, 2 / 3] := by
  funext i
  have h0 : fcBandWeight 2 ![0, 1] (0 : Fin 2) = 1 / 3 := by
    rw [fcBandWeight_two_zero 2 (by norm_num)]
    norm_num
  have h1 : fcBandWeight 2 ![0, 1] (1 : Fin 2) = 2 / 3 := by
    rw [fcBandWeight_two_one 2 (by norm_num)]
    norm_num
  fin_cases i
  · simp [demoWeights, h0]
  · simp [demoWeights, h1]

/-- The demo weights sum to one. -/
theorem demoWeights_sum : (∑ i, demoWeights i) = 1 := by
  rw [demoWeights_eq]
  norm_num [Fin.sum_univ_two]

/-- The cube-weighted total of the demo band: `∑ w_i ν̃_i³ = (20000³ + 2·25000³)/3`. -/
theorem demoWeights_cubeTotal :
    fcCubeTotal SB.demoNu demoWeights = ((20000 : ℝ) ^ 3 + 2 * (25000 : ℝ) ^ 3) / 3 := by
  rw [demoWeights_eq]
  unfold fcCubeTotal SB.demoNu
  norm_num [Fin.sum_univ_two]

/-- **S6 (exclusion point / distinguishability).**  Combining the right theory's *uniform*
emission shape `SB.constMomentShape` with a genuinely Franck–Condon-weighted band integral does
**not** reproduce the summed line rates: on the demo band the band formula returns
`(20000³ + 25000³)/2` while the line rates sum to `(20000³ + 2·25000³)/3`, so the band formula
under-counts.  The uniform shape therefore silently assumes a flat vibronic envelope; it is a
substantive restriction, not a convention, and the two theories are distinguishable there.

**S6（排除点／可区分性）。** 把右理论的均匀谱形 `SB.constMomentShape` 与真正 FC 加权的带积分组合，
**不能**复现单线速率之和：示例带上带公式给出 `(20000³+25000³)/2`，而单线速率之和为
`(20000³+2·25000³)/3`，带公式系统性低估。故均匀谱形隐含"振动包络平坦"的实质性假设。 -/
theorem demo_constMoment_lt :
    SB.bandRate 1 1 1 1 SB.demoNu (SB.constMomentShape SB.demoNu) (fcBandEps 1 demoWeights) <
      ∑ i, SB.lineRate 1 1 1 1 (demoWeights i) (SB.demoNu i) := by
  have hν : ∀ i, 0 < SB.demoNu i := SB.demoNu_pos
  have hN : 0 < (2 : ℕ) := by norm_num
  have havg : SB.avgInvCube SB.demoNu (SB.constMomentShape SB.demoNu) =
      2 / ∑ j, (SB.demoNu j) ^ 3 := SB.avgInvCube_constMomentShape hN SB.demoNu hν
  have hint : SB.integratedAbsorption (fcBandEps 1 demoWeights) = 1 := by
    rw [integratedAbsorption_fcBandEps, demoWeights_sum]
    ring
  have hrhs : (∑ i, SB.lineRate 1 1 1 1 (demoWeights i) (SB.demoNu i)) =
      fcCubeTotal SB.demoNu demoWeights := by
    unfold SB.lineRate fcCubeTotal
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold SB.bandRate SB.sbRate
  rw [havg, hint, hrhs, demoWeights_cubeTotal]
  have hS : (∑ j, (SB.demoNu j) ^ 3) = (20000 : ℝ) ^ 3 + (25000 : ℝ) ^ 3 := by
    unfold SB.demoNu
    norm_num [Fin.sum_univ_two]
  rw [hS, inv_div]
  norm_num

/-- **S6′.**  The Franck–Condon shape of the demo band differs from the right theory's uniform
shape at the level of the *definition*: with a non-flat envelope the emission shape is not
`∝ ν̃³`, so `SB.constMomentShape` cannot represent it.

**S6′。** 示例带的 FC 谱形与右理论的均匀谱形作为函数就不相等：非平坦包络下发射谱形不 `∝ ν̃³`。 -/
theorem demo_fcShape_ne_constMomentShape :
    fcShape SB.demoNu demoWeights ≠ SB.constMomentShape SB.demoNu := by
  intro h
  have h0 := congrFun h 0
  rw [demoWeights_eq] at h0
  unfold fcShape fcCubeTotal SB.constMomentShape SB.demoNu at h0
  norm_num [Fin.sum_univ_two] at h0

/-! ## S7: concrete witnesses -/

/-- **S7a.**  The composed band identity evaluated on the demo band at `S = 2`
(`w = (1/3, 2/3)`, `ν̃ = (20000, 25000) cm⁻¹`, `κ = n = g_l = g_u = g = 1`): both sides equal
`(20000³ + 2·25000³)/3 = 1.3083…×10¹³`.

**S7a。** 示例带（`S = 2`）上组合带恒等式的具体取值：两侧都等于 `(20000³+2·25000³)/3`。 -/
theorem demo_fcBandRate :
    fcBandRate 1 1 1 1 1 SB.demoNu demoWeights =
      ((20000 : ℝ) ^ 3 + 2 * (25000 : ℝ) ^ 3) / 3 := by
  have hν : ∀ i, 0 < SB.demoNu i := SB.demoNu_pos
  have hT : fcCubeTotal SB.demoNu demoWeights ≠ 0 := by
    rw [demoWeights_cubeTotal]
    norm_num
  have hW : (∑ i, demoWeights i) ≠ 0 := by
    rw [demoWeights_sum]
    norm_num
  rw [fcBandRate_eq_sum_lineRates _ _ hν hT hW, demoWeights_eq]
  rw [Fin.sum_univ_two]
  simp only [SB.lineRate, SB.demoNu]
  norm_num

/-- **S7b.**  The same identity, read as "band formula = sum of line rates" on the demo band. -/
theorem demo_band_eq_lineSum :
    fcBandRate 1 1 1 1 1 SB.demoNu demoWeights =
      ∑ i, SB.lineRate 1 1 1 1 (demoWeights i) (SB.demoNu i) := by
  have h := fcBandRate_eq_sum_lineRates (kappa := 1) (n := 1) (gl := 1) (gu := 1) (g := 1)
    SB.demoNu demoWeights SB.demoNu_pos
    (by rw [demoWeights_cubeTotal]; norm_num)
    (by rw [demoWeights_sum]; norm_num)
  simpa using h

/-! ## The relation result -/

/-- **The full relation content of this study.**

The right theory (`SB`) supplies the band formula `k_r = κ n²⟨ν̃⁻³⟩_Av⁻¹(g_l/g_u)∫ε dlnν̃` and the
single-line rate; the left theory (`FCPOIS`) supplies the Franck–Condon weights `P_v` of the
vibronic envelope, together with their sum rule, mean and variance.  Composing them under the
bridge premise `FCBandBridge` yields: the identity between the band formula and the summed line
rates for *arbitrary* Franck–Condon weights (S3), the zero-displacement regime limit (S4), the band
centroid and width in terms of `S` (S5), an exclusion point showing that the right theory's uniform
shape cannot be combined with a non-flat envelope (S6), and concrete witnesses on a two-line band
(S7).

**本关系研究的完整内容。** 右理论提供带速率公式与单线速率，左理论提供振动包络的 Franck–Condon 权重
及其求和定则、均值与方差；在桥前提 `FCBandBridge` 下组合得到：任意 FC 权重下"带公式 = 单线速率之和"
（S3）、零位移极限退化（S4）、以 `S` 表述的带质心与带宽（S5）、均匀谱形不能与非平坦包络组合的排除点
（S6），以及二线带上的具体见证（S7）。 -/
structure Claim : Prop where
  /-- **S1.** The right theory's shape is the uniform-envelope instance of the FC shape. -/
  sb_shape_is_uniform_fc : ∀ {N : ℕ} (nu : Fin N → ℝ),
    fcShape nu (fun _ => 1) = SB.constMomentShape nu
  /-- **S2.** Closed form of the card's inverse-cube average for arbitrary FC weights. -/
  avg_inv_cube_fc : ∀ {N : ℕ} (nu w : Fin N → ℝ), (∀ i, 0 < nu i) →
    SB.avgInvCube nu (fcShape nu w) = (∑ i, w i) / fcCubeTotal nu w
  /-- **S2′.** The FC shape is normalized whenever its cube total is nonzero. -/
  fc_shape_normalised : ∀ {N : ℕ} (nu w : Fin N → ℝ), fcCubeTotal nu w ≠ 0 →
    (∑ i, fcShape nu w i) = 1
  /-- **S3.** Main relation: band formula = summed line rates for arbitrary FC weights. -/
  band_eq_line_sum : ∀ {N : ℕ} (nu w : Fin N → ℝ), (∀ i, 0 < nu i) →
    fcCubeTotal nu w ≠ 0 → (∑ i, w i) ≠ 0 → ∀ (kappa n gl gu g : ℝ),
    fcBandRate kappa n gl gu g nu w = ∑ i, SB.lineRate kappa n gl gu (g * w i) (nu i)
  /-- **S3″.** The right theory's own band identity is the uniform-envelope case of S3. -/
  sb_identity_uniform_case : ∀ {N : ℕ}, 0 < N → ∀ (nu : Fin N → ℝ), (∀ i, 0 < nu i) →
    ∀ (kappa n gl gu g : ℝ),
    SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) (fun _ => g) =
      ∑ i, SB.lineRate kappa n gl gu g (nu i)
  /-- **S3′.** The normalized Poisson weights of a finite band sum to one (left sum rule). -/
  fc_weights_sum_one : ∀ {N : ℕ}, 0 < N → ∀ {S : ℝ}, 0 < S → ∀ (v : Fin N → ℕ),
    (∑ i, fcBandWeight S v i) = 1
  /-- **S4.** Zero-displacement regime limit: the band rate becomes the single-line rate. -/
  zero_displacement_limit : ∀ {nu0 nu1 kappa n gl gu g : ℝ}, 0 < nu0 → 0 < nu1 →
    fcBandRate kappa n gl gu g (![nu0, nu1] : Fin 2 → ℝ) (fcBandWeight 0 ![0, 1]) =
      SB.lineRate kappa n gl gu g nu0
  /-- **S5a.** Band centroid: `⟨ν̃⟩ = ν̃₀₀ - S ω̃`. -/
  band_centroid : ∀ (S nu00 omega : ℝ),
    ∑' v : ℕ, fcLineWavenumber nu00 omega v * FCPOIS.fcIntensity S v = nu00 - S * omega
  /-- **S5b.** Band variance: `Var = S ω̃²`. -/
  band_variance : ∀ (S nu00 omega : ℝ),
    ∑' v : ℕ,
        (fcLineWavenumber nu00 omega v - (nu00 - S * omega)) ^ 2 * FCPOIS.fcIntensity S v =
      omega ^ 2 * S
  /-- **S6.** Exclusion point: uniform shape + FC band integral under-counts the line rates. -/
  uniform_shape_underestimates :
    SB.bandRate 1 1 1 1 SB.demoNu (SB.constMomentShape SB.demoNu) (fcBandEps 1 demoWeights) <
      ∑ i, SB.lineRate 1 1 1 1 (demoWeights i) (SB.demoNu i)
  /-- **S6′.** The FC shape of the demo band is not the uniform shape. -/
  fc_shape_not_uniform : fcShape SB.demoNu demoWeights ≠ SB.constMomentShape SB.demoNu
  /-- **S7.** Concrete witness: the demo band's weights are `(1/3, 2/3)`. -/
  witness_weights : demoWeights = ![1 / 3, 2 / 3]
  /-- **S7.** Concrete witness: the composed rate takes the rational value `(20000³ + 2·25000³)/3`. -/
  witness_rate : fcBandRate 1 1 1 1 1 SB.demoNu demoWeights =
    ((20000 : ℝ) ^ 3 + 2 * (25000 : ℝ) ^ 3) / 3
  /-- **S7.** Concrete witness: the bridge premise is inhabited. -/
  witness_bridge : FCBandBridge 2 ![0, 1] SB.demoNu demoWeights 1

/-- **Main declaration.**  The relation between TH-000087 (Franck–Condon / Huang–Rhys Poisson) and
TH-000100 (Strickler–Berg): a conditional composition in which the left theory's Poisson
Franck–Condon weights populate the right theory's band, and the right theory's band formula then
reproduces the sum of its single-line rates exactly.

**主声明。** TH-000087 与 TH-000100 之间的关系：条件组合——左理论的 Poisson Franck–Condon 权重填充
右理论的带，右理论的带速率公式随即精确复现其单线速率之和。 -/
theorem Result : Claim where
  sb_shape_is_uniform_fc := fun nu => fcShape_uniform_eq_constMomentShape nu
  avg_inv_cube_fc := fun nu w hnu => avgInvCube_fcShape nu w hnu
  fc_shape_normalised := fun nu w hT => sum_fcShape nu w hT
  band_eq_line_sum := fun nu w hnu hT hW kappa n gl gu g =>
    fcBandRate_eq_sum_lineRates nu w hnu hT hW kappa n gl gu g
  sb_identity_uniform_case := fun hN nu hnu kappa n gl gu g =>
    sb_band_identity_is_uniform_case hN nu hnu kappa n gl gu g
  fc_weights_sum_one := fun hN _S hS v => fcBandWeight_sum_one hN hS v
  zero_displacement_limit := fun hnu0 hnu1 => fcBandRate_zero_displacement hnu0 hnu1
  band_centroid := fun S nu00 omega => fcBand_centroid S nu00 omega
  band_variance := fun S nu00 omega => fcBand_variance S nu00 omega
  uniform_shape_underestimates := demo_constMoment_lt
  fc_shape_not_uniform := demo_fcShape_ne_constMomentShape
  witness_weights := demoWeights_eq
  witness_rate := demo_fcBandRate
  witness_bridge := demoBridge

end

end ChemRelation