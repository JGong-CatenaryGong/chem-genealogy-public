/-
  Proofs of the separating (negative) relation between TH-000101 and TH-000105.

  The key obstruction is the nonzero continuum asymptote of the Fano profile.
  The right artifact proves `FANO.profile D q ε → D^2` as `ε → ±∞`
  (`FANO.profile_tendsto_atTop` / `profile_tendsto_atBot`).  Any Kramers–Kronig
  component identified with `F_q` therefore cannot tend to zero along the real
  axis, contradicting the explicit decay field of `KKR.CausalAnalyticData`
  (and hence any relation that would use `KKR.kramers_kronig_of_causalDatum`).
  Independently, the Fano profile is not an odd function (its values at `±1`
  sum to `D^2 (q^2+1) > 0` when `D ≠ 0`), so it cannot be the absorption part
  of a conjugate-symmetric susceptibility (`KKR.OddAbsorption`).  Finally, if
  the whole real-frequency susceptibility is the real Fano profile
  (`χ'' = 0`), the bare even Kramers–Kronig relation forces `χ' = 0`, which
  contradicts the profile being nonzero somewhere.

  此处证明 TH-000101 与 TH-000105 之间的分离（否定）关系。关键障碍是 Fano 线型
  具有非零连续谱渐近值：右工件证明 `FANO.profile D q ε → D^2`（`ε → ±∞`）
  （`FANO.profile_tendsto_atTop` / `profile_tendsto_atBot`）。因此任何与 `F_q`
  识别的 Kramers–Kronig 分量都不可能沿实轴趋于零，这与 `KKR.CausalAnalyticData`
  的显式衰减字段矛盾（从而也与任何调用 `KKR.kramers_kronig_of_causalDatum` 的
  关系矛盾）。另外，Fano 线型不是奇函数（`D ≠ 0` 时 `±1` 处取值之和为
  `D^2 (q^2+1) > 0`），故不能作为共轭对称极化率的吸收部分（`KKR.OddAbsorption`）。
  最后，若复极化率在实频处的整体取值就是实 Fano 线型（`χ''=0`），裸偶部
  Kramers–Kronig 关系强制 `χ'=0`，与线型在某些频率非零矛盾。
-/
import Definitions

namespace ChemRelation

open Filter Topology

/-- The real axis maps to the filter `comap Complex.re atTop`, so the decay
condition of `KKR.DecaysAtInfinity` can be tested along real frequencies.

  实轴映入过滤器 `comap Complex.re atTop`，故可沿实频率检验
  `KKR.DecaysAtInfinity` 的衰减条件。 -/
theorem tendsto_ofReal_atTop_comap_re :
    Tendsto (fun ω : ℝ => (ω : ℂ)) atTop (comap Complex.re atTop) := by
  rw [tendsto_comap_iff]
  have hcomp : (Complex.re ∘ fun ω : ℝ => (ω : ℂ)) = id := by
    funext ω
    exact Complex.ofReal_re ω
  rw [hcomp]
  exact tendsto_id

/-- For any nonzero real rescaling `lam`, the rescaled Fano profile tends to `D^2`
along `ω → +∞`.  The sign of `lam` selects the `+∞` or `-∞` limit of `F_q`.

  对任意非零实缩放 `lam`，缩放后的 Fano 线型沿 `ω → +∞` 趋于 `D^2`。`lam` 的符号
  选择 `F_q` 的 `+∞` 或 `-∞` 极限。 -/
theorem tendsto_profile_comp_atTop (D q lam : ℝ) (hlam : lam ≠ 0) :
    Tendsto (fun ω : ℝ => FANO.profile D q (lam * ω)) atTop (𝓝 (D ^ 2)) := by
  by_cases hpos : 0 < lam
  · have harg : Tendsto (fun ω : ℝ => lam * ω) atTop atTop :=
      Tendsto.const_mul_atTop hpos tendsto_id
    exact (FANO.profile_tendsto_atTop D q).comp harg
  · have hneg : lam < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hlam
    have harg : Tendsto (fun ω : ℝ => lam * ω) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg hneg).2 tendsto_id
    exact (FANO.profile_tendsto_atBot D q).comp harg

/-- **Obstruction 1.**  If the absorption part of a susceptibility is a rescaled
Fano profile with `D ≠ 0`, then the susceptibility cannot decay at infinity, and
therefore cannot carry `KKR.CausalAnalyticData`.

  **障碍 1。** 若极化率的吸收部分是带 `D ≠ 0` 的缩放 Fano 线型，则极化率不能在
  无穷远衰减，从而不能承载 `KKR.CausalAnalyticData`。 -/
theorem not_decays_of_im_profile (D q lam : ℝ) (hD : D ≠ 0) (hlam : lam ≠ 0)
    (χ : KKR.Susceptibility) (h : AbsorptionProfileBridge D q lam χ) :
    ¬ KKR.DecaysAtInfinity χ.chi := by
  intro hdec
  have hreal : Tendsto (fun ω : ℝ => χ.chi (ω : ℂ)) atTop (𝓝 0) :=
    hdec.comp tendsto_ofReal_atTop_comap_re
  have him0 : Tendsto (fun ω : ℝ => χ.chi_im ω) atTop (𝓝 0) := by
    have hcont :
        Tendsto (Complex.im ∘ fun ω : ℝ => χ.chi (ω : ℂ)) atTop (𝓝 0) := by
      have hc : Tendsto Complex.im (𝓝 (0 : ℂ)) (𝓝 (Complex.im (0 : ℂ))) :=
        Complex.continuous_im.tendsto (0 : ℂ)
      simpa using hc.comp hreal
    have hfun : (Complex.im ∘ fun ω : ℝ => χ.chi (ω : ℂ)) = χ.chi_im := by
      funext ω
      change Complex.im (χ.chi (ω : ℂ)) = χ.chi_im ω
      rw [χ.chi_ofReal ω]
      simp
    simpa [hfun] using hcont
  have hprof : Tendsto (fun ω : ℝ => χ.chi_im ω) atTop (𝓝 (D ^ 2)) := by
    have hfun : χ.chi_im = fun ω : ℝ => FANO.profile D q (lam * ω) := funext h
    simpa [hfun] using tendsto_profile_comp_atTop D q lam hlam
  have hzero : (0 : ℝ) = D ^ 2 := tendsto_nhds_unique him0 hprof
  exact (pow_ne_zero 2 hD) hzero.symm

/-- **Obstruction 2.**  If the dispersion part of a susceptibility is a rescaled
Fano profile with `D ≠ 0`, then the susceptibility cannot decay at infinity.

  **障碍 2。** 若极化率的色散部分是带 `D ≠ 0` 的缩放 Fano 线型，则极化率不能在
  无穷远衰减。 -/
theorem not_decays_of_re_profile (D q lam : ℝ) (hD : D ≠ 0) (hlam : lam ≠ 0)
    (χ : KKR.Susceptibility) (h : DispersionProfileBridge D q lam χ) :
    ¬ KKR.DecaysAtInfinity χ.chi := by
  intro hdec
  have hreal : Tendsto (fun ω : ℝ => χ.chi (ω : ℂ)) atTop (𝓝 0) :=
    hdec.comp tendsto_ofReal_atTop_comap_re
  have hre0 : Tendsto (fun ω : ℝ => χ.chi_re ω) atTop (𝓝 0) := by
    have hcont :
        Tendsto (Complex.re ∘ fun ω : ℝ => χ.chi (ω : ℂ)) atTop (𝓝 0) := by
      have hc : Tendsto Complex.re (𝓝 (0 : ℂ)) (𝓝 (Complex.re (0 : ℂ))) :=
        Complex.continuous_re.tendsto (0 : ℂ)
      simpa using hc.comp hreal
    have hfun : (Complex.re ∘ fun ω : ℝ => χ.chi (ω : ℂ)) = χ.chi_re := by
      funext ω
      change Complex.re (χ.chi (ω : ℂ)) = χ.chi_re ω
      rw [χ.chi_ofReal ω]
      simp
    simpa [hfun] using hcont
  have hprof : Tendsto (fun ω : ℝ => χ.chi_re ω) atTop (𝓝 (D ^ 2)) := by
    have hfun : χ.chi_re = fun ω : ℝ => FANO.profile D q (lam * ω) := funext h
    simpa [hfun] using tendsto_profile_comp_atTop D q lam hlam
  have hzero : (0 : ℝ) = D ^ 2 := tendsto_nhds_unique hre0 hprof
  exact (pow_ne_zero 2 hD) hzero.symm

/-- The sum of the Fano profile at `-1` and at `1` is `D^2 (q^2+1)`.

  Fano 线型在 `-1` 与 `1` 处的取值之和为 `D^2 (q^2+1)`。 -/
theorem profile_neg_one_add_one (D q : ℝ) :
    FANO.profile D q (-1) + FANO.profile D q 1 = D ^ 2 * (q ^ 2 + 1) := by
  unfold FANO.profile
  field_simp
  ring

/-- For `D ≠ 0`, the sum of the Fano profile at `-1` and at `1` is strictly
positive, so the profile is not odd.

  当 `D ≠ 0` 时，Fano 线型在 `-1` 与 `1` 处的取值之和严格为正，故线型不是奇函数。 -/
theorem profile_neg_one_add_one_pos (D q : ℝ) (hD : D ≠ 0) :
    0 < FANO.profile D q (-1) + FANO.profile D q 1 := by
  rw [profile_neg_one_add_one]
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD
  have hq : 0 < q ^ 2 + 1 := by positivity
  positivity

/-- **Obstruction 3 (parity).**  A rescaled Fano profile with `D ≠ 0` can never be
the absorption part of a susceptibility with odd absorption (`KKR.OddAbsorption`),
hence never of a conjugate-symmetric susceptibility.

  **障碍 3（宇称）。** 带 `D ≠ 0` 的缩放 Fano 线型不可能成为具有奇吸收
  （`KKR.OddAbsorption`）的极化率之吸收部分，因而也不能来自共轭对称极化率。 -/
theorem not_odd_of_im_profile (D q lam : ℝ) (hD : D ≠ 0) (hlam : lam ≠ 0)
    (χ : KKR.Susceptibility) (h : AbsorptionProfileBridge D q lam χ) :
    ¬ KKR.OddAbsorption χ := by
  intro hodd
  have h1 : χ.chi_im (-(1 / lam)) = -χ.chi_im (1 / lam) := hodd (1 / lam)
  rw [h (-(1 / lam)), h (1 / lam)] at h1
  have hmul1 : lam * (1 / lam) = 1 := by field_simp
  have hmul2 : lam * (-(1 / lam)) = -1 := by field_simp
  rw [hmul2, hmul1] at h1
  have heq : FANO.profile D q (-1) = -FANO.profile D q 1 := h1
  have hpos := profile_neg_one_add_one_pos D q hD
  have hzero : FANO.profile D q (-1) + FANO.profile D q 1 = 0 := by
    linarith
  linarith

/-- If the whole real-frequency value of a susceptibility is a real Fano
profile, then its imaginary part vanishes and its real part is the same
profile.

  若极化率在实频处的整体取值是实 Fano 线型，则其虚部为零、实部等于同一线型。 -/
theorem im_eq_zero_of_real_bridge (D q lam : ℝ) (χ : KKR.Susceptibility)
    (h : RealProfileBridge D q lam χ) : ∀ ω : ℝ, χ.chi_im ω = 0 := by
  intro ω
  have hi := congrArg Complex.im (h ω)
  rw [χ.chi_ofReal ω] at hi
  simpa using hi

theorem re_eq_profile_of_real_bridge (D q lam : ℝ) (χ : KKR.Susceptibility)
    (h : RealProfileBridge D q lam χ) :
    ∀ ω : ℝ, χ.chi_re ω = FANO.profile D q (lam * ω) := by
  intro ω
  have hr := congrArg Complex.re (h ω)
  rw [χ.chi_ofReal ω] at hr
  simpa using hr

/-- A zero absorption part and the bare even Kramers–Kronig relation force the
dispersion part to vanish, because all truncated even integrals are zero and
their principal-value limit is therefore `0`.

  吸收部分为零且满足裸偶部 Kramers–Kronig 关系时，色散部分必为零：所有截断偶部
  积分均为零，故其主值极限为零。 -/
theorem chi_re_eq_zero_of_bare_of_im_zero (χ : KKR.Susceptibility)
    (him : ∀ ω : ℝ, χ.chi_im ω = 0) (hbare : KKR.BareKramersKronig χ)
    (ω : ℝ) : χ.chi_re ω = 0 := by
  obtain ⟨v, hv, he⟩ := hbare.1 ω
  have htr : KKR.evenTruncation χ.chi_im ω = fun _ : ℝ => (0 : ℂ) := by
    funext R
    simp [KKR.evenTruncation, KKR.evenIntegrand, him]
  have hv0 : v = 0 := by
    have hlim : Tendsto (KKR.evenTruncation χ.chi_im ω) atTop (𝓝 (0 : ℂ)) := by
      simp [htr]
    exact tendsto_nhds_unique hv hlim
  have hc : (χ.chi_re ω : ℂ) = 0 := by
    rw [he, hv0]
    simp
  exact Complex.ofReal_eq_zero.mp hc

/-- The Fano profile is nonzero somewhere whenever `D ≠ 0`.

  `D ≠ 0` 时 Fano 线型在某些频率非零。 -/
theorem exists_profile_ne_zero (D q : ℝ) (hD : D ≠ 0) :
    ∃ u : ℝ, FANO.profile D q u ≠ 0 := by
  by_cases hq : q = 0
  · refine ⟨1, ?_⟩
    intro h
    rw [FANO.profile_eq_zero_iff D q 1 hD] at h
    subst hq
    norm_num at h
  · refine ⟨0, ?_⟩
    intro h
    rw [FANO.profile_eq_zero_iff D q 0 hD] at h
    apply hq
    linarith

/-- **Obstruction 4.**  If the whole real-frequency value of a susceptibility is
a rescaled Fano profile with `D ≠ 0`, then the bare Kramers–Kronig relations
cannot hold.

  **障碍 4。** 若极化率在实频处的整体取值是带 `D ≠ 0` 的缩放 Fano 线型，则裸
  Kramers–Kronig 关系不可能成立。 -/
theorem not_bare_of_real_profile (D q lam : ℝ) (hD : D ≠ 0) (hlam : lam ≠ 0)
    (χ : KKR.Susceptibility) (h : RealProfileBridge D q lam χ) :
    ¬ KKR.BareKramersKronig χ := by
  intro hbare
  have him := im_eq_zero_of_real_bridge D q lam χ h
  have hre := re_eq_profile_of_real_bridge D q lam χ h
  have hzero := chi_re_eq_zero_of_bare_of_im_zero χ him hbare
  obtain ⟨u, hu⟩ := exists_profile_ne_zero D q hD
  have hω : FANO.profile D q (lam * (u / lam)) = 0 := by
    have hh := hzero (u / lam)
    rwa [hre (u / lam)] at hh
  have hmul : lam * (u / lam) = u := by field_simp
  rw [hmul] at hω
  exact hu hω

end ChemRelation
