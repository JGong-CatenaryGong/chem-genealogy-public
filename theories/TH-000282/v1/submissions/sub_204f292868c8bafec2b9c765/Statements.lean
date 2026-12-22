import Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Statements and proofs: Gouy–Chapman nonlinear surface-charge–potential relation (TH-000282)

This module proves:

* the first integral `(ψ'(x))^2 = (8 n_b k_B T / ε) sinh^2(z e ψ(x)/(2 k_B T))` for all `x ≥ 0`
  from the nonlinear Poisson–Boltzmann equation on `x > 0` and the far-field limits
  `ψ → 0`, `ψ' → 0` as `x → ∞` (`first_integral_of_pb`), via a conserved energy function,
  `IsOpen.is_const_of_deriv_eq_zero` on `(0, ∞)`, uniqueness of limits, and right-continuity at `0`;
* the surface slope sign laws `ψ(0) > 0 → ψ'(0) < 0` and `ψ(0) < 0 → ψ'(0) > 0`
  (`deriv_neg_of_surface_pos`, `deriv_pos_of_surface_neg`), proved from the ODE and the
  far-field limit via first-exit infimum sets, monotonicity on compact intervals, and the
  Lagrange mean value theorem;
* the Grahame / Gouy–Chapman surface-charge–potential relation
  `σ_s = √(8 ε n_b k_B T) sinh(z e ψ₀/(2 k_B T))` with `σ_s = -ε ψ'(0)`
  (`surface_charge_eq_grahame`, primary declaration), by combining the squared first integral
  at `x = 0` with the sign of `ψ'(0)`;
* model unpacking theorems for `GouyChapmanModel` and relation-relevant corollaries
  (squared form, vanishing and sign characterizations, monotonicity and odd symmetry of the
  Grahame function, Boltzmann space charge identity, and the Poisson-to-PB equivalence).

中文摘要：本模块证明 Gouy–Chapman 理论的首积分（利用无穷远 `ψ, ψ' → 0` 条件通过能量守恒与极限
唯一性得到，并对 `x=0` 由右连续性延拓）、表面梯度符号定律（`ψ₀ > 0 ⇒ ψ'(0) < 0`，`ψ₀ < 0 ⇒ ψ'(0) > 0`），
以及主定理 Gouy–Chapman/Grahame 非线性表面电荷–电位关系
`σ_s = -ε ψ'(0) = √(8 ε n_b k_B T) sinh(z e ψ₀/(2 k_B T))`。同时给出打包模型 `GouyChapmanModel`
的解包定理、平方形式、零点与符号等价刻画、单调性与奇对称性，以及 Boltzmann 扩散层空间电荷与
Poisson 方程等价于非线性 PB 方程的桥接恒等式。主定理均非定义展开。
-/

namespace GOUYCHAP

open Filter Set
open scoped Topology

noncomputable section

theorem first_integral_of_pb
    (ψ : ℝ → ℝ) (z e n_b ε T kB : ℝ)
    (hε : 0 < ε) (hkB : 0 < kB) (hT : 0 < T)
    (hψ_diff : DifferentiableOn ℝ ψ (Set.Ici 0))
    (hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0))
    (hPB : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x))
    (hψ_inf : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hdψ_inf : Filter.Tendsto (deriv ψ) Filter.atTop (nhds 0)) :
    ∀ x ∈ Set.Ici (0 : ℝ), (deriv ψ x) ^ 2 = firstIntegralRHS z e n_b ε T kB (ψ x) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hkBne : kB ≠ 0 := ne_of_gt hkB
  have hTne : T ≠ 0 := ne_of_gt hT
  have hψ_at : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ψ x := fun x hx =>
    (hψ_diff.mono Set.Ioi_subset_Ici_self).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hdψ_at : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv ψ) x := fun x hx =>
    (hdψ_diff.mono Set.Ioi_subset_Ici_self).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hpoint : ∀ y : ℝ, (z * e / (kB * T)) * ψ y = z * e * ψ y / (kB * T) := fun y => by ring
  have hEdef : firstIntegralEnergy ψ z e n_b ε T kB =
      fun y => (deriv ψ y) ^ 2 - (4 * n_b * kB * T / ε) * Real.cosh (z * e * ψ y / (kB * T)) := by
    funext y; rfl
  -- Energy derivative vanishes on (0, ∞)
  have hEderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (firstIntegralEnergy ψ z e n_b ε T kB) 0 x := by
    intro x hx
    have hu : HasDerivAt (fun y => (z * e / (kB * T)) * ψ y) ((z * e / (kB * T)) * deriv ψ x) x :=
      (hψ_at x hx).hasDerivAt.const_mul (z * e / (kB * T))
    have hcosh0 := hu.cosh
    simp only [hpoint] at hcosh0
    have hsq : HasDerivAt (fun y => (deriv ψ y) ^ 2) (2 * deriv ψ x * deriv (deriv ψ) x) x := by
      have h := (hdψ_at x hx).hasDerivAt.pow 2
      convert h using 1
      norm_num
    have hsub := hsq.sub (hcosh0.const_mul (4 * n_b * kB * T / ε))
    have hval : (2 * deriv ψ x * deriv (deriv ψ) x -
        (4 * n_b * kB * T / ε) * (Real.sinh (z * e * ψ x / (kB * T)) * ((z * e / (kB * T)) * deriv ψ x))) = 0 := by
      rw [hPB x hx]
      unfold poissonBoltzmannRHS
      field_simp
      ring
    rw [hEdef, ← hval]
    exact hsub
  have hEdiff : DifferentiableOn ℝ (firstIntegralEnergy ψ z e n_b ε T kB) (Set.Ioi 0) :=
    fun x hx => (hEderiv x hx).differentiableAt.differentiableWithinAt
  have hEeq0 : Set.EqOn (deriv (firstIntegralEnergy ψ z e n_b ε T kB)) 0 (Set.Ioi 0) :=
    fun x hx => (hEderiv x hx).deriv
  have hconst : ∀ x ∈ Set.Ioi (0 : ℝ), firstIntegralEnergy ψ z e n_b ε T kB x = firstIntegralEnergy ψ z e n_b ε T kB 1 :=
    fun x hx => isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected hEdiff hEeq0 hx (by norm_num)
  -- Limit at +∞ of energy
  have hcosh_lim : Filter.Tendsto (fun x => Real.cosh (z * e * ψ x / (kB * T))) Filter.atTop (nhds 1) := by
    have hlin : Filter.Tendsto (fun x => (z * e / (kB * T)) * ψ x) Filter.atTop (nhds 0) := by
      simpa using hψ_inf.const_mul (z * e / (kB * T))
    have hcomp := (Real.continuous_cosh.tendsto 0).comp hlin
    rw [Real.cosh_zero] at hcomp
    have hfun : (Real.cosh ∘ (fun x => (z * e / (kB * T)) * ψ x)) =
        fun x => Real.cosh (z * e * ψ x / (kB * T)) := by
      funext x
      simp only [Function.comp_apply]
      congr 1
      ring
    rw [hfun] at hcomp
    exact hcomp
  have hElim : Filter.Tendsto (firstIntegralEnergy ψ z e n_b ε T kB) Filter.atTop
      (nhds (-(4 * n_b * kB * T / ε))) := by
    have hsq_lim : Filter.Tendsto (fun x => (deriv ψ x) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hdψ_inf.pow 2
    have hsub := hsq_lim.sub (hcosh_lim.const_mul (4 * n_b * kB * T / ε))
    have hlimval : (0 : ℝ) - (4 * n_b * kB * T / ε) * 1 = -(4 * n_b * kB * T / ε) := by ring
    rw [← hlimval, hEdef]
    exact hsub
  have hC1 : firstIntegralEnergy ψ z e n_b ε T kB 1 = -(4 * n_b * kB * T / ε) := by
    have hev : (firstIntegralEnergy ψ z e n_b ε T kB) =ᶠ[Filter.atTop] (fun _ => firstIntegralEnergy ψ z e n_b ε T kB 1) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx using hconst x (lt_of_lt_of_le one_pos hx)
    have hc : Filter.Tendsto (fun _ : ℝ => firstIntegralEnergy ψ z e n_b ε T kB 1) Filter.atTop
        (nhds (firstIntegralEnergy ψ z e n_b ε T kB 1)) := tendsto_const_nhds
    have htend1 : Filter.Tendsto (firstIntegralEnergy ψ z e n_b ε T kB) Filter.atTop
        (nhds (firstIntegralEnergy ψ z e n_b ε T kB 1)) :=
      Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) hc
    exact tendsto_nhds_unique htend1 hElim
  have hEall_pos : ∀ x ∈ Set.Ioi (0 : ℝ), firstIntegralEnergy ψ z e n_b ε T kB x = -(4 * n_b * kB * T / ε) :=
    fun x hx => (hconst x hx).trans hC1
  -- Value at x = 0 by right-continuity
  have hE0 : firstIntegralEnergy ψ z e n_b ε T kB 0 = -(4 * n_b * kB * T / ε) := by
    have hψcw : ContinuousWithinAt ψ (Set.Ioi 0) 0 :=
      (hψ_diff.continuousOn 0 (by norm_num : (0 : ℝ) ∈ Set.Ici 0)).mono Set.Ioi_subset_Ici_self
    have hdψcw : ContinuousWithinAt (deriv ψ) (Set.Ioi 0) 0 :=
      (hdψ_diff.continuousOn 0 (by norm_num : (0 : ℝ) ∈ Set.Ici 0)).mono Set.Ioi_subset_Ici_self
    have hFcw : ContinuousWithinAt (firstIntegralEnergy ψ z e n_b ε T kB) (Set.Ioi 0) 0 := by
      have h1 : ContinuousWithinAt (fun y => (deriv ψ y) ^ 2) (Set.Ioi 0) 0 := hdψcw.pow 2
      have hargw : ContinuousWithinAt (fun y => z * e * ψ y / (kB * T)) (Set.Ioi 0) 0 := by
        have hlinw : ContinuousWithinAt (fun y => (z * e / (kB * T)) * ψ y) (Set.Ioi 0) 0 := hψcw.const_mul _
        simp only [hpoint] at hlinw
        exact hlinw
      have hcoshw : ContinuousWithinAt (fun y => Real.cosh (z * e * ψ y / (kB * T))) (Set.Ioi 0) 0 :=
        (Real.continuous_cosh.continuousAt).comp_continuousWithinAt hargw
      have h2 : ContinuousWithinAt (fun y => (4 * n_b * kB * T / ε) * Real.cosh (z * e * ψ y / (kB * T))) (Set.Ioi 0) 0 :=
        hcoshw.const_mul _
      rw [hEdef]
      exact h1.sub h2
    have h1 : Filter.Tendsto (firstIntegralEnergy ψ z e n_b ε T kB) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (firstIntegralEnergy ψ z e n_b ε T kB 0)) := hFcw
    have h2 : Filter.Tendsto (firstIntegralEnergy ψ z e n_b ε T kB) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-(4 * n_b * kB * T / ε))) := by
      have hc : Filter.Tendsto (fun _ : ℝ => -(4 * n_b * kB * T / ε)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (-(4 * n_b * kB * T / ε))) := tendsto_const_nhds
      have hev : (fun _ : ℝ => -(4 * n_b * kB * T / ε)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (firstIntegralEnergy ψ z e n_b ε T kB) := by
        filter_upwards [self_mem_nhdsWithin] with x hx using (hEall_pos x hx).symm
      exact Filter.Tendsto.congr' hev hc
    exact tendsto_nhds_unique h1 h2
  -- Conclude the algebraic first integral
  intro x hx
  have hEx : firstIntegralEnergy ψ z e n_b ε T kB x = -(4 * n_b * kB * T / ε) := by
    have hx' : (0 : ℝ) ≤ x := hx
    rcases eq_or_lt_of_le hx' with h0 | hpos
    · rw [← h0]
      exact hE0
    · exact hEall_pos x hpos
  have hhyper : Real.cosh (z * e * ψ x / (kB * T)) - 1 =
      2 * (Real.sinh (z * e * ψ x / (2 * kB * T))) ^ 2 := by
    have h1 := Real.cosh_two_mul (z * e * ψ x / (2 * kB * T))
    have h2 := Real.cosh_sq (z * e * ψ x / (2 * kB * T))
    have harg : 2 * (z * e * ψ x / (2 * kB * T)) = z * e * ψ x / (kB * T) := by ring
    rw [harg] at h1
    linarith
  unfold firstIntegralEnergy at hEx
  unfold firstIntegralRHS
  linear_combination hEx + (4 * n_b * kB * T / ε) * hhyper


theorem deriv_neg_of_surface_pos
    (ψ : ℝ → ℝ) (z e n_b ε T kB : ℝ)
    (hz : 0 < z) (he : 0 < e) (hnb : 0 < n_b) (hε : 0 < ε) (hT : 0 < T) (hkB : 0 < kB)
    (hψ0 : 0 < ψ 0)
    (hψ_diff : DifferentiableOn ℝ ψ (Set.Ici 0))
    (hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0))
    (hPB : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x))
    (hψ_inf : Filter.Tendsto ψ Filter.atTop (nhds 0)) :
    deriv ψ 0 < 0 := by
  have hA : (0 : ℝ) < 2 * z * e * n_b / ε := by positivity
  have hb : (0 : ℝ) < z * e / (kB * T) := by positivity
  have hpos_of_ψpos : ∀ {y : ℝ}, 0 < ψ y → 0 < poissonBoltzmannRHS z e n_b ε T kB (ψ y) := by
    intro y hy
    unfold poissonBoltzmannRHS
    apply mul_pos hA
    apply Real.sinh_pos_iff.mpr
    have heq : z * e * ψ y / (kB * T) = (z * e / (kB * T)) * ψ y := by ring
    rw [heq]
    exact mul_pos hb hy
  by_contra hcon
  have hle : 0 ≤ deriv ψ 0 := le_of_not_gt hcon
  set Z : Set ℝ := Set.Ici 0 ∩ ψ ⁻¹' Set.Iic 0 with hZdef
  have hZclosed : IsClosed Z :=
    (hψ_diff.continuousOn).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
  have hZbdd : BddBelow Z := ⟨0, by intro x hx; exact hx.1⟩
  have hδ : ∃ δ > 0, ∀ x ∈ Z, δ ≤ x := by
    have hU : ψ ⁻¹' Set.Ioi (ψ 0 / 2) ∈ nhdsWithin 0 (Set.Ici 0) :=
      (hψ_diff.continuousOn 0 (by norm_num : (0 : ℝ) ∈ Set.Ici 0)) (Ioi_mem_nhds (by linarith))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨δ, hδpos, fun x hx => le_of_not_gt (fun hxlt => ?_)⟩
    have hxball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hxlt
    have hxI : x ∈ Set.Ici (0 : ℝ) := hx.1
    have hmem : x ∈ ψ ⁻¹' Set.Ioi (ψ 0 / 2) := hδsub ⟨hxball, hxI⟩
    have hval : ψ 0 / 2 < ψ x := hmem
    have hxle : ψ x ≤ 0 := hx.2
    linarith
  by_cases hZne : Z.Nonempty
  · obtain ⟨δ, hδpos, hδle⟩ := hδ
    have hz0 : 0 < sInf Z := lt_of_lt_of_le hδpos (le_csInf hZne hδle)
    have hzZ : sInf Z ∈ Z := hZclosed.csInf_mem hZne hZbdd
    have hcont : ContinuousOn (deriv ψ) (Set.Icc 0 (sInf Z)) :=
      hdψ_diff.continuousOn.mono (fun y hy => hy.1)
    have hdiffOn : DifferentiableOn ℝ (deriv ψ) (interior (Set.Icc 0 (sInf Z))) := by
      apply hdψ_diff.mono
      rw [interior_Icc]
      intro y hy
      exact le_of_lt hy.1
    have hnonneg : ∀ y ∈ interior (Set.Icc 0 (sInf Z)), 0 ≤ deriv (deriv ψ) y := by
      intro y hy
      rw [interior_Icc] at hy
      have hyIci : y ∈ Set.Ici (0 : ℝ) := le_of_lt hy.1
      have hy_notZ : y ∉ Z := by
        intro hyZ
        exact (not_le_of_gt hy.2) (csInf_le hZbdd hyZ)
      have hyψ : 0 < ψ y := by
        by_contra h
        have hle' : ψ y ≤ 0 := le_of_not_gt h
        exact hy_notZ ⟨hyIci, hle'⟩
      rw [hPB y hy.1]
      exact le_of_lt (hpos_of_ψpos hyψ)
    have hmono : MonotoneOn (deriv ψ) (Set.Icc 0 (sInf Z)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiffOn hnonneg
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ψ hz0
      (hψ_diff.continuousOn.mono (fun y hy => hy.1))
      (hψ_diff.mono (by intro y hy; exact le_of_lt hy.1))
    have hψz : ψ (sInf Z) ≤ 0 := hzZ.2
    have hderivξ : deriv ψ ξ < 0 := by
      rw [hslope]
      apply div_neg_of_neg_of_pos
      · linarith
      · simpa using hz0
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 (sInf Z) := ⟨by norm_num, le_of_lt hz0⟩
    have hξmem : ξ ∈ Set.Icc 0 (sInf Z) := ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have h01 := hmono h0mem hξmem (le_of_lt hξ.1)
    linarith
  · have hψpos : ∀ y : ℝ, 0 ≤ y → 0 < ψ y := by
      intro y hy
      by_contra h
      have hle' : ψ y ≤ 0 := le_of_not_gt h
      exact hZne ⟨y, hy, hle'⟩
    have hmono' : MonotoneOn (deriv ψ) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdψ_diff.continuousOn
        (hdψ_diff.mono interior_subset)
      intro y hy
      have hy0 : 0 < y := by
        have : y ∈ Set.Ioi (0 : ℝ) := by rwa [interior_Ici] at hy
        exact this
      rw [hPB y hy0]
      exact le_of_lt (hpos_of_ψpos (hψpos y (le_of_lt hy0)))
    have hmonoψ : MonotoneOn ψ (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_diff.continuousOn
        (hψ_diff.mono interior_subset)
      intro y hy
      have hyIci : (0 : ℝ) ≤ y := interior_subset hy
      have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
      have hyIci' : y ∈ Set.Ici (0 : ℝ) := hyIci
      exact le_trans hle (hmono' h0Ici hyIci' hyIci)
    have hev : ∀ᶠ x in Filter.atTop, ψ x ∈ Set.Iio (ψ 0) := hψ_inf (Iio_mem_nhds hψ0)
    obtain ⟨x, hx1, hx2⟩ := (hev.and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hxIci : x ∈ Set.Ici (0 : ℝ) := hx2
    have hleψ := hmonoψ h0Ici hxIci hx2
    have hxlt : ψ x < ψ 0 := hx1
    linarith

theorem deriv_pos_of_surface_neg
    (ψ : ℝ → ℝ) (z e n_b ε T kB : ℝ)
    (hz : 0 < z) (he : 0 < e) (hnb : 0 < n_b) (hε : 0 < ε) (hT : 0 < T) (hkB : 0 < kB)
    (hψ0 : ψ 0 < 0)
    (hψ_diff : DifferentiableOn ℝ ψ (Set.Ici 0))
    (hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0))
    (hPB : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x))
    (hψ_inf : Filter.Tendsto ψ Filter.atTop (nhds 0)) :
    0 < deriv ψ 0 := by
  have hA : (0 : ℝ) < 2 * z * e * n_b / ε := by positivity
  have hb : (0 : ℝ) < z * e / (kB * T) := by positivity
  have hneg_of_ψneg : ∀ {y : ℝ}, ψ y < 0 → poissonBoltzmannRHS z e n_b ε T kB (ψ y) < 0 := by
    intro y hy
    unfold poissonBoltzmannRHS
    apply mul_neg_of_pos_of_neg hA
    apply Real.sinh_neg_iff.mpr
    have heq : z * e * ψ y / (kB * T) = (z * e / (kB * T)) * ψ y := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg hb hy
  by_contra hcon
  have hle : deriv ψ 0 ≤ 0 := le_of_not_gt hcon
  set Z : Set ℝ := Set.Ici 0 ∩ ψ ⁻¹' Set.Ici 0 with hZdef
  have hZclosed : IsClosed Z :=
    (hψ_diff.continuousOn).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hZbdd : BddBelow Z := ⟨0, by intro x hx; exact hx.1⟩
  have hδ : ∃ δ > 0, ∀ x ∈ Z, δ ≤ x := by
    have hU : ψ ⁻¹' Set.Iio (ψ 0 / 2) ∈ nhdsWithin 0 (Set.Ici 0) :=
      (hψ_diff.continuousOn 0 (by norm_num : (0 : ℝ) ∈ Set.Ici 0)) (Iio_mem_nhds (by linarith))
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    refine ⟨δ, hδpos, fun x hx => le_of_not_gt (fun hxlt => ?_)⟩
    have hxball : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hxlt
    have hxI : x ∈ Set.Ici (0 : ℝ) := hx.1
    have hmem : x ∈ ψ ⁻¹' Set.Iio (ψ 0 / 2) := hδsub ⟨hxball, hxI⟩
    have hval : ψ x < ψ 0 / 2 := hmem
    have hxge : 0 ≤ ψ x := hx.2
    linarith
  by_cases hZne : Z.Nonempty
  · obtain ⟨δ, hδpos, hδle⟩ := hδ
    have hz0 : 0 < sInf Z := lt_of_lt_of_le hδpos (le_csInf hZne hδle)
    have hzZ : sInf Z ∈ Z := hZclosed.csInf_mem hZne hZbdd
    have hcont : ContinuousOn (deriv ψ) (Set.Icc 0 (sInf Z)) :=
      hdψ_diff.continuousOn.mono (fun y hy => hy.1)
    have hdiffOn : DifferentiableOn ℝ (deriv ψ) (interior (Set.Icc 0 (sInf Z))) := by
      apply hdψ_diff.mono
      rw [interior_Icc]
      intro y hy
      exact le_of_lt hy.1
    have hnonpos : ∀ y ∈ interior (Set.Icc 0 (sInf Z)), deriv (deriv ψ) y ≤ 0 := by
      intro y hy
      rw [interior_Icc] at hy
      have hyIci : y ∈ Set.Ici (0 : ℝ) := le_of_lt hy.1
      have hy_notZ : y ∉ Z := by
        intro hyZ
        exact (not_le_of_gt hy.2) (csInf_le hZbdd hyZ)
      have hyψ : ψ y < 0 := by
        by_contra h
        have hge' : 0 ≤ ψ y := le_of_not_gt h
        exact hy_notZ ⟨hyIci, hge'⟩
      rw [hPB y hy.1]
      exact le_of_lt (hneg_of_ψneg hyψ)
    have hanti : AntitoneOn (deriv ψ) (Set.Icc 0 (sInf Z)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiffOn hnonpos
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope ψ hz0
      (hψ_diff.continuousOn.mono (fun y hy => hy.1))
      (hψ_diff.mono (by intro y hy; exact le_of_lt hy.1))
    have hψz : 0 ≤ ψ (sInf Z) := hzZ.2
    have hderivξ : 0 < deriv ψ ξ := by
      rw [hslope]
      apply div_pos
      · linarith
      · simpa using hz0
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 (sInf Z) := ⟨by norm_num, le_of_lt hz0⟩
    have hξmem : ξ ∈ Set.Icc 0 (sInf Z) := ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have h01 := hanti h0mem hξmem (le_of_lt hξ.1)
    linarith
  · have hψneg : ∀ y : ℝ, 0 ≤ y → ψ y < 0 := by
      intro y hy
      by_contra h
      have hge' : 0 ≤ ψ y := le_of_not_gt h
      exact hZne ⟨y, hy, hge'⟩
    have hanti' : AntitoneOn (deriv ψ) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hdψ_diff.continuousOn
        (hdψ_diff.mono interior_subset)
      intro y hy
      have hy0 : 0 < y := by
        have : y ∈ Set.Ioi (0 : ℝ) := by rwa [interior_Ici] at hy
        exact this
      rw [hPB y hy0]
      exact le_of_lt (hneg_of_ψneg (hψneg y (le_of_lt hy0)))
    have hantiψ : AntitoneOn ψ (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hψ_diff.continuousOn
        (hψ_diff.mono interior_subset)
      intro y hy
      have hyIci : (0 : ℝ) ≤ y := interior_subset hy
      have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
      have hyIci' : y ∈ Set.Ici (0 : ℝ) := hyIci
      exact le_trans (hanti' h0Ici hyIci' hyIci) hle
    have hev : ∀ᶠ x in Filter.atTop, ψ x ∈ Set.Ioi (ψ 0) := hψ_inf (Ioi_mem_nhds hψ0)
    obtain ⟨x, hx1, hx2⟩ := (hev.and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    have h0Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
    have hxIci : x ∈ Set.Ici (0 : ℝ) := hx2
    have hleψ := hantiψ h0Ici hxIci hx2
    have hxgt : ψ 0 < ψ x := hx1
    linarith


theorem surface_charge_eq_grahame
    (ψ : ℝ → ℝ) (z e n_b ε T kB ψ₀ : ℝ)
    (hz : 0 < z) (he : 0 < e) (hnb : 0 < n_b) (hε : 0 < ε) (hT : 0 < T) (hkB : 0 < kB)
    (hψ_diff : DifferentiableOn ℝ ψ (Set.Ici 0))
    (hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0))
    (_hdiff0 : DifferentiableAt ℝ ψ 0)
    (hPB : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x))
    (hψ0 : ψ 0 = ψ₀)
    (hψ_inf : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hdψ_inf : Filter.Tendsto (deriv ψ) Filter.atTop (nhds 0)) :
    surfaceChargeDensity ε ψ = grahameRHS z e n_b ε T kB ψ₀ := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hFI := first_integral_of_pb ψ z e n_b ε T kB hε hkB hT hψ_diff hdψ_diff hPB hψ_inf hdψ_inf 0 (by norm_num)
  rw [hψ0] at hFI
  unfold firstIntegralRHS at hFI
  have hR : Real.sqrt (8 * ε * n_b * kB * T) ^ 2 = 8 * ε * n_b * kB * T :=
    Real.sq_sqrt (by positivity)
  have hRnonneg : 0 ≤ Real.sqrt (8 * ε * n_b * kB * T) := Real.sqrt_nonneg _
  have hσsq : (surfaceChargeDensity ε ψ)^2 =
      (Real.sqrt (8 * ε * n_b * kB * T) * Real.sinh (z * e * ψ₀ / (2 * kB * T)))^2 := by
    rw [mul_pow, hR]
    unfold surfaceChargeDensity
    rw [show (-ε * deriv ψ 0)^2 = (deriv ψ 0)^2 * ε^2 by ring, hFI]
    field_simp
  have hb' : (0 : ℝ) < z * e / (2 * kB * T) := by positivity
  have hu0 : (0 : ℝ) < 2 * kB * T := by positivity
  have harg : z * e * ψ₀ / (2 * kB * T) = (z * e / (2 * kB * T)) * ψ₀ := by ring
  rcases lt_trichotomy ψ₀ 0 with hneg | hzero | hpos
  · have hdψpos : 0 < deriv ψ 0 := deriv_pos_of_surface_neg ψ z e n_b ε T kB hz he hnb hε hT hkB
      (by rw [hψ0]; exact hneg) hψ_diff hdψ_diff hPB hψ_inf
    have hS0 : Real.sinh (z * e * ψ₀ / (2 * kB * T)) < 0 := by
      rw [harg]
      exact Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hb' hneg)
    have hσneg : surfaceChargeDensity ε ψ ≤ 0 := by
      unfold surfaceChargeDensity
      have : ε * deriv ψ 0 > 0 := mul_pos hε hdψpos
      linarith
    have hRS : Real.sqrt (8 * ε * n_b * kB * T) * Real.sinh (z * e * ψ₀ / (2 * kB * T)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hRnonneg (le_of_lt hS0)
    unfold grahameRHS
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσsq with h | h
    · exact h
    · linarith
  · -- ψ₀ = 0
    have hS0 : Real.sinh (z * e * ψ₀ / (2 * kB * T)) = 0 := by rw [hzero]; simp
    rw [hS0] at hσsq
    have hσ0 : surfaceChargeDensity ε ψ = 0 := by
      have : (surfaceChargeDensity ε ψ)^2 = 0 := by simpa using hσsq
      simpa using this
    unfold grahameRHS
    rw [hS0, hσ0, mul_zero]
  · have hdψneg : deriv ψ 0 < 0 := deriv_neg_of_surface_pos ψ z e n_b ε T kB hz he hnb hε hT hkB
      (by rw [hψ0]; exact hpos) hψ_diff hdψ_diff hPB hψ_inf
    have hS0 : 0 < Real.sinh (z * e * ψ₀ / (2 * kB * T)) := by
      rw [harg]
      exact Real.sinh_pos_iff.mpr (mul_pos hb' hpos)
    have hσpos : 0 ≤ surfaceChargeDensity ε ψ := by
      unfold surfaceChargeDensity
      have : ε * deriv ψ 0 < 0 := mul_neg_of_pos_of_neg hε hdψneg
      linarith
    have hRS : 0 ≤ Real.sqrt (8 * ε * n_b * kB * T) * Real.sinh (z * e * ψ₀ / (2 * kB * T)) :=
      mul_nonneg hRnonneg (le_of_lt hS0)
    unfold grahameRHS
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσsq with h | h
    · exact h
    · linarith


/-- Raw (definition-unfolded) form of the Gouy–Chapman surface-charge–potential relation. -/
theorem grahame_charge_formula
    (ψ : ℝ → ℝ) (z e n_b ε T kB ψ₀ : ℝ)
    (hz : 0 < z) (he : 0 < e) (hnb : 0 < n_b) (hε : 0 < ε) (hT : 0 < T) (hkB : 0 < kB)
    (hψ_diff : DifferentiableOn ℝ ψ (Set.Ici 0))
    (hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0))
    (_hdiff0 : DifferentiableAt ℝ ψ 0)
    (hPB : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x))
    (hψ0 : ψ 0 = ψ₀)
    (hψ_inf : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hdψ_inf : Filter.Tendsto (deriv ψ) Filter.atTop (nhds 0)) :
    -ε * deriv ψ 0 =
      Real.sqrt (8 * ε * n_b * kB * T) * Real.sinh (z * e * ψ₀ / (2 * kB * T)) :=
  surface_charge_eq_grahame ψ z e n_b ε T kB ψ₀ hz he hnb hε hT hkB hψ_diff hdψ_diff _hdiff0 hPB hψ0 hψ_inf hdψ_inf

/-- Squared form of the Gouy–Chapman (Grahame) surface charge relation. -/
theorem surface_charge_sq
    (ψ : ℝ → ℝ) (z e n_b ε T kB ψ₀ : ℝ)
    (hz : 0 < z) (he : 0 < e) (hnb : 0 < n_b) (hε : 0 < ε) (hT : 0 < T) (hkB : 0 < kB)
    (hψ_diff : DifferentiableOn ℝ ψ (Set.Ici 0))
    (hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Set.Ici 0))
    (_hdiff0 : DifferentiableAt ℝ ψ 0)
    (hPB : ∀ x ∈ Set.Ioi (0 : ℝ),
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x))
    (hψ0 : ψ 0 = ψ₀)
    (hψ_inf : Filter.Tendsto ψ Filter.atTop (nhds 0))
    (hdψ_inf : Filter.Tendsto (deriv ψ) Filter.atTop (nhds 0)) :
    (surfaceChargeDensity ε ψ) ^ 2 =
      8 * ε * n_b * kB * T * (Real.sinh (z * e * ψ₀ / (2 * kB * T))) ^ 2 := by
  rw [surface_charge_eq_grahame ψ z e n_b ε T kB ψ₀ hz he hnb hε hT hkB hψ_diff hdψ_diff _hdiff0 hPB hψ0 hψ_inf hdψ_inf]
  unfold grahameRHS
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Unpacking theorem: the bundled model implies the first integral on `x ≥ 0`. -/
theorem GouyChapmanModel.first_integral (M : GouyChapmanModel) :
    ∀ x ∈ Set.Ici (0 : ℝ),
      (deriv M.ψ x) ^ 2 =
        firstIntegralRHS M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB (M.ψ x) :=
  first_integral_of_pb M.ψ M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB
    M.ε_pos M.constants.kB_pos M.T_pos M.diff_potential M.diff_deriv M.pb_eq
    M.tendsto_potential M.tendsto_deriv

/-- Unpacking theorem: the bundled model implies the Grahame surface-charge–potential relation. -/
theorem GouyChapmanModel.surface_charge (M : GouyChapmanModel) :
    M.sigmaS =
      grahameRHS M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB M.ψ₀ :=
  surface_charge_eq_grahame M.ψ M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB M.ψ₀
    M.z_pos M.constants.eCharge_pos M.n_b_pos M.ε_pos M.T_pos M.constants.kB_pos
    M.diff_potential M.diff_deriv M.diff_surface M.pb_eq M.surface_eq
    M.tendsto_potential M.tendsto_deriv

private lemma model_grahame_pos_factors (M : GouyChapmanModel) :
    0 < Real.sqrt (8 * M.ε * M.n_b * M.constants.kB * M.T) ∧
    0 < M.z * M.constants.eCharge / (2 * M.constants.kB * M.T) := by
  have h1 := M.ε_pos
  have h2 := M.n_b_pos
  have h3 := M.constants.kB_pos
  have h4 := M.T_pos
  have h5 := M.z_pos
  have h6 := M.constants.eCharge_pos
  constructor
  · apply Real.sqrt_pos.mpr
    positivity
  · positivity

/-- Surface charge vanishes if and only if the surface potential is zero. -/
theorem surface_charge_eq_zero_iff (M : GouyChapmanModel) :
    M.sigmaS = 0 ↔ M.ψ₀ = 0 := by
  obtain ⟨hsqrt, hb⟩ := model_grahame_pos_factors M
  have h : M.sigmaS = grahameRHS M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB M.ψ₀ := M.surface_charge
  rw [h]
  unfold grahameRHS
  constructor
  · intro hs
    rcases mul_eq_zero.mp hs with h1 | h1
    · exact absurd h1 (ne_of_gt hsqrt)
    · rw [Real.sinh_eq_zero] at h1
      have hkT : (0 : ℝ) < 2 * M.constants.kB * M.T := by
        have h3 := M.constants.kB_pos
        have h4 := M.T_pos
        positivity
      have hkTne : (2 * M.constants.kB * M.T) ≠ 0 := ne_of_gt hkT
      have hmul := congrArg (fun t => t * (2 * M.constants.kB * M.T)) h1
      rw [div_mul_cancel₀ _ hkTne] at hmul
      simp only [zero_mul] at hmul
      have hnum : M.z * M.constants.eCharge * M.ψ₀ = 0 := hmul
      have hze : M.z * M.constants.eCharge ≠ 0 := ne_of_gt (by
        have h5 := M.z_pos
        have h6 := M.constants.eCharge_pos
        positivity)
      exact (mul_eq_zero.mp hnum).resolve_left hze
  · intro h0
    rw [h0]
    simp

/-- Surface charge is positive if and only if the surface potential is positive (same-sign law). -/
theorem surface_charge_pos_iff (M : GouyChapmanModel) :
    0 < M.sigmaS ↔ 0 < M.ψ₀ := by
  obtain ⟨hsqrt, hb⟩ := model_grahame_pos_factors M
  have h : M.sigmaS = grahameRHS M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB M.ψ₀ := M.surface_charge
  rw [h]
  unfold grahameRHS
  rw [mul_pos_iff_of_pos_left hsqrt]
  rw [Real.sinh_pos_iff]
  constructor
  · intro harg
    have heq : M.z * M.constants.eCharge * M.ψ₀ / (2 * M.constants.kB * M.T) =
        (M.z * M.constants.eCharge / (2 * M.constants.kB * M.T)) * M.ψ₀ := by ring
    rw [heq] at harg
    exact (mul_pos_iff_of_pos_left hb).mp harg
  · intro hψ
    have heq : M.z * M.constants.eCharge * M.ψ₀ / (2 * M.constants.kB * M.T) =
        (M.z * M.constants.eCharge / (2 * M.constants.kB * M.T)) * M.ψ₀ := by ring
    rw [heq]
    exact mul_pos hb hψ

/-- Surface charge is negative if and only if the surface potential is negative. -/
theorem surface_charge_neg_iff (M : GouyChapmanModel) :
    M.sigmaS < 0 ↔ M.ψ₀ < 0 := by
  obtain ⟨hsqrt, hb⟩ := model_grahame_pos_factors M
  have h : M.sigmaS = grahameRHS M.z M.constants.eCharge M.n_b M.ε M.T M.constants.kB M.ψ₀ := M.surface_charge
  rw [h]
  unfold grahameRHS
  have hmul : Real.sqrt (8 * M.ε * M.n_b * M.constants.kB * M.T) *
      Real.sinh (M.z * M.constants.eCharge * M.ψ₀ / (2 * M.constants.kB * M.T)) < 0 ↔
      Real.sinh (M.z * M.constants.eCharge * M.ψ₀ / (2 * M.constants.kB * M.T)) < 0 := by
    constructor
    · intro hneg
      by_contra h
      have hpos : 0 ≤ Real.sinh (M.z * M.constants.eCharge * M.ψ₀ / (2 * M.constants.kB * M.T)) := le_of_not_gt h
      have := mul_nonneg (le_of_lt hsqrt) hpos
      linarith
    · intro hs
      exact mul_neg_of_pos_of_neg hsqrt hs
  rw [hmul, Real.sinh_neg_iff]
  have heq : M.z * M.constants.eCharge * M.ψ₀ / (2 * M.constants.kB * M.T) =
      (M.z * M.constants.eCharge / (2 * M.constants.kB * M.T)) * M.ψ₀ := by ring
  rw [heq]
  constructor
  · intro harg
    by_contra h
    have hge : 0 ≤ M.ψ₀ := le_of_not_gt h
    have := mul_nonneg (le_of_lt hb) hge
    linarith
  · intro hψ
    exact mul_neg_of_pos_of_neg hb hψ

/-- The Grahame relation function `ψ₀ ↦ √(8 ε n_b k_B T) sinh(z e ψ₀ / (2 k_B T))` is strictly increasing
in the surface potential `ψ₀` for positive model parameters. -/
theorem grahameRHS_strictMono
    (z e n_b ε T kB : ℝ)
    (hz : 0 < z) (he : 0 < e) (hnb : 0 < n_b) (hε : 0 < ε) (hT : 0 < T) (hkB : 0 < kB) :
    StrictMono (fun ψ₀ => grahameRHS z e n_b ε T kB ψ₀) := by
  intro a b hab
  unfold grahameRHS
  apply mul_lt_mul_of_pos_left _ (Real.sqrt_pos.mpr (by positivity))
  apply Real.sinh_lt_sinh.mpr
  have hb : (0 : ℝ) < z * e / (2 * kB * T) := by positivity
  have heqa : z * e * a / (2 * kB * T) = (z * e / (2 * kB * T)) * a := by ring
  have heqb : z * e * b / (2 * kB * T) = (z * e / (2 * kB * T)) * b := by ring
  rw [heqa, heqb]
  exact mul_lt_mul_of_pos_left hab hb

/-- Odd symmetry of the Grahame relation function in the surface potential. -/
theorem grahameRHS_neg (z e n_b ε T kB ψ₀ : ℝ) :
    grahameRHS z e n_b ε T kB (-ψ₀) = -grahameRHS z e n_b ε T kB ψ₀ := by
  unfold grahameRHS
  have heq : z * e * (-ψ₀) / (2 * kB * T) = -(z * e * ψ₀ / (2 * kB * T)) := by ring
  rw [heq, Real.sinh_neg, mul_neg]

/-- Equilibrium Boltzmann ion densities give diffuse space charge
`ρ(x) = z e (n_+(x) - n_-(x)) = -2 z e n_b sinh(z e ψ(x)/(k_B T))`. -/
theorem spaceChargeDensity_eq (z e n_b T kB ψ : ℝ) :
    spaceChargeDensity z e n_b T kB ψ = -(2 * z * e * n_b) * Real.sinh (z * e * ψ / (kB * T)) := by
  unfold spaceChargeDensity boltzmannCationDensity boltzmannAnionDensity
  rw [Real.sinh_eq]
  ring

/-- Poisson's electrostatic equation `-ε ψ'' = ρ` with Boltzmann diffuse space charge `ρ`
is pointwise equivalent to the card's nonlinear Poisson–Boltzmann equation. -/
theorem poisson_eq_iff_pb_eq (z e n_b ε T kB : ℝ) (ψ : ℝ → ℝ) (x : ℝ) (hε : 0 < ε) :
    -ε * deriv (deriv ψ) x = spaceChargeDensity z e n_b T kB (ψ x) ↔
      deriv (deriv ψ) x = poissonBoltzmannRHS z e n_b ε T kB (ψ x) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  rw [spaceChargeDensity_eq]
  unfold poissonBoltzmannRHS
  constructor
  · intro h
    field_simp
    linear_combination -h
  · intro h
    rw [h]
    field_simp

end

end GOUYCHAP
