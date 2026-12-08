/-
  ChemRelation — proofs for the relation between
  TH-000057 Koopmans' Theorem and TH-000071 Electron Density and the
  Electrostatic (Feynman) Theorem.

  【中文】本文件证明共享模型中的密度与能量组合：
  * 右端 `slater_density_from_orbitals` 给出的单行列式密度等于占据轨道
    `|φ_i|²` 之和；
  * 左端 `koopmans_ionization` 给出的冻结电离能等于 `-ε_k`；
  * 移去轨道 `k` 后，密度恰好减少 `|φ_k|²`，电子数从 `m+2` 变为 `m+1`；
  * 右端 `electronicGradient` 的差等于被移去轨道密度的电子梯度（线性性）。

  这些引理把两侧的具体声明组合在同一个冻结轨道单行列式模型上。没有
  `sorry`、`admit`、自定义公理、`native_decide` 或 `unsafe`。

  【English】This file proves the density/energy composition in the shared
  model:
  * the single-determinant density from the right endpoint's
    `slater_density_from_orbitals` equals the sum of the occupied orbital
    densities `|φ_i|²`;
  * the left endpoint's `koopmans_ionization` gives the frozen ionization
    energy `-ε_k`;
  * removing orbital `k` lowers the density by exactly `|φ_k|²` and the
    electron count from `m+2` to `m+1`;
  * the difference of the right endpoint's `electronicGradient` is the
    electronic gradient of the removed orbital density (linearity).

  These lemmas compose the concrete declarations of both endpoints on the
  same frozen-orbital single-determinant model.  No `sorry`, `admit`, custom
  axiom, `native_decide` or `unsafe` is used.
-/
import Definitions
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Metric
open scoped BigOperators ComplexConjugate

namespace ChemRelation
namespace FrozenSingleDeterminant

/-! ### Integrability and the Slater density -/

/-- 【中文】正交归一轨道 `φ_i` 的模平方可积。

[English] The squared modulus of an orthonormal orbital `φ_i` is integrable. -/
lemma integrable_normSq (M : FrozenSingleDeterminant) (i : Fin (M.m + 2)) :
    Integrable (fun x => Complex.normSq (M.φ i x)) M.μ := by
  have h := M.hint i i
  have h' : Integrable (fun x => ((Complex.normSq (M.φ i x) : ℝ) : ℂ)) M.μ := by
    simpa only [Complex.normSq_eq_conj_mul_self] using h
  exact (Integrable.iff_ofReal (μ := M.μ) (𝕜 := ℂ)
    (f := fun x => Complex.normSq (M.φ i x))).mpr h'

/-- 【中文】右端单行列式密度公式：`N * ∫ |det|² / N! = ∑_i |φ_i(x)|²`。

[English] The right endpoint's single-determinant density formula:
`N * ∫ |det|² / N! = ∑_i |φ_i(x)|²`. -/
theorem slaterDensity_eq_orbitalSum (M : FrozenSingleDeterminant) (x : EDEN.Point) :
    M.slaterDensity x = ∑ i, Complex.normSq (M.φ i x) := by
  letI : SigmaFinite M.μ := M.sigmaFinite
  unfold FrozenSingleDeterminant.slaterDensity
  exact EDEN.slater_density_from_orbitals M.μ M.φ M.hint M.hov x

/-- 【中文】离子轨道族的积分可积性。

[English] Integrability of the ion orbital family. -/
lemma ionOrbitals_hint (M : FrozenSingleDeterminant) (k : Fin (M.m + 2)) :
    ∀ i j, Integrable (fun y =>
      conj (M.ionOrbitals k i y) * M.ionOrbitals k j y) M.μ := by
  intro i j
  exact M.hint (Fin.succAbove k i) (Fin.succAbove k j)

/-- 【中文】离子轨道族的正交归一性。

[English] Orthonormality of the ion orbital family. -/
lemma ionOrbitals_hov (M : FrozenSingleDeterminant) (k : Fin (M.m + 2)) :
    ∀ i j, (∫ y, conj (M.ionOrbitals k i y) * M.ionOrbitals k j y ∂M.μ) =
      if i = j then (1 : ℂ) else 0 := by
  intro i j
  have h := M.hov (Fin.succAbove k i) (Fin.succAbove k j)
  simpa [FrozenSingleDeterminant.ionOrbitals,
    Fin.succAbove_right_injective.eq_iff] using h

/-- 【中文】离子密度等于中性密度减去被移去轨道 `k` 的密度。

[English] The ion density equals the neutral density minus the density of the
removed orbital `k`. -/
theorem ionSlaterDensity_eq_sum_erase (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) (x : EDEN.Point) :
    M.ionSlaterDensity k x =
      ∑ i ∈ (Finset.univ.erase k), Complex.normSq (M.φ i x) := by
  letI : SigmaFinite M.μ := M.sigmaFinite
  unfold FrozenSingleDeterminant.ionSlaterDensity FrozenSingleDeterminant.ionOrbitals
  have hmain := EDEN.slater_density_from_orbitals M.μ
    (fun i => M.φ (Fin.succAbove k i)) (ionOrbitals_hint M k) (ionOrbitals_hov M k) x
  rw [hmain]
  have hsum : (∑ i : Fin (M.m + 1), Complex.normSq (M.φ (Fin.succAbove k i) x))
      = ∑ i ∈ Finset.univ.image (Fin.succAbove k), Complex.normSq (M.φ i x) := by
    rw [Finset.sum_image]
    intro i _ j _ hij
    exact Fin.succAbove_right_injective hij
  rw [hsum, Fin.image_succAbove_univ, Finset.compl_eq_univ_sdiff,
    Finset.sdiff_singleton_eq_erase]

theorem ionSlaterDensity_eq_neutral_sub_orbital (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) (x : EDEN.Point) :
    M.ionSlaterDensity k x = M.slaterDensity x - Complex.normSq (M.φ k x) := by
  rw [slaterDensity_eq_orbitalSum, ionSlaterDensity_eq_sum_erase]
  have hk : k ∈ (Finset.univ : Finset (Fin (M.m + 2))) := Finset.mem_univ k
  have h := Finset.add_sum_erase (Finset.univ : Finset (Fin (M.m + 2)))
    (fun i => Complex.normSq (M.φ i x)) hk
  linarith

/-! ### Mass normalisation -/

/-- 【中文】每个正交归一轨道的模平方积分等于 1。

[English] The integral of the squared modulus of each orthonormal orbital is 1. -/
lemma integral_normSq (M : FrozenSingleDeterminant) (i : Fin (M.m + 2)) :
    (∫ x, Complex.normSq (M.φ i x) ∂M.μ) = 1 := by
  have h := M.hov i i
  have h1 : (∫ x, conj (M.φ i x) * M.φ i x ∂M.μ) = (1 : ℂ) := by
    simpa using h
  have hpoint : ∀ x, Complex.normSq (M.φ i x) =
      (conj (M.φ i x) * M.φ i x).re := by
    intro x
    rw [← Complex.normSq_eq_conj_mul_self]
    simp
  calc
    (∫ x, Complex.normSq (M.φ i x) ∂M.μ)
        = ∫ x, (conj (M.φ i x) * M.φ i x).re ∂M.μ := by
          apply integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = (∫ x, conj (M.φ i x) * M.φ i x ∂M.μ).re :=
          integral_re (M.hint i i)
    _ = 1 := by rw [h1]; simp

/-- 【中文】中性单行列式密度积分等于电子数 `m + 2`。

[English] The neutral single-determinant density integrates to `m + 2`
electrons. -/
theorem integral_slaterDensity (M : FrozenSingleDeterminant) :
    (∫ x, M.slaterDensity x ∂M.μ) = (M.m + 2 : ℝ) := by
  have hfun : M.slaterDensity = fun x => ∑ i, Complex.normSq (M.φ i x) := by
    funext x
    exact slaterDensity_eq_orbitalSum M x
  rw [hfun]
  rw [integral_finsetSum (Finset.univ : Finset (Fin (M.m + 2)))
    (fun i _ => integrable_normSq M i)]
  simp [integral_normSq]

/-- 【中文】离子单行列式密度积分等于电子数 `m + 1`。

[English] The ion single-determinant density integrates to `m + 1` electrons. -/
theorem integral_ionSlaterDensity (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) :
    (∫ x, M.ionSlaterDensity k x ∂M.μ) = (M.m + 1 : ℝ) := by
  have hfun : M.ionSlaterDensity k = fun x =>
      ∑ i ∈ (Finset.univ.erase k), Complex.normSq (M.φ i x) := by
    funext x
    exact ionSlaterDensity_eq_sum_erase M k x
  rw [hfun]
  rw [integral_finsetSum (Finset.univ.erase k)
    (fun i _ => integrable_normSq M i)]
  simp [integral_normSq]

/-! ### The normalised determinant and EDEN's `electronDensity` -/

/-- 【中文】归一化因子 `(√(N!))⁻¹` 的模平方等于 `(N!)⁻¹`。

[English] The squared modulus of the normalisation factor `(√(N!))⁻¹`
equals `(N!)⁻¹`. -/
lemma normSq_normalization (N : ℕ) :
    Complex.normSq ((Real.sqrt (N.factorial : ℝ) : ℂ)⁻¹) =
      ((N.factorial : ℝ))⁻¹ := by
  have hpos : (0 : ℝ) < (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  rw [Complex.normSq_eq_norm_sq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [inv_pow, Real.sq_sqrt hpos.le]

/-- 【中文】右端 `electronDensity` 作用于归一化 Slater 行列式时，恰好给出
`N * ∫ |det|² / N!`。这是把右端抽象密度定义与 `slater_density_from_orbitals`
连接起来的关键引理。

[English] Applied to a normalised Slater determinant, the right endpoint's
`electronDensity` is exactly `N * ∫ |det|² / N!`.  This is the key lemma
connecting the right endpoint's abstract density definition with
`slater_density_from_orbitals`. -/
lemma electronDensity_normalizedOrbitals {n : ℕ}
    (μ : Measure EDEN.Point) [SigmaFinite μ]
    (φ : Fin (n + 1) → EDEN.Point → ℂ) (x : EDEN.Point) :
    EDEN.electronDensity (n + 1) (Measure.pi (fun _ => μ))
      (fun z : EDEN.Point × (Fin n → EDEN.Point) =>
        ((Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹) *
          (EDEN.orbitalMatrix φ z.1 z.2).det) x =
      ((n + 1 : ℕ) : ℝ) *
        (∫ y : Fin n → EDEN.Point,
          Complex.normSq (EDEN.orbitalMatrix φ x y).det
          ∂Measure.pi (fun _ => μ)) /
        ((n + 1).factorial : ℝ) := by
  have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hnorm (y : Fin n → EDEN.Point) :
      ‖((Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹ *
          (EDEN.orbitalMatrix φ x y).det)‖ ^ 2 =
        (((n + 1).factorial : ℝ)⁻¹) *
          Complex.normSq (EDEN.orbitalMatrix φ x y).det := by
    rw [norm_mul, mul_pow]
    rw [show ‖((Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹)‖ ^ 2 =
        (((n + 1).factorial : ℝ)⁻¹) by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [inv_pow, Real.sq_sqrt hfac.le]]
    rw [Complex.normSq_eq_norm_sq]
  unfold EDEN.electronDensity
  simp_rw [hnorm]
  rw [integral_const_mul]
  ring

/-- 【中文】中性归一化行列式的 `electronDensity` 等于 `slaterDensity`。

[English] The `electronDensity` of the normalised neutral determinant equals
`slaterDensity`. -/
theorem electronDensity_normalizedNeutral (M : FrozenSingleDeterminant)
    (x : EDEN.Point) :
    EDEN.electronDensity (M.m + 2) (Measure.pi (fun _ => M.μ))
      M.normalizedNeutralWavefunction x = M.slaterDensity x := by
  letI : SigmaFinite M.μ := M.sigmaFinite
  unfold FrozenSingleDeterminant.normalizedNeutralWavefunction
  simpa [FrozenSingleDeterminant.slaterDensity, Nat.add_assoc] using
    electronDensity_normalizedOrbitals (n := M.m + 1) M.μ M.φ x

/-- 【中文】离子归一化行列式的 `electronDensity` 等于 `ionSlaterDensity`。

[English] The `electronDensity` of the normalised ion determinant equals
`ionSlaterDensity`. -/
theorem electronDensity_normalizedIon (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) (x : EDEN.Point) :
    EDEN.electronDensity (M.m + 1) (Measure.pi (fun _ => M.μ))
      (M.normalizedIonWavefunction k) x = M.ionSlaterDensity k x := by
  letI : SigmaFinite M.μ := M.sigmaFinite
  unfold FrozenSingleDeterminant.normalizedIonWavefunction
  simpa [FrozenSingleDeterminant.ionSlaterDensity] using
    electronDensity_normalizedOrbitals (n := M.m) M.μ (M.ionOrbitals k) x

/-! ### Force-gradient linearity -/

/-- 【中文】右端 `electronicGradient` 对密度是线性的。因此中性态与离子态的
电子梯度之差，正好等于被移去轨道密度 `|φ_k|²` 的电子梯度。该结论只使用
右端梯度的定义与积分线性性；它不声称两种态各自满足 Feynman 力平衡，后者的
平衡条件仍由右端 `density_force_balance` 的假设给出。

[English] The right endpoint's `electronicGradient` is linear in the density.
Hence the difference between the neutral and ion electronic gradients is
exactly the electronic gradient of the removed orbital density `|φ_k|²`.
This uses only the definition of the right gradient and linearity of the
integral; it does not assert that the two states individually satisfy the
Feynman force balance, whose hypotheses remain those of the right endpoint's
`density_force_balance`. -/
theorem forceDifference_eq_removedOrbital (M : FrozenSingleDeterminant)
    (k : Fin (M.m + 2)) (Z : ℝ) (R v : EDEN.Point)
    (hN : Integrable (fun x => M.slaterDensity x *
      EDEN.coulombDirection (R - x) v) volume)
    (hI : Integrable (fun x => M.ionSlaterDensity k x *
      EDEN.coulombDirection (R - x) v) volume) :
    EDEN.electronicGradient (fun x => M.slaterDensity x) Z R v -
      EDEN.electronicGradient (fun x => M.ionSlaterDensity k x) Z R v =
    EDEN.electronicGradient (fun x => Complex.normSq (M.φ k x)) Z R v := by
  unfold EDEN.electronicGradient
  rw [← mul_sub, ← integral_sub hN hI]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [ionSlaterDensity_eq_neutral_sub_orbital]
  ring

/-! ### A concrete non-empty model on `ℝ³` -/

/-- 【中文】点 `(2,0,0)`。 [English] The point `(2,0,0)`. -/
noncomputable def shiftPoint : EDEN.Point :=
  (2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

lemma shiftPoint_dist : dist (0 : EDEN.Point) shiftPoint = 2 := by
  rw [dist_eq_norm, zero_sub, norm_neg]
  change ‖(2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 by simp]
  norm_num

/-- 【中文】单位球上的归一化指示函数轨道。

[English] A normalised indicator orbital on the unit ball centred at `c`. -/
noncomputable def ballOrbital (c : EDEN.Point) : EDEN.Point → ℂ :=
  (Metric.ball c 1).indicator
    (fun _ => (Real.sqrt (volume.real (Metric.ball c 1))⁻¹ : ℂ))

lemma ballOrbital_integrable (c : EDEN.Point) :
    Integrable (fun x => conj (ballOrbital c x) * ballOrbital c x) volume := by
  let B := Metric.ball c 1
  let m := volume.real B
  have hB : MeasurableSet B := measurableSet_ball
  have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hconst : IntegrableOn
      (fun _ : EDEN.Point => conj ((Real.sqrt m⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt m⁻¹ : ℝ) : ℂ)) B volume := integrableOn_const hfin
  have hEq : (fun x => conj (ballOrbital c x) * ballOrbital c x) =
      B.indicator (fun _ => conj ((Real.sqrt m⁻¹ : ℝ) : ℂ) *
        ((Real.sqrt m⁻¹ : ℝ) : ℂ)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [ballOrbital, B, m, hx]
  rw [hEq]
  exact hconst.integrable_indicator hB

lemma ballOrbital_const_sq (m : ℝ) (hm : 0 ≤ m) :
    conj ((Real.sqrt m⁻¹ : ℝ) : ℂ) * ((Real.sqrt m⁻¹ : ℝ) : ℂ) =
      (m⁻¹ : ℂ) := by
  have hreal : Real.sqrt m⁻¹ * Real.sqrt m⁻¹ = m⁻¹ := by
    rw [← sq, Real.sq_sqrt (inv_nonneg.mpr hm)]
  calc
    conj ((Real.sqrt m⁻¹ : ℝ) : ℂ) * ((Real.sqrt m⁻¹ : ℝ) : ℂ)
        = ((Real.sqrt m⁻¹ * Real.sqrt m⁻¹ : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    _ = (m⁻¹ : ℂ) := by rw [hreal]; simp

lemma ballOrbital_integral (c : EDEN.Point) :
    (∫ x, conj (ballOrbital c x) * ballOrbital c x ∂volume) = 1 := by
  let B := Metric.ball c 1
  let m := volume.real B
  have hB : MeasurableSet B := measurableSet_ball
  have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < m :=
    ENNReal.toReal_pos (measure_ball_pos volume c zero_lt_one).ne' hfin
  have hsq := ballOrbital_const_sq m hpos.le
  have hpoint : ∀ x, conj (ballOrbital c x) * ballOrbital c x =
      B.indicator (fun _ => (m⁻¹ : ℂ)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [show ballOrbital c x = ((Real.sqrt m⁻¹ : ℝ) : ℂ) by
        simp [ballOrbital, B, m, hx]]
      rw [show B.indicator (fun _ => (m⁻¹ : ℂ)) x = (m⁻¹ : ℂ) by simp [hx]]
      exact hsq
    · simp [ballOrbital, B, m, hx]
  calc
    (∫ x, conj (ballOrbital c x) * ballOrbital c x ∂volume)
        = ∫ x, B.indicator (fun _ => (m⁻¹ : ℂ)) x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          exact hpoint x
    _ = (m : ℂ) * (m⁻¹ : ℂ) := by
          rw [integral_indicator hB, setIntegral_const]
          simp [m]
    _ = 1 := by field_simp [hpos.ne']

/-- 【中文】球 `c` 与球 `d` 不交时，两个指示轨道的乘积几乎处处为零。

[English] When the balls `c` and `d` are disjoint, the product of the two
indicator orbitals vanishes almost everywhere. -/
lemma ballOrbital_ae_zero_of_disjoint {c d : EDEN.Point}
    (hdisj : Disjoint (Metric.ball c 1) (Metric.ball d 1)) :
    (fun x => conj (ballOrbital c x) * ballOrbital d x) =ᵐ[volume] 0 := by
  filter_upwards with x
  by_cases hc : x ∈ Metric.ball c 1
  · have hd : x ∉ Metric.ball d 1 := fun hd => hdisj.le_bot ⟨hc, hd⟩
    simp [ballOrbital, hc, hd]
  · simp [ballOrbital, hc]

lemma ballOrbital_integrable_pair {c d : EDEN.Point}
    (hdisj : Disjoint (Metric.ball c 1) (Metric.ball d 1)) :
    Integrable (fun x => conj (ballOrbital c x) * ballOrbital d x) volume :=
  (integrable_zero EDEN.Point ℂ volume).congr
    (ballOrbital_ae_zero_of_disjoint hdisj).symm

lemma ballOrbital_integral_pair {c d : EDEN.Point}
    (hdisj : Disjoint (Metric.ball c 1) (Metric.ball d 1)) :
    (∫ x, conj (ballOrbital c x) * ballOrbital d x ∂volume) = 0 :=
  integral_eq_zero_of_ae (ballOrbital_ae_zero_of_disjoint hdisj)

lemma ballDisjoint : Disjoint (Metric.ball (0 : EDEN.Point) 1)
    (Metric.ball shiftPoint 1) := by
  apply ball_disjoint_ball
  rw [shiftPoint_dist]
  norm_num

/-- 【中文】两轨道具体模型使用的轨道族。 [English] Orbital family of the
concrete two-orbital model. -/
noncomputable def ballPhi : Fin 2 → EDEN.Point → ℂ :=
  fun i => if i = 0 then ballOrbital 0 else ballOrbital shiftPoint

lemma ballPhi_zero : ballPhi 0 = ballOrbital 0 := by simp [ballPhi]
lemma ballPhi_one : ballPhi 1 = ballOrbital shiftPoint := by simp [ballPhi]

/-- 【中文】`ℝ³` 上两个不交单位球指示函数构成的具体冻结单行列式模型；
左端使用 `Koopmans.demoW`，因此能量部分是显式的非零数值模型。

[English] Concrete frozen single-determinant model on `ℝ³` built from two
indicator orbitals on disjoint unit balls; the left endpoint uses
`Koopmans.demoW`, so the energy part is an explicit non-zero numerical model. -/
noncomputable def ballModel : FrozenSingleDeterminant where
  m := 0
  μ := volume
  sigmaFinite := inferInstance
  φ := ballPhi
  hint := by
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [ballPhi_zero] using ballOrbital_integrable (0 : EDEN.Point)
    · simpa [ballPhi_zero, ballPhi_one] using
        ballOrbital_integrable_pair ballDisjoint
    · simpa [ballPhi_zero, ballPhi_one] using
        ballOrbital_integrable_pair ballDisjoint.symm
    · simpa [ballPhi_one] using ballOrbital_integrable shiftPoint
  hov := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [ballPhi_zero, ballOrbital_integral]
    · simp [ballPhi_zero, ballPhi_one, ballOrbital_integral_pair ballDisjoint]
    · simp [ballPhi_zero, ballPhi_one, ballOrbital_integral_pair ballDisjoint.symm]
    · simp [ballPhi_one, ballOrbital_integral]
  W := Koopmans.demoW

/-- 【中文】具体模型上的 Koopmans 能量数值见证：冻结电离能为 `-5`，中性
HF 能量为 `6`，冻结离子能量为 `1`。

[English] Numerical Koopmans-energy witness on the concrete model: the frozen
ionization energy is `-5`, the neutral HF energy is `6`, and the frozen ion
energy is `1`. -/
theorem ballModel_energy :
    Koopmans.ionizationEnergyFrozen ballModel.W ballModel.neutralOccupation 1 = -5 ∧
    Koopmans.hfEnergy ballModel.W ballModel.neutralOccupation = 6 ∧
    Koopmans.hfEnergy ballModel.W
      (Koopmans.removeOccupation ballModel.neutralOccupation 1) = 1 := by
  constructor
  · change Koopmans.ionizationEnergyFrozen Koopmans.demoW Koopmans.demoN 1 = -5
    unfold Koopmans.ionizationEnergyFrozen
    exact Koopmans.demo_ionization
  constructor
  · change Koopmans.hfEnergy Koopmans.demoW Koopmans.demoN = 6
    exact Koopmans.demo_energy_values.1
  · change Koopmans.hfEnergy Koopmans.demoW
      (Koopmans.removeOccupation Koopmans.demoN 1) = 1
    exact Koopmans.demo_energy_values.2

end FrozenSingleDeterminant
end ChemRelation
