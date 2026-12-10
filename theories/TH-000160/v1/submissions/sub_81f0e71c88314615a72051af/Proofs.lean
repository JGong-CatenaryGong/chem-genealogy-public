/-
TH-000160 (VIR) — 齐次势的 Virial 定理：汇总结果与具体实例 / assembled results.

* `virial_theorem` 把理论卡的全部条款收进一个合取式：齐次势 + 精确定态（标度驻定性）
  给出 `2⟨T⟩ = n⟨V⟩`；库仑情形 `n = -1` 给出 `⟨T⟩ = -E`、`⟨V⟩ = 2E`；谐振情形
  `n = 2` 给出 `⟨T⟩ = ⟨V⟩ = E/2`；给势能加非零常数会破坏齐次性，故不能直接套用。
* `harmonicPotential` / `coulombPotential` 是两个具体的齐次势，并证明其齐次次数。
* `nontrivial_*` 是具体数值与实例检查：半离散谐振模型与库仑模型的能量分配、
  驻定性假设非自动成立、非零常数平移破坏齐次性。
-/
import Statements

namespace VIR

open scoped BigOperators

open Filter

open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- 标度路径上平均能量在 `λ = 1` 处的导数（模型层面的 `virialProfile` 导数）。
    Model-level derivative of the mean energy along the scaling path at `λ = 1`. -/
theorem hasDerivAt_scaledEnergy {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℤ} {V : E → ℝ}
    (hV : IsHomogeneous n V) (w : ι → ℝ) (mass : ℝ) (speed : ι → ℝ) (pos : ι → E) :
    HasDerivAt (fun lam => totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos))
      ((n : ℝ) * potentialEnergy w V pos - 2 * kineticEnergy w mass speed) 1 := by
  have hev : (fun lam => totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos))
      =ᶠ[𝓝 1]
        (virialProfile n (kineticEnergy w mass speed) (potentialEnergy w V pos)) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
    exact totalEnergy_scale hV hlam w mass speed pos
  exact hev.hasDerivAt_iff.mpr (hasDerivAt_virialProfile n _ _)

/-- 剖面在 `λ = 1` 处回到总能量 `E = ⟨T⟩ + ⟨V⟩`。
    At `λ = 1` the scaling profile reduces to `E = ⟨T⟩ + ⟨V⟩`. -/
theorem virialProfile_one (n : ℤ) (T V : ℝ) : virialProfile n T V 1 = T + V := by
  unfold virialProfile
  simp

/-- 主定理：齐次势与精确定态（标度驻定性）给出 Virial 恒等式 `2⟨T⟩ = n⟨V⟩`，
    其库仑（`n = -1`）与谐振（`n = 2`）特例给出能量分配，且给势能加非零常数
    破坏同一齐次性，因此该关系不能被无条件套用。
    Main theorem: a homogeneous potential and an exact stationary state (scale
    stationarity) give `2⟨T⟩ = n⟨V⟩`; the Coulomb (`n = -1`) and harmonic
    (`n = 2`) cases give the energy partitions; adding a nonzero constant to the
    potential destroys that homogeneity, so the relation cannot be applied blindly. -/
theorem virial_theorem {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℤ} {V : E → ℝ} (hV : IsHomogeneous n V)
    {w : ι → ℝ} {mass : ℝ} {speed : ι → ℝ} {pos : ι → E}
    (hstat : ScaleStationary w mass speed V pos) :
    (2 * kineticEnergy w mass speed = (n : ℝ) * potentialEnergy w V pos) ∧
      (n = -1 → kineticEnergy w mass speed = -totalEnergy w mass speed V pos ∧
        potentialEnergy w V pos = 2 * totalEnergy w mass speed V pos) ∧
      (n = 2 → kineticEnergy w mass speed = potentialEnergy w V pos ∧
        kineticEnergy w mass speed = totalEnergy w mass speed V pos / 2) ∧
      (n ≠ 0 → ∀ c : ℝ, c ≠ 0 → ¬ IsHomogeneous n (fun x => V x + c)) := by
  refine ⟨virial_identity hV hstat, ?_, ?_, ?_⟩
  · rintro rfl
    exact coulomb_energy_partition hV hstat
  · rintro rfl
    exact harmonic_energy_partition hV hstat
  · exact fun hn c hc => add_const_not_homogeneous hV hn c hc

/-! ### 具体的齐次势 / Concrete homogeneous potentials -/

/-- 谐振势 `V(x) = k x^2 / 2`（`n = 2`）。
    Harmonic potential `V(x) = k x^2 / 2`, of degree `n = 2`. -/
noncomputable def harmonicPotential (k : ℝ) : ℝ → ℝ := fun x => k * x ^ 2 / 2

/-- 谐振势是二次齐次的。
    The harmonic potential is homogeneous of degree two. -/
theorem harmonicPotential_homogeneous (k : ℝ) : IsHomogeneous 2 (harmonicPotential k) := by
  intro lam hlam x
  unfold harmonicPotential
  rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
  field_simp
  ring

/-- 一维库仑势 `V(x) = -k / x`（`n = -1`；`x = 0` 取 Lean 的除零值 `0`，齐次性仍成立）。
    One-dimensional Coulomb potential `V(x) = -k / x`, of degree `n = -1`
    (at `x = 0` Lean's junk value `0` is used and homogeneity still holds). -/
noncomputable def coulombPotential (k : ℝ) : ℝ → ℝ := fun x => -k / x

/-- 一维库仑势是 `-1` 次齐次的。
    The one-dimensional Coulomb potential is homogeneous of degree `-1`. -/
theorem coulombPotential_homogeneous (k : ℝ) : IsHomogeneous (-1) (coulombPotential k) := by
  intro lam hlam x
  unfold coulombPotential
  simp only [smul_eq_mul]
  have hp : lam ^ (-1 : ℤ) = lam⁻¹ := by
    rw [show (-1 : ℤ) = -(1 : ℤ) by norm_num, zpow_neg, zpow_one]
  rw [hp]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp

/-! ### 谐振模型的具体实例 / Concrete harmonic instance -/

/-- 半离散谐振模型（两点等权、`m = 1`、速率 `1`、位置 `±1`、`k = 1`）的均值：`⟨T⟩ = ⟨V⟩ = 1/2`。
    Means of the two-point harmonic model with equal weights, `m = 1`, unit
    speeds, positions `±1` and `k = 1`: `⟨T⟩ = ⟨V⟩ = 1/2`. -/
theorem nontrivial_harmonic_means :
    kineticEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (fun _ => 1) = 1 / 2 ∧
      potentialEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) (harmonicPotential 1) ![1, -1] = 1 / 2 := by
  constructor
  · unfold kineticEnergy
    rw [Fin.sum_univ_two]
    norm_num
  · unfold potentialEnergy harmonicPotential
    rw [Fin.sum_univ_two]
    norm_num

/-- 该谐振构型满足标度驻定性：`dE/dλ|_{λ=1} = 2⟨V⟩ - 2⟨T⟩ = 0`。
    This harmonic configuration is scale stationary:
    `dE/dλ|_{λ=1} = 2⟨V⟩ - 2⟨T⟩ = 0`. -/
theorem nontrivial_harmonic_stationary :
    ScaleStationary (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (fun _ => 1) (harmonicPotential 1) ![1, -1] := by
  have h := hasDerivAt_scaledEnergy (harmonicPotential_homogeneous 1)
    (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (fun _ => 1) ![1, -1]
  obtain ⟨hT, hV⟩ := nontrivial_harmonic_means
  rw [hT, hV] at h
  norm_num at h
  simpa [ScaleStationary] using h

/-- 谐振模型的能量分配：`⟨T⟩ = ⟨V⟩` 且 `⟨T⟩ = E/2`（能量均分）。
    Energy partition of the harmonic model: `⟨T⟩ = ⟨V⟩` and `⟨T⟩ = E/2`. -/
theorem nontrivial_harmonic_equipartition :
    kineticEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (fun _ => 1)
        = potentialEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) (harmonicPotential 1) ![1, -1] ∧
      kineticEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (fun _ => 1)
        = totalEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) 1 (fun _ => 1) (harmonicPotential 1) ![1, -1] / 2 :=
  harmonic_energy_partition (harmonicPotential_homogeneous 1) nontrivial_harmonic_stationary

/-! ### 库仑模型的具体实例 / Concrete Coulomb instance -/

/-- 半离散库仑模型（权重 `3/4, 1/4`、`m = 1`、速率 `1`、位置 `±1`、`k = 2`）的均值：
    `⟨T⟩ = 1/2`、`⟨V⟩ = -1`。
    Means of the two-point Coulomb model with weights `3/4, 1/4`, `m = 1`, unit
    speeds, positions `±1` and `k = 2`: `⟨T⟩ = 1/2`, `⟨V⟩ = -1`. -/
theorem nontrivial_coulomb_means :
    kineticEnergy ![((3 : ℝ) / 4), 1 / 4] 1 (fun _ => 1) = 1 / 2 ∧
      potentialEnergy ![((3 : ℝ) / 4), 1 / 4] (coulombPotential 2) ![1, -1] = -1 := by
  constructor
  · unfold kineticEnergy
    rw [Fin.sum_univ_two]
    norm_num
  · unfold potentialEnergy coulombPotential
    rw [Fin.sum_univ_two]
    norm_num

/-- 该库仑构型满足标度驻定性：`dE/dλ|_{λ=1} = (-1)⟨V⟩ - 2⟨T⟩ = 1 - 1 = 0`。
    This Coulomb configuration is scale stationary:
    `dE/dλ|_{λ=1} = (-1)⟨V⟩ - 2⟨T⟩ = 1 - 1 = 0`. -/
theorem nontrivial_coulomb_stationary :
    ScaleStationary ![((3 : ℝ) / 4), 1 / 4] 1 (fun _ => 1) (coulombPotential 2) ![1, -1] := by
  have h := hasDerivAt_scaledEnergy (coulombPotential_homogeneous 2)
    ![((3 : ℝ) / 4), 1 / 4] 1 (fun _ => 1) ![1, -1]
  obtain ⟨hT, hV⟩ := nontrivial_coulomb_means
  rw [hT, hV] at h
  norm_num at h
  simpa [ScaleStationary] using h

/-- 库仑模型的能量分配：`⟨T⟩ = -E` 且 `⟨V⟩ = 2E`。
    Energy partition of the Coulomb model: `⟨T⟩ = -E` and `⟨V⟩ = 2E`. -/
theorem nontrivial_coulomb_partition :
    kineticEnergy ![((3 : ℝ) / 4), 1 / 4] 1 (fun _ => 1)
        = -totalEnergy ![((3 : ℝ) / 4), 1 / 4] 1 (fun _ => 1) (coulombPotential 2) ![1, -1] ∧
      potentialEnergy ![((3 : ℝ) / 4), 1 / 4] (coulombPotential 2) ![1, -1]
        = 2 * totalEnergy ![((3 : ℝ) / 4), 1 / 4] 1 (fun _ => 1) (coulombPotential 2) ![1, -1] :=
  coulomb_energy_partition (coulombPotential_homogeneous 2) nontrivial_coulomb_stationary

/-! ### 非平凡性与适用域检查 / Nontriviality and scope checks -/

/-- 驻定性假设不是自动成立的：`n = 2, ⟨T⟩ = 1, ⟨V⟩ = 2` 的剖面在 `λ = 1` 处
    导数非零，且恒等式 `2⟨T⟩ = 2⟨V⟩` 在此失效。
    Stationarity is not automatic: for `n = 2, ⟨T⟩ = 1, ⟨V⟩ = 2` the profile has
    nonzero derivative at `λ = 1` and the identity `2⟨T⟩ = 2⟨V⟩` fails there. -/
theorem nontrivial_stationarity_not_automatic :
    ¬ IsStationaryScale 2 1 2 ∧ ¬ (2 * (1 : ℝ) = (2 : ℝ) * 2) := by
  constructor
  · intro h
    have huniq := (hasDerivAt_virialProfile 2 1 2).unique h
    norm_num at huniq
  · norm_num

/-- 非零常数平移破坏齐次性（谐振势的具体情形）：`x ↦ x^2/2 + 1` 不是二次齐次的。
    A nonzero constant shift destroys homogeneity (concrete harmonic case):
    `x ↦ x^2/2 + 1` is not homogeneous of degree two. -/
theorem nontrivial_shift_breaks_homogeneity :
    ¬ IsHomogeneous 2 (fun x : ℝ => harmonicPotential 1 x + 1) :=
  add_const_not_homogeneous (harmonicPotential_homogeneous 1) (by norm_num) 1 (by norm_num)

/-- 归一化权重下常数平移只平移平均值：`⟨V + c⟩ = ⟨V⟩ + c`（库仑例 `c = 1`）。
    With normalized weights a constant shift only shifts the mean:
    `⟨V + c⟩ = ⟨V⟩ + c` (Coulomb example with `c = 1`). -/
theorem nontrivial_shifted_mean :
    potentialEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun x => coulombPotential 2 x + 1) ![1, -1]
      = potentialEnergy (fun _ : Fin 2 => (1 / 2 : ℝ)) (coulombPotential 2) ![1, -1] + 1 :=
  StateWeights.potentialEnergy_shift
    ⟨fun _ : Fin 2 => (1 / 2 : ℝ), fun _ => by norm_num, by
      rw [Fin.sum_univ_two]; norm_num⟩ (coulombPotential 2) 1 ![1, -1]

end VIR
