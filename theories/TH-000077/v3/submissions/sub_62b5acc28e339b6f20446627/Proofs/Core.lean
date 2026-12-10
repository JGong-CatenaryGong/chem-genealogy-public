/-
  Theory TH-000077 — Harmonic Normal Modes and Zero-Point Energy
  Core proof module.

  Contains the derivations behind the public results of `Statements.lean`:

  * mass weighting: `HARMVIB.massWeightedHessian_eq_factor` and
    `HARMVIB.massWeightedHessian_symm`;
  * frequency conversion: `HARMVIB.wavenumber_eq_harmonicFrequency_div_c`,
    `HARMVIB.harmonicFrequency_nonneg`, `HARMVIB.wavenumber_nonneg`;
  * zero-point energy: `HARMVIB.zpeAngular_eq_sum_half_quantum`,
    `HARMVIB.zpeAngular_eq_zpeWavenumber`,
    `HARMVIB.zpeAngular_subset_of_rigid`, `HARMVIB.zpe_harmonic_sum`,
    `HARMVIB.zpeAngular_nonneg`, `HARMVIB.zpeAngular_mono`,
    `HARMVIB.zpeAngular_pos_of_pos_mode`, `HARMVIB.zpe_spectrum_dual_form`;
  * degree-of-freedom counting: `HARMVIB.nRigid_nonlinear`,
    `HARMVIB.nRigid_linear`, `HARMVIB.nModes_nonlinear`,
    `HARMVIB.nModes_linear`, `HARMVIB.dof_decomposition`,
    `HARMVIB.nModes_linear_eq_nonlinear_add_one`;
  * spectrum: `HARMVIB.eig_eq_zero_iff_omega_eq_zero`.

  理论卡 TH-000077 —— 谐振简正模式与零点能，核心证明模块。

  包含 `Statements.lean` 中公开结果背后的推导：质量加权
  （`HARMVIB.massWeightedHessian_eq_factor`、`HARMVIB.massWeightedHessian_symm`）、
  频率换算（`HARMVIB.wavenumber_eq_harmonicFrequency_div_c` 等）、零点能
  （`HARMVIB.zpeAngular_eq_zpeWavenumber`、`HARMVIB.zpe_harmonic_sum` 等）、
  自由度计数（`HARMVIB.dof_decomposition` 等）以及谱的零点刻画
  （`HARMVIB.eig_eq_zero_iff_omega_eq_zero`）。
-/
import Definitions

namespace HARMVIB

open ChemLean.Kernel

/-! ### Mass weighting -/

/-- The mass weighting factorizes: `D_{ia,jb} = m_i^{-1/2} m_j^{-1/2} ∂²U/∂x_ia∂x_jb`.

    质量加权因子可分解为 `m_i^{-1/2} m_j^{-1/2}`。 -/
theorem massWeightedHessian_eq_factor (M : Model) (i : Fin M.nAtoms) (a : Axis)
    (j : Fin M.nAtoms) (b : Axis) :
    massWeightedHessian M i a j b =
      (1 / Real.sqrt (M.mass i)) * (1 / Real.sqrt (M.mass j)) * M.hessian i a j b := by
  unfold massWeightedHessian
  have hi : 0 ≤ M.mass i := le_of_lt (M.mass_pos i)
  rw [Real.sqrt_mul hi (M.mass j), ← one_div_mul_one_div]

/-- The mass-weighted Hessian inherits the symmetry of the Cartesian Hessian.

    质量加权 Hessian 继承笛卡尔 Hessian 的对称性。 -/
theorem massWeightedHessian_symm (M : Model)
    (hsymm : ∀ (i : Fin M.nAtoms) (a : Axis) (j : Fin M.nAtoms) (b : Axis),
      M.hessian i a j b = M.hessian j b i a)
    (i : Fin M.nAtoms) (a : Axis) (j : Fin M.nAtoms) (b : Axis) :
    massWeightedHessian M i a j b = massWeightedHessian M j b i a := by
  unfold massWeightedHessian
  rw [hsymm i a j b, mul_comm (M.mass i) (M.mass j)]

/-! ### Frequency and wavenumber conversion -/

/-- `ν̃_k = ν_k / c`, i.e. the wavenumber is the harmonic frequency divided by
    the speed of light.

    波数等于谐振频率除以光速：`ν̃_k = ν_k / c`。 -/
theorem wavenumber_eq_harmonicFrequency_div_c (K : VibConstants) (ω : ℝ) :
    wavenumber K.C.cLight ω = harmonicFrequency ω / K.C.cLight := by
  unfold wavenumber harmonicFrequency
  have hc : K.C.cLight ≠ 0 := ne_of_gt K.C.cLight_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hc, hpi]

/-- A nonnegative angular frequency gives a nonnegative harmonic frequency.

    非负角频率给出非负谐振频率。 -/
theorem harmonicFrequency_nonneg {ω : ℝ} (h : 0 ≤ ω) : 0 ≤ harmonicFrequency ω := by
  unfold harmonicFrequency
  have hden : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact div_nonneg h (le_of_lt hden)

/-- A nonnegative angular frequency gives a nonnegative wavenumber.

    非负角频率给出非负波数。 -/
theorem wavenumber_nonneg (K : VibConstants) {ω : ℝ} (h : 0 ≤ ω) :
    0 ≤ wavenumber K.C.cLight ω := by
  unfold wavenumber
  have hden : 0 < 2 * Real.pi * K.C.cLight :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) K.C.cLight_pos
  exact div_nonneg h (le_of_lt hden)

/-- The wavenumber scales linearly with the angular frequency.

    波数与角频率成正比。 -/
theorem wavenumber_smul (c : ℝ) (r ω : ℝ) :
    wavenumber c (r * ω) = r * wavenumber c ω := by
  unfold wavenumber
  ring

/-! ### Zero-point energy -/

/-- `E_ZPE` is the sum of one-half quantum per vibrational mode.

    `E_ZPE` 是每个振动模式半个能量量子的总和。 -/
theorem zpeAngular_eq_sum_half_quantum {ι : Type*} (K : VibConstants) (ω : ι → ℝ)
    (s : Finset ι) :
    zpeAngular K ω s = ∑ k ∈ s, (1 / 2) * (K.hbar * ω k) := by
  unfold zpeAngular
  rw [Finset.mul_sum]

/-- The two displayed forms of the zero-point energy agree:
    `½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k` on every mode set.

    零点能的两种写法一致：对任意模式集合都有 `½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`。 -/
theorem zpeAngular_eq_zpeWavenumber {ι : Type*} (K : VibConstants) (ω : ι → ℝ)
    (s : Finset ι) :
    zpeAngular K ω s = zpeWavenumber K ω s := by
  unfold zpeAngular zpeWavenumber
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [K.hbar_eq]
  have hc : K.C.cLight ≠ 0 := ne_of_gt K.C.cLight_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold wavenumber
  field_simp [hc, hpi]

/-- Adjoining or removing zero-frequency rigid motions does not change
    `E_ZPE`: if every mode of `s` outside `t` is a zero-frequency rigid
    motion, the two sums agree.

    加入或去掉零频刚体运动不改变 `E_ZPE`。 -/
theorem zpeAngular_subset_of_rigid {ι : Type*} (K : VibConstants) (ω : ι → ℝ)
    (s t : Finset ι) (hsub : t ⊆ s)
    (hzero : ∀ k ∈ s, k ∉ t → IsRigidMotion ω k) :
    zpeAngular K ω s = zpeAngular K ω t := by
  unfold zpeAngular
  congr 1
  refine (Finset.sum_subset hsub (fun k hk hkt => ?_)).symm
  rw [hzero k hk hkt, mul_zero]

/-- **Main result.**  Within the independent-harmonic-mode approximation the
    zero-point energy of the physical vibrational modes `t` is
    `E_ZPE = ½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`; the physical modes may be read off
    from any larger mode set `s` whose remaining modes are zero-frequency
    rigid motions.

    **主要结果。** 独立谐振模式近似下，物理振动模式集合 `t` 的零点能为
    `E_ZPE = ½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`；任何更大的模式集合 `s` 只要多出来的
    模式都是零频刚体运动，都给出同一个零点能。 -/
theorem zpe_harmonic_sum {ι : Type*} (K : VibConstants) (ω : ι → ℝ) (s t : Finset ι)
    (hsub : t ⊆ s) (hzero : ∀ k ∈ s, k ∉ t → IsRigidMotion ω k) :
    zpeAngular K ω s = zpeWavenumber K ω t := by
  rw [zpeAngular_subset_of_rigid K ω s t hsub hzero, zpeAngular_eq_zpeWavenumber]

/-- `E_ZPE` is nonnegative when all mode frequencies are nonnegative.

    当所有模式频率非负时，`E_ZPE` 非负。 -/
theorem zpeAngular_nonneg {ι : Type*} (K : VibConstants) (ω : ι → ℝ) (s : Finset ι)
    (hω : ∀ k ∈ s, 0 ≤ ω k) : 0 ≤ zpeAngular K ω s := by
  unfold zpeAngular
  have hsum : 0 ≤ ∑ k ∈ s, K.hbar * ω k :=
    Finset.sum_nonneg (fun k hk => mul_nonneg (le_of_lt K.hbar_pos) (hω k hk))
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact mul_nonneg hhalf hsum

/-- `E_ZPE` is monotone in the mode set when all frequencies are nonnegative.

    当所有频率非负时，`E_ZPE` 对模式集合单调。 -/
theorem zpeAngular_mono {ι : Type*} (K : VibConstants) (ω : ι → ℝ) (s t : Finset ι)
    (hsub : s ⊆ t) (hω : ∀ k ∈ t, 0 ≤ ω k) :
    zpeAngular K ω s ≤ zpeAngular K ω t := by
  unfold zpeAngular
  have hsum : (∑ k ∈ s, K.hbar * ω k) ≤ ∑ k ∈ t, K.hbar * ω k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k hkt _ => mul_nonneg (le_of_lt K.hbar_pos) (hω k hkt))
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  exact mul_le_mul_of_nonneg_left hsum hhalf

/-- `E_ZPE` is strictly positive as soon as one mode of the set has a strictly
    positive frequency.

    只要集合中有一个模式频率严格为正，`E_ZPE` 就严格为正。 -/
theorem zpeAngular_pos_of_pos_mode {ι : Type*} (K : VibConstants) (ω : ι → ℝ)
    (s : Finset ι) (hω : ∀ k ∈ s, 0 ≤ ω k) (k : ι) (hk : k ∈ s) (hpos : 0 < ω k) :
    0 < zpeAngular K ω s := by
  unfold zpeAngular
  have hsum : 0 < ∑ j ∈ s, K.hbar * ω j := by
    refine Finset.sum_pos' (fun j hj => mul_nonneg (le_of_lt K.hbar_pos) (hω j hj)) ⟨k, hk, ?_⟩
    exact mul_pos K.hbar_pos hpos
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  exact mul_pos hhalf hsum

/-- A zero-frequency mode contributes nothing to the zero-point energy.

    零频模式对零点能没有贡献。 -/
theorem zero_frequency_mode_contributes_zero (K : VibConstants) {ι : Type*} (ω : ι → ℝ)
    (k : ι) (h : ω k = 0) : (1 / 2) * (K.hbar * ω k) = 0 := by
  rw [h]
  ring

/-- The two forms of `E_ZPE` agree on the full physical spectrum of a model.

    在模型的完整物理模式谱上，零点能的两种写法一致。 -/
theorem zpe_spectrum_dual_form (M : Model) (K : VibConstants) (S : Spectrum M) :
    zpeAngular K S.omega Finset.univ = zpeWavenumber K S.omega Finset.univ :=
  zpeAngular_eq_zpeWavenumber K S.omega Finset.univ

/-! ### Degree-of-freedom counting -/

/-- A nonlinear molecule has `6` zero-frequency rigid motions
    (3 translations and 3 rotations).

    非线性分子有 6 个零频刚体运动（3 个平动加 3 个转动）。 -/
theorem nRigid_nonlinear (M : Model) (h : M.linear = false) : nRigid M = 6 := by
  simp [nRigid, nTranslations, nRotations, h]

/-- A linear molecule has `5` zero-frequency rigid motions
    (3 translations and 2 rotations).

    线性分子有 5 个零频刚体运动（3 个平动加 2 个转动）。 -/
theorem nRigid_linear (M : Model) (h : M.linear = true) : nRigid M = 5 := by
  simp [nRigid, nTranslations, nRotations, h]

/-- A nonlinear `N`-atom molecule has `3N-6` vibrational modes.

    非线性 N 原子分子有 `3N-6` 个振动模式。 -/
theorem nModes_nonlinear (M : Model) (h : M.linear = false) :
    nModes M = 3 * M.nAtoms - 6 := by
  simp [nModes, nCartesian, nRigid, nTranslations, nRotations, h]

/-- A linear `N`-atom molecule has `3N-5` vibrational modes.

    线性 N 原子分子有 `3N-5` 个振动模式。 -/
theorem nModes_linear (M : Model) (h : M.linear = true) :
    nModes M = 3 * M.nAtoms - 5 := by
  simp [nModes, nCartesian, nRigid, nTranslations, nRotations, h]

/-- The physical vibrational modes and the removed rigid motions exhaust the
    `3N` Cartesian nuclear degrees of freedom, for every molecule with at least
    two atoms.

    对至少含两个原子的分子，物理振动模式与被去除的刚体运动恰好分完 `3N` 个笛卡尔
    核自由度。 -/
theorem dof_decomposition (M : Model) (hN : 2 ≤ M.nAtoms) :
    nModes M + nRigid M = 3 * M.nAtoms := by
  unfold nModes nCartesian
  have hle : nRigid M ≤ 3 * M.nAtoms := by
    unfold nRigid nTranslations nRotations
    cases hb : M.linear
    · simp; omega
    · simp; omega
  omega

/-- With the same number of atoms, a linear molecule has exactly one more
    vibrational mode than a nonlinear one.

    原子数相同时，线性分子比非线性分子恰好多一个振动模式。 -/
theorem nModes_linear_eq_nonlinear_add_one (M₁ M₂ : Model) (h₁ : M₁.linear = true)
    (h₂ : M₂.linear = false) (hN : 2 ≤ M₁.nAtoms) (hn : M₁.nAtoms = M₂.nAtoms) :
    nModes M₁ = nModes M₂ + 1 := by
  have h₁modes := nModes_linear M₁ h₁
  have h₂modes := nModes_nonlinear M₂ h₂
  omega

/-- The physical mode count never exceeds the Cartesian degree-of-freedom count.

    物理模式数不超过笛卡尔自由度总数。 -/
theorem nModes_le_nCartesian (M : Model) : nModes M ≤ nCartesian M :=
  Nat.sub_le (nCartesian M) (nRigid M)

/-! ### Spectrum -/

/-- A mode has zero eigenvalue exactly when it has zero angular frequency:
    zero-frequency rigid motions are exactly the zero eigenvalues of `D`.

    模式本征值为零当且仅当其角频率为零：零频刚体运动恰好对应 `D` 的零本征值。 -/
theorem eig_eq_zero_iff_omega_eq_zero (M : Model) (S : Spectrum M) (k : Fin (nModes M)) :
    S.eig k = 0 ↔ S.omega k = 0 := by
  rw [S.eig_eq_sq k, sq_eq_zero_iff]

end HARMVIB
