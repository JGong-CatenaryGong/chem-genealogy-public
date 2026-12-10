/-
  Theory TH-000077 — Harmonic Normal Modes and Zero-Point Energy
  Nontriviality / non-vacuity checks.

  The public results are statements about an arbitrary model, an arbitrary mode
  family and arbitrary finite mode sets.  This module exhibits concrete data
  satisfying every hypothesis, so that the results are not vacuous:

  * `HARMVIB.witnessModel` — a two-atom linear molecule whose mass-weighted
    Hessian is the all-ones matrix on the `3N = 6` Cartesian coordinates;
  * `HARMVIB.witnessSpectrum` — an inhabited `Spectrum` of that model, with a
    genuine nonzero eigenvector proof for the eigenvalue `λ = 6`, `ω = √6`;
  * `HARMVIB.witnessLinearTriatomic` / `HARMVIB.witnessNonlinearModel` — two
    three-atom models used for the linear/nonlinear mode-count comparison;
  * `HARMVIB.witnessOmega` — a two-mode family, one physical mode of frequency
    `1` and one zero-frequency rigid motion.

  理论卡 TH-000077 —— 谐振简正模式与零点能，非平凡性/非空性检查。

  公开结果对任意模型、任意模式族与任意有限模式集合成立。本模块给出满足全部假设的
  具体数据，说明这些结果不是空真：`HARMVIB.witnessModel`（二原子线性分子，其质量
  加权 Hessian 在 `3N = 6` 个笛卡尔坐标上为全 1 矩阵）、`HARMVIB.witnessSpectrum`
  （该模型的一个具体 `Spectrum`，其中本征值 `λ = 6`、`ω = √6` 带有真实的非零本征矢
  证明）、`HARMVIB.witnessLinearTriatomic`/`HARMVIB.witnessNonlinearModel`（用于线性
  与非线性模式数比较的两个三原子模型），以及 `HARMVIB.witnessOmega`（含一个频率为 1
  的物理模式与一个零频刚体运动的二模式族）。
-/
import Proofs.Core

namespace HARMVIB

open ChemLean.Kernel

/-! ### Concrete constants -/

/-- A concrete instance of the kernel `PhysicalConstants` interface with all
    constants equal to `1`; it only witnesses that the interface is inhabited.

    kernel `PhysicalConstants` 接口的一个具体实例，所有常数取 1，仅用于见证该接口
    非空。 -/
def witnessPhysicalConstants : PhysicalConstants :=
  { R := 1
    F := 1
    kB := 1
    NA := 1
    eCharge := 1
    h := 1
    cLight := 1
    R_pos := by norm_num
    F_pos := by norm_num
    kB_pos := by norm_num
    NA_pos := by norm_num
    eCharge_pos := by norm_num
    h_pos := by norm_num
    cLight_pos := by norm_num
    R_eq := by norm_num
    F_eq := by norm_num }

/-- Constants of the witness model, with `ħ = h/(2π) = 1/(2π) > 0`.

    见证模型的常数：`ħ = h/(2π) = 1/(2π) > 0`。 -/
noncomputable def witnessConstants : VibConstants :=
  { C := witnessPhysicalConstants
    hbar := 1 / (2 * Real.pi)
    hbar_pos := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    hbar_eq := rfl }

/-! ### Concrete models -/

/-- A two-atom linear molecule with unit masses and an all-ones Cartesian
    Hessian; its mass-weighted Hessian is the all-ones matrix on `3N = 6`
    coordinates.

    一个二原子线性分子：质量全为 1，笛卡尔 Hessian 全为 1；其质量加权 Hessian 在
    `3N = 6` 个坐标上为全 1 矩阵。 -/
def witnessModel : Model :=
  { nAtoms := 2
    linear := true
    mass := fun _ => 1
    mass_pos := fun _ => by norm_num
    hessian := fun _ _ _ _ => 1 }

/-- A three-atom linear molecule with unit masses.

    一个三原子线性分子，质量全为 1。 -/
def witnessLinearTriatomic : Model :=
  { nAtoms := 3
    linear := true
    mass := fun _ => 1
    mass_pos := fun _ => by norm_num
    hessian := fun _ _ _ _ => 1 }

/-- A three-atom nonlinear molecule with unit masses.

    一个三原子非线性分子，质量全为 1。 -/
def witnessNonlinearModel : Model :=
  { nAtoms := 3
    linear := false
    mass := fun _ => 1
    mass_pos := fun _ => by norm_num
    hessian := fun _ _ _ _ => 1 }

/-- A two-mode family: mode `0` is a physical vibration of angular frequency
    `1`, mode `1` is a zero-frequency rigid motion.

    一个二模式族：模式 `0` 是角频率为 1 的物理振动，模式 `1` 是零频刚体运动。 -/
def witnessOmega : ℕ → ℝ := fun k => if k = 0 then 1 else 0

/-! ### Degree-of-freedom counting is not vacuous -/

/-- The two-atom linear witness has exactly one vibrational mode.

    二原子线性见证模型恰有一个振动模式。 -/
theorem witness_nModes_linear : nModes witnessModel = 1 := by
  rw [nModes_linear witnessModel rfl]
  decide

/-- The three-atom nonlinear witness has exactly three vibrational modes.

    三原子非线性见证模型恰有三个振动模式。 -/
theorem witness_nModes_nonlinear : nModes witnessNonlinearModel = 3 := by
  rw [nModes_nonlinear witnessNonlinearModel rfl]
  decide

/-- The degree-of-freedom decomposition is satisfied by the concrete witness:
    `1` physical mode plus `5` rigid motions exhaust the `6` Cartesian
    coordinates.

    具体见证满足自由度分解：1 个物理模式加 5 个刚体运动恰好分完 6 个笛卡尔坐标。 -/
theorem witness_dof_decomposition :
    nModes witnessModel + nRigid witnessModel = 3 * witnessModel.nAtoms :=
  dof_decomposition witnessModel (by decide)

/-- With three atoms, the linear witness has exactly one mode more than the
    nonlinear witness.

    三原子时，线性见证模型比非线性见证模型恰好多一个模式。 -/
theorem witness_linear_has_one_more_mode :
    nModes witnessLinearTriatomic = nModes witnessNonlinearModel + 1 :=
  nModes_linear_eq_nonlinear_add_one witnessLinearTriatomic witnessNonlinearModel rfl rfl
    (by decide) rfl

/-! ### The zero-point-energy results are not vacuous -/

/-- The zero-point energy of the witness mode family evaluates to `ħ/2`: one
    half quantum of the single physical mode, the rigid motion contributing
    nothing.

    见证模式族的零点能为 `ħ/2`：单个物理模式的半个能量量子，刚体运动没有贡献。 -/
theorem witness_zpe_value :
    zpeAngular witnessConstants witnessOmega ({0, 1} : Finset ℕ) = witnessConstants.hbar / 2 := by
  unfold zpeAngular
  rw [Finset.sum_pair (by decide)]
  have h0 : witnessOmega 0 = 1 := by simp [witnessOmega]
  have h1 : witnessOmega 1 = 0 := by simp [witnessOmega]
  rw [h0, h1]
  ring

/-- The main result instantiated on concrete data: summing over both modes of
    the witness family equals the wavenumber form restricted to the single
    physical mode.

    主结果在具体数据上的实例化：对见证模式族的两个模式求和，等于限制在单个物理模式
    上的波数形式。 -/
theorem witness_zpe_ignores_rigid :
    zpeAngular witnessConstants witnessOmega ({0, 1} : Finset ℕ) =
      zpeWavenumber witnessConstants witnessOmega ({0} : Finset ℕ) := by
  refine zpe_harmonic_sum witnessConstants witnessOmega {0, 1} {0} ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl
    exact Or.inl rfl
  · intro k hk hkt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hkt
    rcases hk with rfl | rfl
    · exact absurd rfl hkt
    · simp [IsRigidMotion, witnessOmega]

/-- The zero-point energy of the witness family is strictly positive.

    见证模式族的零点能严格为正。 -/
theorem witness_zpe_pos :
    0 < zpeAngular witnessConstants witnessOmega ({0, 1} : Finset ℕ) := by
  refine zpeAngular_pos_of_pos_mode witnessConstants witnessOmega {0, 1} ?_ 0 (by simp) ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp [witnessOmega]
    · simp [witnessOmega]
  · simp [witnessOmega]

/-- Dropping the zero-frequency rigid motion does not change the value of the
    zero-point energy of the witness family.

    去掉零频刚体运动不改变见证模式族的零点能。 -/
theorem witness_zpe_restriction :
    zpeAngular witnessConstants witnessOmega ({0, 1} : Finset ℕ) =
      zpeAngular witnessConstants witnessOmega ({0} : Finset ℕ) := by
  refine zpeAngular_subset_of_rigid witnessConstants witnessOmega {0, 1} {0} ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl
    exact Or.inl rfl
  · intro k hk hkt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hkt
    rcases hk with rfl | rfl
    · exact absurd rfl hkt
    · simp [IsRigidMotion, witnessOmega]

/-! ### The spectrum interface is not vacuous -/

/-- Every entry of the mass-weighted Hessian of `witnessModel` equals `1`.

    `witnessModel` 的质量加权 Hessian 每个元素都等于 1。 -/
theorem witness_massWeightedHessian (i : Fin witnessModel.nAtoms) (a : Axis)
    (j : Fin witnessModel.nAtoms) (b : Axis) :
    massWeightedHessian witnessModel i a j b = 1 := by
  unfold massWeightedHessian
  have h1 : witnessModel.mass i = 1 := rfl
  have h2 : witnessModel.mass j = 1 := rfl
  have h3 : witnessModel.hessian i a j b = 1 := rfl
  rw [h1, h2, h3]
  norm_num

/-- The constant displacement pattern is a genuine nonzero normal mode of
    `witnessModel` with eigenvalue `6`.

    常位移模式是 `witnessModel` 的一个真实非零简正模式，本征值为 6。 -/
theorem witness_isNormalMode : IsNormalMode witnessModel (fun _ _ => 1) 6 := by
  intro i a
  have hterm : ∀ (j : Fin witnessModel.nAtoms) (b : Axis),
      massWeightedHessian witnessModel i a j b * (1 : ℝ) = 1 :=
    fun j b => by rw [witness_massWeightedHessian i a j b, mul_one]
  simp only [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hn : witnessModel.nAtoms = 2 := rfl
  rw [hn]
  norm_num

/-- A concrete spectrum of `witnessModel`: the all-ones mass-weighted Hessian
    has the eigenvalue `λ = 6` with the constant displacement pattern, so the
    card's `λ = ω²` holds with `ω = √6`.

    `witnessModel` 的一个具体谱：全 1 质量加权 Hessian 以常位移模式为本征矢、本征值
    `λ = 6`，因此卡片的 `λ = ω²` 在 `ω = √6` 时成立。 -/
noncomputable def witnessSpectrum : Spectrum witnessModel :=
  { eig := fun _ => 6
    omega := fun _ => Real.sqrt 6
    eig_eq_sq := fun _ => by rw [Real.sq_sqrt (by norm_num)]
    eig_is_eigenvalue := fun _ =>
      ⟨fun _ _ => 1,
        by
          intro h
          have h1 := congr_fun (congr_fun h ⟨0, by decide⟩) ⟨0, by decide⟩
          norm_num at h1,
        witness_isNormalMode⟩ }

/-- The two forms of the zero-point energy agree on the concrete spectrum.

    在该具体谱上，零点能的两种写法一致。 -/
theorem witness_zpe_spectrum_dual_form :
    zpeAngular witnessConstants witnessSpectrum.omega Finset.univ =
      zpeWavenumber witnessConstants witnessSpectrum.omega Finset.univ :=
  zpe_spectrum_dual_form witnessModel witnessConstants witnessSpectrum

/-- The concrete spectrum has a strictly positive eigenvalue, so the
    zero-eigenvalue characterization is not vacuous.

    该具体谱的本征值严格为正，因此零本征值刻画不是空真。 -/
theorem witness_spectrum_eig_pos :
    0 < witnessSpectrum.eig ⟨0, by decide⟩ := by
  simp [witnessSpectrum]

end HARMVIB
