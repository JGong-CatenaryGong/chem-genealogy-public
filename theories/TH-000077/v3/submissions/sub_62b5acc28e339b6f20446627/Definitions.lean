/-
  Theory TH-000077 — Harmonic Normal Modes and Zero-Point Energy
  Definitions module.

  The card fixes the following objects.  For Cartesian nuclear coordinates
  `x_ia` and masses `m_i`, the mass-weighted nuclear Hessian is
  `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)` at a stationary geometry.
  Its eigenvalues are `λ_k = ω_k²`, the harmonic frequencies are
  `ν_k = ω_k/(2π)` and the wavenumbers are `ν̃_k = ω_k/(2πc)`.  After removing
  translations and rotations there are `3N-6` modes for a nonlinear `N`-atom
  molecule and `3N-5` for a linear one.  Within the independent-harmonic-mode
  approximation `E_ZPE = ½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`, where the sum runs over
  the physical vibrational modes and excludes zero-frequency rigid motions.

  This module supplies the model data:

  * `HARMVIB.VibConstants` — the kernel `PhysicalConstants` together with the
    reduced Planck constant `ħ`, kept explicit together with the convention
    `ħ = h/(2π)` that identifies the two displayed forms of `E_ZPE`;
  * `HARMVIB.Model` — the molecule: number of atoms, linearity, nuclear masses
    and the Cartesian second-derivative tensor `∂²U/∂x_ia ∂x_jb` at the
    stationary geometry;
  * `HARMVIB.massWeightedHessian` — the card's `D_{ia,jb}`;
  * `HARMVIB.IsNormalMode` — eigenvector equation for `D`;
  * `HARMVIB.Spectrum` — eigenvalues `λ_k` and angular frequencies `ω_k` with
    `λ_k = ω_k²`, each `λ_k` being an eigenvalue of `D`;
  * `HARMVIB.nTranslations`, `HARMVIB.nRotations`, `HARMVIB.nRigid`,
    `HARMVIB.nCartesian`, `HARMVIB.nModes` — the degree-of-freedom counting;
  * `HARMVIB.harmonicFrequency`, `HARMVIB.wavenumber` — `ν` and `ν̃`;
  * `HARMVIB.zpeAngular`, `HARMVIB.zpeWavenumber` — the two displayed forms of
    `E_ZPE` as sums over an arbitrary finite mode set;
  * `HARMVIB.IsRigidMotion` — the zero-frequency modes excluded from the sum;
  * dimension-tagged wrappers that reuse the kernel `Quantity`/`Dimension`.

  理论卡 TH-000077 —— 谐振简正模式与零点能，定义模块。

  理论卡固定如下对象：对笛卡尔核坐标 `x_ia` 与质量 `m_i`，在驻点几何定义
  质量加权核 Hessian `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)`。其本征值为
  `λ_k = ω_k²`，谐振频率为 `ν_k = ω_k/(2π)`，波数为 `ν̃_k = ω_k/(2πc)`。去除平动与
  转动后，非线性 N 原子分子有 `3N-6` 个模式，线性分子有 `3N-5` 个。独立谐振模式
  近似下 `E_ZPE = ½ Σ_k ħ ω_k = ½ h c Σ_k ν̃_k`，求和只包括物理振动模式，不包括
  零频刚体运动。

  本模块给出模型数据：`HARMVIB.VibConstants`（kernel 的 `PhysicalConstants` 加上
  约化普朗克常数 `ħ`，并显式保留 `ħ = h/(2π)` 这一把两种 `E_ZPE` 写法联系起来的
  约定）、`HARMVIB.Model`（分子：原子数、线性性、核质量，以及驻点几何处的笛卡尔
  二阶导数张量）、`HARMVIB.massWeightedHessian`（卡片中的 `D_{ia,jb}`）、
  `HARMVIB.IsNormalMode`（`D` 的本征矢方程）、`HARMVIB.Spectrum`（本征值 `λ_k` 与
  角频率 `ω_k`，满足 `λ_k = ω_k²` 且每个 `λ_k` 都是 `D` 的本征值）、自由度计数
  `HARMVIB.nTranslations`/`HARMVIB.nRotations`/`HARMVIB.nRigid`/
  `HARMVIB.nCartesian`/`HARMVIB.nModes`、频率与波数 `HARMVIB.harmonicFrequency`/
  `HARMVIB.wavenumber`、对任意有限模式集合求和的两种 `E_ZPE`
  `HARMVIB.zpeAngular`/`HARMVIB.zpeWavenumber`、被排除的零频模式谓词
  `HARMVIB.IsRigidMotion`，以及复用 kernel `Quantity`/`Dimension` 的量纲标注包装。
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace HARMVIB

open ChemLean.Kernel

/-- Cartesian axis index `a ∈ {x, y, z}` of a nuclear coordinate `x_ia`. -/
abbrev Axis := Fin 3

/-- Constants of the vibrational model: the kernel `PhysicalConstants`
    (which carries `h > 0` and `cLight > 0`) together with the reduced Planck
    constant `ħ` and the convention `ħ = h/(2π)`.

    约定：`ħ = h/(2π)` 显式保留为结构字段 `hbar_eq`，它是把
    `E_ZPE = ½Σħω` 与 `E_ZPE = ½hcΣν̃` 两种写法联系起来的约定。 -/
structure VibConstants where
  /-- Kernel interface for positive physical constants (`h`, `cLight`, …). -/
  C : PhysicalConstants
  /-- Reduced Planck constant `ħ`. -/
  hbar : ℝ
  /-- `ħ` is strictly positive. -/
  hbar_pos : 0 < hbar
  /-- Convention `ħ = h/(2π)`. -/
  hbar_eq : hbar = C.h / (2 * Real.pi)

/-- A molecule in the mass-weighted harmonic vibrational model: the number of
    nuclei, whether the equilibrium geometry is linear, the nuclear masses and
    the Cartesian second-derivative tensor `∂²U/(∂x_ia ∂x_jb)` taken at the
    stationary geometry.

    驻点几何处的二阶导数张量作为数据给出；质量严格为正由 `mass_pos` 显式携带。 -/
structure Model where
  /-- Number of nuclei `N`. -/
  nAtoms : ℕ
  /-- `true` for a linear equilibrium geometry, `false` for a nonlinear one. -/
  linear : Bool
  /-- Nuclear masses `m_i`. -/
  mass : Fin nAtoms → ℝ
  /-- Every nuclear mass is strictly positive. -/
  mass_pos : ∀ i, 0 < mass i
  /-- `∂²U/(∂x_ia ∂x_jb)` at the stationary geometry. -/
  hessian : Fin nAtoms → Axis → Fin nAtoms → Axis → ℝ

/-- The mass-weighted nuclear Hessian entry
    `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)`.

    质量加权核 Hessian 元素 `D_{ia,jb} = (m_i m_j)^{-1/2} ∂²U/(∂x_ia ∂x_jb)`。 -/
noncomputable def massWeightedHessian (M : Model) (i : Fin M.nAtoms) (a : Axis)
    (j : Fin M.nAtoms) (b : Axis) : ℝ :=
  (1 / Real.sqrt (M.mass i * M.mass j)) * M.hessian i a j b

/-- `v` is a normal-mode displacement pattern of `D` with eigenvalue `lam`:
    `(D v)_{ia} = lam · v_{ia}`.

    简正模式本征方程 `(D v)_{ia} = lam · v_{ia}`。 -/
def IsNormalMode (M : Model) (v : Fin M.nAtoms → Axis → ℝ) (lam : ℝ) : Prop :=
  ∀ (i : Fin M.nAtoms) (a : Axis),
    (∑ j : Fin M.nAtoms, ∑ b : Axis, massWeightedHessian M i a j b * v j b) = lam * v i a

/-- Number of translational rigid motions removed from the `3N` Cartesian
    nuclear degrees of freedom.

    被去除的平动刚体运动数目（3 个）。 -/
def nTranslations : ℕ := 3

/-- Number of rotational rigid motions removed: `3` for a nonlinear molecule,
    `2` for a linear one.

    被去除的转动刚体运动数目：非线性分子 3 个，线性分子 2 个。 -/
def nRotations (M : Model) : ℕ := if M.linear then 2 else 3

/-- Number of zero-frequency rigid motions removed from the Cartesian degrees
    of freedom: `nTranslations + nRotations`.

    被去除的零频刚体运动总数（平动加转动）。 -/
def nRigid (M : Model) : ℕ := nTranslations + nRotations M

/-- Number of Cartesian nuclear degrees of freedom, `3N`.

    笛卡尔核自由度总数 `3N`。 -/
def nCartesian (M : Model) : ℕ := 3 * M.nAtoms

/-- Number of physical vibrational modes after removing translations and
    rotations: `3N-6` for a nonlinear molecule, `3N-5` for a linear one.

    去除平动与转动后的物理振动模式数：非线性 `3N-6`，线性 `3N-5`。 -/
def nModes (M : Model) : ℕ := nCartesian M - nRigid M

/-- A normal-mode spectrum of the mass-weighted Hessian: eigenvalues `λ_k`,
    angular frequencies `ω_k`, the card's relation `λ_k = ω_k²`, and the fact
    that each `λ_k` really is an eigenvalue of `D`.

    质量加权 Hessian 的简正模式谱：本征值 `λ_k`、角频率 `ω_k`、卡片关系
    `λ_k = ω_k²`，以及每个 `λ_k` 确实是 `D` 的本征值。 -/
structure Spectrum (M : Model) where
  /-- Eigenvalue `λ_k` of the mass-weighted Hessian. -/
  eig : Fin (nModes M) → ℝ
  /-- Angular frequency `ω_k`. -/
  omega : Fin (nModes M) → ℝ
  /-- The card's identification `λ_k = ω_k²`. -/
  eig_eq_sq : ∀ k, eig k = (omega k) ^ 2
  /-- Each `λ_k` is an eigenvalue of `D` with a nonzero displacement pattern. -/
  eig_is_eigenvalue : ∀ k, ∃ v : Fin M.nAtoms → Axis → ℝ, v ≠ 0 ∧ IsNormalMode M v (eig k)

/-- Harmonic frequency `ν = ω/(2π)`.

    谐振频率 `ν = ω/(2π)`。 -/
noncomputable def harmonicFrequency (ω : ℝ) : ℝ :=
  ω / (2 * Real.pi)

/-- Wavenumber `ν̃ = ω/(2πc)`.

    波数 `ν̃ = ω/(2πc)`。 -/
noncomputable def wavenumber (c ω : ℝ) : ℝ :=
  ω / (2 * Real.pi * c)

/-- A mode is a zero-frequency rigid motion when its angular frequency
    vanishes; such modes are excluded from the zero-point-energy sum.

    角频率为零的模式是零频刚体运动，它们被排除在零点能求和之外。 -/
def IsRigidMotion {ι : Type*} (ω : ι → ℝ) (k : ι) : Prop :=
  ω k = 0

/-- `E_ZPE = ½ Σ_k ħ ω_k` over the mode set `s`.

    零点能 `E_ZPE = ½ Σ_k ħ ω_k`，对模式集合 `s` 求和。 -/
noncomputable def zpeAngular {ι : Type*} (K : VibConstants) (ω : ι → ℝ) (s : Finset ι) : ℝ :=
  (1 / 2) * ∑ k ∈ s, K.hbar * ω k

/-- `E_ZPE = ½ h c Σ_k ν̃_k` over the mode set `s`.

    零点能 `E_ZPE = ½ h c Σ_k ν̃_k`，对模式集合 `s` 求和。 -/
noncomputable def zpeWavenumber {ι : Type*} (K : VibConstants) (ω : ι → ℝ) (s : Finset ι) : ℝ :=
  (1 / 2) * K.C.h * K.C.cLight * ∑ k ∈ s, wavenumber K.C.cLight (ω k)

/-- Dimension of a squared angular frequency `λ = ω²`, i.e. `T^{-2}`,
    obtained from the kernel `Dimension.frequency`.

    角频率平方 `λ = ω²` 的量纲 `T^{-2}`，由 kernel 的 `Dimension.frequency` 得到。 -/
def eigenvalueDimension : Dimension := Dimension.pow Dimension.frequency 2

/-- Dimension-tagged zero-point energy (`Dimension.energy`).

    带量纲标注的零点能（`Dimension.energy`）。 -/
noncomputable def zpeQuantity {ι : Type*} (K : VibConstants) (ω : ι → ℝ) (s : Finset ι) :
    Quantity Dimension.energy :=
  ⟨zpeAngular K ω s⟩

/-- Dimension-tagged harmonic frequency (`Dimension.frequency`).

    带量纲标注的谐振频率（`Dimension.frequency`）。 -/
noncomputable def frequencyQuantity (ω : ℝ) : Quantity Dimension.frequency :=
  ⟨harmonicFrequency ω⟩

/-- Dimension-tagged wavenumber (`Dimension.wavenumber`, coherent SI `m⁻¹`).

    带量纲标注的波数（`Dimension.wavenumber`，一致 SI `m⁻¹`）。 -/
noncomputable def wavenumberQuantity (c ω : ℝ) : Quantity Dimension.wavenumber :=
  ⟨wavenumber c ω⟩

/-- Dimension-tagged eigenvalue `λ = ω²` (`eigenvalueDimension = T^{-2}`).

    带量纲标注的本征值 `λ = ω²`（量纲 `T^{-2}`）。 -/
noncomputable def eigenvalueQuantity (lam : ℝ) : Quantity eigenvalueDimension :=
  ⟨lam⟩

end HARMVIB
