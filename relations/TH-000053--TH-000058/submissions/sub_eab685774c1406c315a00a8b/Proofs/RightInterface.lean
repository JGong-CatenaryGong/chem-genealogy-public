/-
  Relation interface — RIGHT theory TH-000058 (Slater- and Gaussian-Type Basis Functions, version 3).

  【中文】本文件是右方理论 TH-000058 已接受提交 `sub_8645fffa0824cbccc050e933` 中 `Definitions.lean`
  的**逐字副本**，仅用于在本关系工件中引用右方接口声明；声明名、签名与文档均保持原样，未作修改。
  右方后续模块（`Proofs/Derivation.lean`、`Proofs/Properties.lean`、`Proofs/Checks.lean`、
  `Statements.lean`）不在本副本中；其中被本关系使用的展开引理以逐字副本形式放在
  `Proofs/RightLemmas.lean`。

  [English] Verbatim copy of `Definitions.lean` from the accepted right submission
  `sub_8645fffa0824cbccc050e933` of theory TH-000058. Declaration names, signatures and docstrings
  are unchanged. The remaining right modules are not copied; the expansion lemmas used by this
  relation are reproduced verbatim in `Proofs/RightLemmas.lean`.
-/
/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  (Slater型与Gaussian型基函数)
  Definitions module / 定义模块.

  Theory Card (statement_zh): 分子轨道按以原子为中心的有限基组展开。Slater型轨道形如
  $\chi=Nr^{n-1}e^{-\zeta r}Y_{l}^{m}(\theta,\phi)$，n为主量子数，ζ为指数；Gaussian型轨道形如
  $g=Nx^{l}y^{m}z^{n}e^{-\alpha r^{2}}$，便于解析计算标准的分子单电子与双电子积分。单个GTO在核附近
  不能很好模仿STO，故采用收缩基组：STO-3G（每个STO用3个GTO拟合）、分裂价层6-31G（内层用6个GTO
  收缩成的一个函数，价层用3+1两个函数），以及加极化函数的6-31G*（重原子加d函数）或6-31G**
  （H再加p函数）。

  Theory Card (statement_en): Molecular orbitals are expanded in finite basis sets of atom-centered
  functions. A Slater-type orbital has the form $\chi = N r^{n-1}e^{-\zeta r}Y_{l}^{m}(\theta,\phi)$
  with principal quantum number n and exponent ζ; a Gaussian-type orbital has the form
  $g = N x^{l}y^{m}z^{n}e^{-\alpha r^{2}}$, which permits analytical evaluation of the standard
  molecular one- and two-electron integrals. Because a single GTO poorly mimics an STO near the
  nucleus, contracted sets are used: STO-3G (each STO fitted by 3 GTOs), split-valence 6-31G (core
  represented by one contracted function of 6 GTOs, valence by two functions of 3 and 1 GTOs), and
  polarization-augmented 6-31G* (d functions on heavy atoms) or 6-31G** (also p functions on H).

  【中文】本模块只引入理论卡显式给出的数学对象，全部取实数值：
  * `BASIS.stoRadial` / `BASIS.sto`：Slater 型轨道的径向因子 $r^{n-1}e^{-\zeta r}$ 与完整形式
    $N r^{n-1}e^{-\zeta r}Y_l^m(\theta,\phi)$；
  * `BASIS.gto` / `BASIS.gtoRadial`：笛卡尔 Gaussian 型轨道 $N x^l y^m z^n e^{-\alpha r^2}$ 及其
    s 型径向因子 $e^{-\alpha r^2}$；`BASIS.gauss1D` 为其一维原型，用于解析积分定理；
  * `BASIS.gtoCentered` / `BASIS.stoCentered`：以原子核位置 `A` 为中心的同一批函数；
  * `BASIS.BasisFunction` / `BASIS.AtomCenteredBasis` / `BASIS.expandMO`：以原子为中心的有限基组
    与分子轨道的有限线性展开 $\psi=\sum_i c_i\chi_i$；
  * `BASIS.contractedGTO`：收缩 Gaussian 型函数（`k` 个原初 GTO 的固定线性组合）；
  * `BASIS.ContractedShell` / `BASIS.PolarizationFunction` / `BASIS.BasisSetSpec` 及
    `BASIS.sto3GShell`、`BASIS.g631`、`BASIS.g631Star`、`BASIS.g631StarStar`：卡片点名的收缩方案
    STO-3G、6-31G、6-31G*、6-31G**。

  [English] This module introduces only the mathematical objects the theory card states explicitly, all
  as real numbers:
  * `BASIS.stoRadial` / `BASIS.sto`: the Slater radial factor $r^{n-1}e^{-\zeta r}$ and the full form
    $N r^{n-1}e^{-\zeta r}Y_l^m(\theta,\phi)$;
  * `BASIS.gto` / `BASIS.gtoRadial`: the Cartesian Gaussian-type orbital $N x^l y^m z^n e^{-\alpha r^2}$
    and its s-type radial factor $e^{-\alpha r^2}$; `BASIS.gauss1D` is its one-dimensional prototype
    used by the analytic-integral theorems;
  * `BASIS.gtoCentered` / `BASIS.stoCentered`: the same functions centered on a nucleus at `A`;
  * `BASIS.BasisFunction` / `BASIS.AtomCenteredBasis` / `BASIS.expandMO`: finite atom-centered basis
    sets and the finite linear expansion $\psi=\sum_i c_i\chi_i$ of a molecular orbital;
  * `BASIS.contractedGTO`: a contracted Gaussian-type function (a fixed linear combination of `k`
    primitive GTOs);
  * `BASIS.ContractedShell` / `BASIS.PolarizationFunction` / `BASIS.BasisSetSpec` together with
    `BASIS.sto3GShell`, `BASIS.g631`, `BASIS.g631Star`, `BASIS.g631StarStar`: the contraction schemes
    named by the card, STO-3G, 6-31G, 6-31G* and 6-31G**.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0. The module imports the kernel
  module `ChemLean.Kernel.Units` (for the shared `QuantityConvention`) and only the minimal Mathlib
  modules it needs; the umbrella `Mathlib` module is deliberately avoided.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BASIS

open ChemLean.Kernel
open scoped BigOperators

/-! ## Units / reference convention -/

/--
【中文】基函数的单位与参考约定：长度取原子单位 bohr，Slater 指数 $\zeta$ 取 $\mathrm{bohr^{-1}}$，
Gaussian 指数 $\alpha$ 取 $\mathrm{bohr^{-2}}$，归一化常数 $N$ 与展开系数 $c_i$ 无量纲；参考态为
“电子坐标相对所依附原子核的位移”，即以原子核为原点。

[English] Unit and reference convention for basis functions: lengths in atomic units (bohr), Slater
exponents $\zeta$ in $\mathrm{bohr^{-1}}$, Gaussian exponents $\alpha$ in $\mathrm{bohr^{-2}}$,
normalization constants $N$ and expansion coefficients $c_i$ dimensionless; the reference state is
"the displacement of the electron relative to the nucleus it is attached to", i.e. the nucleus is the
origin.
-/
def basisConvention : QuantityConvention :=
  { symbol := "χ, g"
    unit := "bohr (atomic units); ζ in bohr^-1, α in bohr^-2"
    reference := "electron displacement relative to the atom the function is centered on" }

/-! ## Slater-type orbitals -/

/--
【中文】Slater 型轨道的径向因子 $r^{n-1}e^{-\zeta r}$，其中 `n` 为主量子数（自然数，$n\ge 1$），
`ζ` 为指数，`r` 为电子到原子核的距离。卡片写作 $\chi = N r^{n-1}e^{-\zeta r}Y_l^m(\theta,\phi)$。

[English] The radial factor $r^{n-1}e^{-\zeta r}$ of a Slater-type orbital, where `n` is the principal
quantum number (a natural number, $n\ge 1$), `ζ` the exponent and `r` the electron–nucleus distance.
The card writes $\chi = N r^{n-1}e^{-\zeta r}Y_l^m(\theta,\phi)$.
-/
noncomputable def stoRadial (n : ℕ) (ζ r : ℝ) : ℝ :=
  r ^ (n - 1) * Real.exp (-ζ * r)

/--
【中文】Slater 型轨道中的球谐因子 $Y_l^m(\theta,\phi)$。卡片把它写成角量子数与角度的显式函数；
本工件的定理都不使用它的取值，故保留为未解释的函数类型 `ℕ → ℕ → ℝ → ℝ → ℝ`（依次为 $l$、$m$、
$\theta$、$\phi$）。

[English] The spherical-harmonic factor $Y_l^m(\theta,\phi)$ of a Slater-type orbital. The card writes
it as an explicit function of the angular quantum numbers and the angles; no theorem of this artifact
uses its values, so it is kept as the uninterpreted function type `ℕ → ℕ → ℝ → ℝ → ℝ` (successively
$l$, $m$, $\theta$, $\phi$).
-/
def AngularFactor : Type := ℕ → ℕ → ℝ → ℝ → ℝ

/--
【中文】Slater 型轨道 $\chi = N r^{n-1}e^{-\zeta r}Y_l^m(\theta,\phi)$：`N` 为归一化常数，`n` 为
主量子数，`ζ` 为指数，`Y` 为角因子，`l`、`m` 为角量子数，`r`、`θ`、`φ` 为球坐标。

[English] The Slater-type orbital $\chi = N r^{n-1}e^{-\zeta r}Y_l^m(\theta,\phi)$: `N` is the
normalization constant, `n` the principal quantum number, `ζ` the exponent, `Y` the angular factor,
`l` and `m` the angular quantum numbers, and `r`, `θ`, `φ` the spherical coordinates.
-/
noncomputable def sto (N : ℝ) (n : ℕ) (ζ : ℝ) (Y : AngularFactor) (l m : ℕ) (r θ φ : ℝ) : ℝ :=
  N * stoRadial n ζ r * Y l m θ φ

/-! ## Gaussian-type orbitals -/

/--
【中文】笛卡尔 Gaussian 型轨道 $g = N x^{l}y^{m}z^{n}e^{-\alpha r^{2}}$，其中 $r^2=x^2+y^2+z^2$，
`N` 为归一化常数，`α` 为指数，`l`、`m`、`n` 为笛卡尔幂次。

[English] The Cartesian Gaussian-type orbital $g = N x^{l}y^{m}z^{n}e^{-\alpha r^{2}}$ with
$r^2=x^2+y^2+z^2$, `N` the normalization constant, `α` the exponent and `l`, `m`, `n` the Cartesian
powers.
-/
noncomputable def gto (N α : ℝ) (l m n : ℕ) (x y z : ℝ) : ℝ :=
  N * x ^ l * y ^ m * z ^ n * Real.exp (-α * (x ^ 2 + y ^ 2 + z ^ 2))

/--
【中文】s 型 Gaussian 轨道的径向因子 $e^{-\alpha r^{2}}$（即 `gto` 中 $l=m=n=0$、$N=1$ 的径向部分）。

[English] The radial factor $e^{-\alpha r^{2}}$ of an s-type Gaussian orbital (the radial part of
`gto` with $l=m=n=0$ and $N=1$).
-/
noncomputable def gtoRadial (α r : ℝ) : ℝ :=
  Real.exp (-α * r ^ 2)

/--
【中文】一维 Gaussian 原初函数 $e^{-\alpha x^{2}}$，即 s 型 GTO 径向因子的一维原型；解析积分定理
（`Proofs.Derivation`）在它上面陈述。

[English] The one-dimensional Gaussian primitive $e^{-\alpha x^{2}}$, i.e. the one-dimensional
prototype of the s-type GTO radial factor; the analytic-integral theorems (`Proofs.Derivation`) are
stated on it.
-/
noncomputable def gauss1D (α x : ℝ) : ℝ :=
  Real.exp (-α * x ^ 2)

/-! ## Atom-centered functions -/

/-- 【中文】空间中一点的笛卡尔坐标。 [English] Cartesian coordinates of a point in space. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/--
【中文】电子到原子核 `A` 的距离 $\sqrt{(x-A_x)^2+(y-A_y)^2+(z-A_z)^2}$。

[English] The distance from the electron to the nucleus `A`,
$\sqrt{(x-A_x)^2+(y-A_y)^2+(z-A_z)^2}$.
-/
noncomputable def dist3 (A r : Vec3) : ℝ :=
  Real.sqrt ((r 0 - A 0) ^ 2 + (r 1 - A 1) ^ 2 + (r 2 - A 2) ^ 2)

/--
【中文】以原子核 `A` 为中心的笛卡尔 Gaussian 型轨道：把位移坐标 $x-A_x$、$y-A_y$、$z-A_z$ 代入
`gto`。

[English] The Cartesian Gaussian-type orbital centered on the nucleus `A`: the displacement coordinates
$x-A_x$, $y-A_y$, $z-A_z$ are fed into `gto`.
-/
noncomputable def gtoCentered (A : Vec3) (N α : ℝ) (l m n : ℕ) (r : Vec3) : ℝ :=
  gto N α l m n (r 0 - A 0) (r 1 - A 1) (r 2 - A 2)

/--
【中文】以原子核 `A` 为中心的 Slater 型轨道：`dist3 A r` 为径向距离，`θ`、`φ` 为相对该原子核的
极角与方位角。

[English] The Slater-type orbital centered on the nucleus `A`: `dist3 A r` is the radial distance and
`θ`, `φ` the polar and azimuthal angles relative to that nucleus.
-/
noncomputable def stoCentered (A : Vec3) (N : ℝ) (n : ℕ) (ζ : ℝ) (Y : AngularFactor) (l m : ℕ)
    (θ φ : ℝ) (r : Vec3) : ℝ :=
  N * stoRadial n ζ (dist3 A r) * Y l m θ φ

/-! ## Finite atom-centered basis sets and the MO expansion -/

/--
【中文】一个以原子为中心的基函数：它所依附的原子核位置 `center`，以及它在空间各点的取值 `eval`。

[English] A single atom-centered basis function: the position `center` of the nucleus it is attached
to, and its values `eval` at the points of space.
-/
structure BasisFunction where
  center : Vec3
  eval : Vec3 → ℝ

/--
【中文】由 `n` 个以原子为中心的基函数组成的有限基组（卡片：有限基组）。

[English] A finite basis set of `n` atom-centered functions (the card: finite basis sets).
-/
structure AtomCenteredBasis (n : ℕ) where
  funcs : Fin n → BasisFunction

/--
【中文】分子轨道在有限基组 `B` 中的展开 $\psi(r)=\sum_i c_i\chi_i(r)$，`c` 为展开系数。

[English] The expansion $\psi(r)=\sum_i c_i\chi_i(r)$ of a molecular orbital in the finite basis set
`B`, with `c` the expansion coefficients.
-/
noncomputable def expandMO {n : ℕ} (B : AtomCenteredBasis n) (c : Fin n → ℝ) (r : Vec3) : ℝ :=
  ∑ i, c i * (B.funcs i).eval r

/-! ## Contracted Gaussian-type functions -/

/--
【中文】收缩 Gaussian 型函数：`k` 个共享同一中心 `A` 与同一笛卡尔幂次 `l`、`m`、`n` 的原初 GTO 的
固定线性组合；`coef i` 为收缩系数（已含原初归一化常数），`expo i` 为第 `i` 个原初的指数。

[English] A contracted Gaussian-type function: a fixed linear combination of `k` primitive GTOs that
share the same center `A` and the same Cartesian powers `l`, `m`, `n`; `coef i` is the contraction
coefficient (including the primitive normalization constant) and `expo i` the exponent of the `i`-th
primitive.
-/
noncomputable def contractedGTO (k : ℕ) (coef expo : Fin k → ℝ) (A : Vec3) (l m n : ℕ) (r : Vec3) : ℝ :=
  ∑ i, gtoCentered A (coef i) (expo i) l m n r

/--
【中文】一维收缩 Gaussian：中心在 `A` 的 `k` 个一维 Gaussian 原初的固定线性组合，用于核附近斜率
（尖点）定理。

[English] A one-dimensional contracted Gaussian: a fixed linear combination of `k` one-dimensional
Gaussian primitives centered at `A`, used by the slope-at-the-nucleus (cusp) theorems.
-/
noncomputable def contractedGauss1D (k : ℕ) (coef expo : Fin k → ℝ) (A x : ℝ) : ℝ :=
  ∑ i, coef i * gauss1D (expo i) (x - A)

/-! ## Contraction patterns and named basis sets -/

/--
【中文】一个收缩壳层：它所含的每个收缩函数各由多少个原初 GTO 构成（列表 `nPrimitives`）。

[English] A contracted shell: how many primitive GTOs each of its contracted functions is built from
(the list `nPrimitives`).
-/
structure ContractedShell where
  nPrimitives : List ℕ
  deriving DecidableEq, Repr

namespace ContractedShell

/--
【中文】该壳层所用的原初 GTO 总数（各收缩函数的原初数之和）。

[English] The total number of primitive GTOs used by the shell (the sum of the primitive counts of its
contracted functions).
-/
def totalPrimitives (s : ContractedShell) : ℕ := s.nPrimitives.foldr (· + ·) 0

/--
【中文】该壳层所含收缩函数的个数。

[English] The number of contracted functions the shell contains.
-/
def nFunctions (s : ContractedShell) : ℕ := s.nPrimitives.length

end ContractedShell

/--
【中文】一个极化函数：它的角动量量子数 `l`（s=0、p=1、d=2），以及它是否加在氢原子上
（`onHydrogen = true`）还是重原子上（`false`）。

[English] A polarization function: its angular-momentum quantum number `l` (s=0, p=1, d=2) and whether
it is added on hydrogen (`onHydrogen = true`) or on heavy atoms (`false`).
-/
structure PolarizationFunction where
  l : ℕ
  onHydrogen : Bool
  deriving DecidableEq, Repr

/--
【中文】一个原子的分裂价层型基组规格：内层壳层 `core`、价层壳层 `valence`（均为收缩壳层），
以及极化函数列表 `polarization`。

[English] A split-valence-style basis-set specification for one atom: the core shell `core`, the
valence shell `valence` (both contracted shells), and the list `polarization` of polarization
functions.
-/
structure BasisSetSpec where
  core : ContractedShell
  valence : ContractedShell
  polarization : List PolarizationFunction
  deriving DecidableEq, Repr

namespace BasisSetSpec

/--
【中文】内层与价层收缩函数所用的原初 GTO 总数。卡片没有给出极化函数是否收缩，故极化函数单独计数。

[English] The total number of primitive GTOs used by the core and valence contracted functions. The
card does not say whether polarization functions are contracted, so they are counted separately.
-/
def totalPrimitives (s : BasisSetSpec) : ℕ := s.core.totalPrimitives + s.valence.totalPrimitives

/--
【中文】内层与价层收缩函数的个数。

[English] The number of core and valence contracted functions.
-/
def nFunctions (s : BasisSetSpec) : ℕ := s.core.nFunctions + s.valence.nFunctions

/--
【中文】极化函数的个数。

[English] The number of polarization functions.
-/
def nPolarization (s : BasisSetSpec) : ℕ := s.polarization.length

/--
【中文】加在氢原子上的极化函数个数。

[English] The number of polarization functions added on hydrogen.
-/
def nHydrogenPolarization (s : BasisSetSpec) : ℕ :=
  (s.polarization.filter (fun f => f.onHydrogen)).length

end BasisSetSpec

/--
【中文】STO-3G 的收缩方案：每个 STO 用 3 个 GTO 拟合，即每个 STO 对应一个由 3 个原初 GTO 收缩而成的
函数。卡片没有给出 STO-3G 的内层/价层划分，因此这里只登记收缩方案本身。

[English] The STO-3G contraction scheme: each STO is fitted by 3 GTOs, i.e. each STO corresponds to
one function contracted from 3 primitive GTOs. The card gives no core/valence split for STO-3G, so
only the contraction scheme itself is recorded here.
-/
def sto3GShell : ContractedShell := ⟨[3]⟩

/--
【中文】6-31G 的内层壳层：一个由 6 个 GTO 收缩而成的函数。

[English] The core shell of 6-31G: one function contracted from 6 GTOs.
-/
def g631CoreShell : ContractedShell := ⟨[6]⟩

/--
【中文】6-31G 的价层壳层：两个函数，分别由 3 个和 1 个 GTO 收缩而成。

[English] The valence shell of 6-31G: two functions, contracted from 3 and 1 GTOs respectively.
-/
def g631ValenceShell : ContractedShell := ⟨[3, 1]⟩

/--
【中文】6-31G：内层一个 6-GTO 收缩函数，价层 3+1 两个收缩函数，不含极化函数。

[English] 6-31G: one 6-GTO contracted core function, the two 3+1 contracted valence functions, and no
polarization function.
-/
def g631 : BasisSetSpec := ⟨g631CoreShell, g631ValenceShell, []⟩

/--
【中文】加在重原子上的 d 型极化函数（角动量量子数 `l = 2`）。

[English] A d-type polarization function on heavy atoms (angular-momentum quantum number `l = 2`).
-/
def dOnHeavy : PolarizationFunction := ⟨2, false⟩

/--
【中文】加在氢原子上的 p 型极化函数（角动量量子数 `l = 1`）。

[English] A p-type polarization function on hydrogen (angular-momentum quantum number `l = 1`).
-/
def pOnHydrogen : PolarizationFunction := ⟨1, true⟩

/--
【中文】6-31G*：6-31G 加上重原子上的 d 型极化函数。卡片没有给出单个 d 壳层内 d 函数的个数，故此处
按“一个 d 型极化壳层（`l = 2`）”登记。

[English] 6-31G*: 6-31G plus d-type polarization functions on heavy atoms. The card does not fix the
number of individual d functions inside one d shell, so one d-type polarization shell (`l = 2`) is
recorded.
-/
def g631Star : BasisSetSpec := ⟨g631CoreShell, g631ValenceShell, [dOnHeavy]⟩

/--
【中文】6-31G**：6-31G* 再加上氢原子上的 p 型极化函数。

[English] 6-31G**: 6-31G* plus p-type polarization functions on hydrogen.
-/
def g631StarStar : BasisSetSpec := ⟨g631CoreShell, g631ValenceShell, [dOnHeavy, pOnHydrogen]⟩

/--
【中文】`Polarizes s t`：`t` 由 `s` 保持内层与价层收缩方案不变、并在极化函数列表末尾追加若干极化
函数得到。这是卡片中 6-31G ⊂ 6-31G* ⊂ 6-31G** 加极化关系的精确形式。

[English] `Polarizes s t`: `t` is obtained from `s` by keeping the core and valence contraction schemes
and appending polarization functions at the end of the polarization list. This is the precise form of
the card's 6-31G ⊂ 6-31G* ⊂ 6-31G** polarization-augmentation relation.
-/
def Polarizes (s t : BasisSetSpec) : Prop :=
  t.core = s.core ∧ t.valence = s.valence ∧
    ∃ extra : List PolarizationFunction, t.polarization = s.polarization ++ extra

end BASIS
