/-
  Proofs.LeftInterface — verbatim interface copy of the LEFT endpoint.

  theory_no: TH-000058   version: 3   submission_id: sub_8645fffa0824cbccc050e933
  repo_path: theories/TH-000058/v3/submissions/sub_8645fffa0824cbccc050e933
  repo_commit: eb151203d3424134227e80f03010d4d1614d2570
  source module of the accepted artifact: `Theory` (namespace `BASIS`)

  【中文】本文件是左侧已接受形式化的接口副本：把该工件的全部源文件按依赖顺序原样
  拼接（去掉工件内部的 `import Definitions` / `import Proofs` 等模块内导入，保留全部
  外部导入）。所有声明名与签名保持原样，未作任何修改；原文件的模块注释一并保留。

  [English] Verbatim interface copy of the accepted LEFT formalization: all source files of
  the artifact are concatenated in dependency order (the artifact-internal module imports
  such as `import Definitions` / `import Proofs` are dropped, every external import is kept).
  All declaration names and signatures are unchanged; the original module comments are kept.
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

/-! ### verbatim copy of `Definitions.lean` (source module of the accepted artifact) -/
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

/-! ### verbatim copy of `Proofs/Derivation.lean` (source module of the accepted artifact) -/
/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Proofs.Derivation / 解析推导模块：核附近径向斜率（尖点）与 Gaussian 乘积/重叠积分.

  【中文】本模块证明卡片两处定量断言所对应的数学事实：
  1. 核附近的斜率（尖点）：1s Slater 径向因子 $e^{-\zeta r}$ 在核处斜率为 $-\zeta\ne 0$，而 s 型
     Gaussian 径向因子 $e^{-\alpha r^2}$ 在核处斜率为 0；因此任何单个 GTO（任意指数、任意非零归一化
     常数）都无法重现 STO 在核处的斜率，有限个 s 型 Gaussian 的收缩组合同样不能。
  2. 解析可积性：两个一维 Gaussian 原初的乘积仍是一个 Gaussian（Gaussian 乘积定理），由此两个 s 型
     GTO 的重叠积分可写成闭式 $\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$。

  [English] This module proves the mathematical facts behind two quantitative assertions of the card:
  1. Slope at the nucleus (cusp): the 1s Slater radial factor $e^{-\zeta r}$ has slope $-\zeta\ne 0$ at
     the nucleus, while the s-type Gaussian radial factor $e^{-\alpha r^2}$ has slope 0 there; hence no
     single GTO (any exponent, any nonzero normalization constant) reproduces the STO slope at the
     nucleus, and neither does a finite contracted combination of s-type Gaussians.
  2. Analytic integrability: the product of two one-dimensional Gaussian primitives is again a Gaussian
     (Gaussian product theorem), so the overlap integral of two s-type GTOs has the closed form
     $\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$.
-/

namespace BASIS

open scoped BigOperators

/-! ## Radial slopes at the nucleus -/

/--
【中文】1s Slater 径向因子等于 $e^{-\zeta r}$。

[English] The 1s Slater radial factor equals $e^{-\zeta r}$.
-/
theorem stoRadial_one_eq (ζ : ℝ) : stoRadial 1 ζ = fun r => Real.exp (-ζ * r) := by
  ext r
  simp [stoRadial]

/--
【中文】1s Slater 径向因子在核处（$r=0$）的导数为 $-\zeta$：Slater 轨道在核处有尖点。

[English] The derivative of the 1s Slater radial factor at the nucleus ($r=0$) is $-\zeta$: the Slater
orbital has a cusp at the nucleus.
-/
theorem stoRadial_one_hasDerivAt_zero (ζ : ℝ) : HasDerivAt (stoRadial 1 ζ) (-ζ) 0 := by
  rw [stoRadial_one_eq]
  have hlin : HasDerivAt (fun r : ℝ => -ζ * r) (-ζ * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul (-ζ)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-ζ * r))
      (Real.exp (-ζ * 0) * (-ζ * 1)) 0 := hlin.exp
  simpa using hexp

/--
【中文】`deriv (stoRadial 1 ζ) 0 = -ζ`。

[English] `deriv (stoRadial 1 ζ) 0 = -ζ`.
-/
theorem deriv_stoRadial_one_zero (ζ : ℝ) : deriv (stoRadial 1 ζ) 0 = -ζ :=
  (stoRadial_one_hasDerivAt_zero ζ).deriv

/--
【中文】2s Slater 径向因子等于 $r e^{-\zeta r}$。

[English] The 2s Slater radial factor equals $r e^{-\zeta r}$.
-/
theorem stoRadial_two_eq (ζ : ℝ) : stoRadial 2 ζ = fun r => r * Real.exp (-ζ * r) := by
  ext r
  simp [stoRadial]

/--
【中文】2s Slater 径向因子在核处的导数为 1（同样非零）。

[English] The derivative of the 2s Slater radial factor at the nucleus is 1 (also nonzero).
-/
theorem stoRadial_two_hasDerivAt_zero (ζ : ℝ) : HasDerivAt (stoRadial 2 ζ) 1 0 := by
  rw [stoRadial_two_eq]
  have hlin : HasDerivAt (fun r : ℝ => -ζ * r) (-ζ * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul (-ζ)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-ζ * r))
      (Real.exp (-ζ * 0) * (-ζ * 1)) 0 := hlin.exp
  have hmul : HasDerivAt (fun r : ℝ => r * Real.exp (-ζ * r))
      (1 * Real.exp (-ζ * 0) + (0 : ℝ) * (Real.exp (-ζ * 0) * (-ζ * 1))) 0 :=
    (hasDerivAt_id' (0 : ℝ)).mul hexp
  simpa using hmul

/--
【中文】3s Slater 径向因子等于 $r^2 e^{-\zeta r}$。

[English] The 3s Slater radial factor equals $r^2 e^{-\zeta r}$.
-/
theorem stoRadial_three_eq (ζ : ℝ) : stoRadial 3 ζ = fun r => r ^ 2 * Real.exp (-ζ * r) := by
  ext r
  simp [stoRadial]

/--
【中文】卡片给出的 3s 径向因子 $r^2e^{-\zeta r}$ 在核处斜率为 0。这是尖点结论的适用域边界：
卡片公式 $r^{n-1}e^{-\zeta r}$ 只在 $n=1,2$ 时在核处有非零径向斜率。

[English] The card's 3s radial factor $r^2e^{-\zeta r}$ has slope 0 at the nucleus. This is the
applicability boundary of the cusp statement: the card's formula $r^{n-1}e^{-\zeta r}$ has a nonzero
radial slope at the nucleus only for $n=1,2$.
-/
theorem deriv_stoRadial_three_zero (ζ : ℝ) : deriv (stoRadial 3 ζ) 0 = 0 := by
  rw [stoRadial_three_eq]
  have hlin : HasDerivAt (fun r : ℝ => -ζ * r) (-ζ * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul (-ζ)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-ζ * r))
      (Real.exp (-ζ * 0) * (-ζ * 1)) 0 := hlin.exp
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 0
  have hmul : HasDerivAt (fun r : ℝ => r ^ 2 * Real.exp (-ζ * r))
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * Real.exp (-ζ * 0) +
        (0 : ℝ) ^ 2 * (Real.exp (-ζ * 0) * (-ζ * 1))) 0 :=
    hsq.mul hexp
  simpa using hmul.deriv

/--
【中文】s 型 Gaussian 径向因子在核处的导数为 0：Gaussian 在核处是平的，没有尖点。

[English] The derivative of the s-type Gaussian radial factor at the nucleus is 0: the Gaussian is flat
there and has no cusp.
-/
theorem gtoRadial_hasDerivAt_zero (α : ℝ) : HasDerivAt (gtoRadial α) 0 0 := by
  unfold gtoRadial
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 0
  have h : HasDerivAt (fun r : ℝ => -α * r ^ 2) (-α * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    hsq.const_mul (-α)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-α * r ^ 2))
      (Real.exp (-α * (0 : ℝ) ^ 2) * (-α * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)))) 0 := h.exp
  simpa using hexp

/--
【中文】`deriv (gtoRadial α) 0 = 0`。

[English] `deriv (gtoRadial α) 0 = 0`.
-/
theorem deriv_gtoRadial_zero (α : ℝ) : deriv (gtoRadial α) 0 = 0 :=
  (gtoRadial_hasDerivAt_zero α).deriv

/--
【中文】平移后的一维 Gaussian 原初 $e^{-\alpha(x-A)^2}$ 在 $x$ 处的导数为
$-2\alpha(x-A)e^{-\alpha(x-A)^2}$。

[English] The derivative of the shifted one-dimensional Gaussian primitive $e^{-\alpha(x-A)^2}$ at $x$
is $-2\alpha(x-A)e^{-\alpha(x-A)^2}$.
-/
theorem gauss1D_shift_hasDerivAt (α A x : ℝ) :
    HasDerivAt (fun y : ℝ => gauss1D α (y - A))
      (-(2 * α * (x - A)) * Real.exp (-α * (x - A) ^ 2)) x := by
  unfold gauss1D
  have hsub : HasDerivAt (fun y : ℝ => y - A) 1 x := (hasDerivAt_id' x).sub_const A
  have hsq : HasDerivAt (fun y : ℝ => (y - A) ^ 2) ((2 : ℕ) * (x - A) ^ (2 - 1) * 1) x :=
    hsub.pow 2
  have h : HasDerivAt (fun y : ℝ => -α * (y - A) ^ 2)
      (-α * ((2 : ℕ) * (x - A) ^ (2 - 1) * 1)) x := hsq.const_mul (-α)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-α * (y - A) ^ 2))
      (Real.exp (-α * (x - A) ^ 2) * (-α * ((2 : ℕ) * (x - A) ^ (2 - 1) * 1))) x := h.exp
  refine hexp.congr_deriv ?_
  rw [show ((2 : ℕ) - 1) = 1 from rfl]
  push_cast
  ring

/--
【中文】平移后的一维 Gaussian 原初在其中心 $A$ 处的导数为 0。

[English] The derivative of the shifted one-dimensional Gaussian primitive at its own center $A$ is 0.
-/
theorem gauss1D_shift_hasDerivAt_center (α A : ℝ) :
    HasDerivAt (fun y : ℝ => gauss1D α (y - A)) 0 A := by
  simpa using gauss1D_shift_hasDerivAt α A A

/--
【中文】一维收缩 Gaussian（任意多个原初、任意系数、任意指数）在其中心处的导数为 0。

[English] The derivative of a one-dimensional contracted Gaussian (any number of primitives, any
coefficients, any exponents) at its own center is 0.
-/
theorem contractedGauss1D_hasDerivAt_center (k : ℕ) (coef expo : Fin k → ℝ) (A : ℝ) :
    HasDerivAt (fun y : ℝ => contractedGauss1D k coef expo A y) 0 A := by
  unfold contractedGauss1D
  have h : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun y : ℝ => coef i * gauss1D (expo i) (y - A)) (coef i * 0) A := by
    intro i _
    exact (gauss1D_shift_hasDerivAt_center (expo i) A).const_mul (coef i)
  have hsum : HasDerivAt (fun y : ℝ => ∑ i, coef i * gauss1D (expo i) (y - A))
      (∑ i, coef i * 0) A := HasDerivAt.fun_sum h
  simpa using hsum

/--
【中文】`deriv (contractedGauss1D k coef expo A) A = 0`。

[English] `deriv (contractedGauss1D k coef expo A) A = 0`.
-/
theorem deriv_contractedGauss1D_center (k : ℕ) (coef expo : Fin k → ℝ) (A : ℝ) :
    deriv (fun y : ℝ => contractedGauss1D k coef expo A y) A = 0 :=
  (contractedGauss1D_hasDerivAt_center k coef expo A).deriv

/-! ## The cusp mismatch between a single GTO and an STO -/

/--
【中文】单个 GTO 无法重现 1s STO 在核处的斜率：对任意 Gaussian 指数 $\alpha$ 与任意归一化常数 $N$，
$N e^{-\alpha r^2}$ 在 $r=0$ 处的导数都不等于 1s Slater 径向因子 $e^{-\zeta r}$（$\zeta>0$）在 $r=0$
处的导数。这是卡片“单个GTO在核附近不能很好模仿STO”的精确形式；此处对 $N$ 不需要非零假设。

[English] A single GTO cannot reproduce the slope of a 1s STO at the nucleus: for any Gaussian exponent
$\alpha$ and any normalization constant $N$, the derivative of $N e^{-\alpha r^2}$ at $r=0$ differs from
the derivative of the 1s Slater radial factor $e^{-\zeta r}$ ($\zeta>0$) at $r=0$. This is the precise
form of the card's "a single GTO poorly mimics an STO near the nucleus"; no nonvanishing hypothesis on
$N$ is needed.
-/
theorem single_gto_cannot_match_sto_cusp (α N ζ : ℝ) (hζ : 0 < ζ) :
    deriv (fun r : ℝ => N * gtoRadial α r) 0 ≠ deriv (stoRadial 1 ζ) 0 := by
  have hg : deriv (fun r : ℝ => N * gtoRadial α r) 0 = 0 := by
    have h : HasDerivAt (fun r : ℝ => N * gtoRadial α r) (N * 0) 0 :=
      (gtoRadial_hasDerivAt_zero α).const_mul N
    simpa using h.deriv
  have hs : deriv (stoRadial 1 ζ) 0 = -ζ := deriv_stoRadial_one_zero ζ
  rw [hg, hs]
  intro h
  have hζ0 : ζ = 0 := by linarith
  exact absurd hζ0 hζ.ne'

/--
【中文】有限个以原子为中心的 s 型 Gaussian 的收缩组合同样无法重现 1s STO 在核处的斜率：对任意原初
个数 `k`、任意收缩系数与任意指数，收缩函数在中心 `A` 处的导数为 0，而 1s Slater 径向因子在核处的
导数为 $-\zeta\ne 0$。注意此处对收缩系数不需要任何非零假设。

[English] A finite contracted combination of atom-centered s-type Gaussians cannot reproduce the slope of
a 1s STO at the nucleus either: for any number `k` of primitives, any contraction coefficients and any
exponents, the derivative of the contracted function at its center `A` is 0, while the derivative of the
1s Slater radial factor at the nucleus is $-\zeta\ne 0$. No nonvanishing hypothesis on the coefficients
is needed here.
-/
theorem contracted_s_gto_cannot_match_sto_cusp (k : ℕ) (coef expo : Fin k → ℝ) (A ζ : ℝ)
    (hζ : 0 < ζ) :
    deriv (fun x : ℝ => contractedGauss1D k coef expo A x) A ≠ deriv (stoRadial 1 ζ) 0 := by
  rw [deriv_contractedGauss1D_center, deriv_stoRadial_one_zero]
  intro h
  have hζ0 : ζ = 0 := by linarith
  exact absurd hζ0 hζ.ne'

/-! ## Gaussian product theorem and the closed-form overlap integral -/

/--
【中文】Gaussian 乘积定理：两个一维 Gaussian 原初的乘积仍是一个 Gaussian，其指数为 $\alpha+\beta$、
中心为 $(\alpha A+\beta B)/(\alpha+\beta)$，前置因子为
$\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$。这是 GTO 积分可解析求值的基础。

[English] Gaussian product theorem: the product of two one-dimensional Gaussian primitives is again a
Gaussian, with exponent $\alpha+\beta$, center $(\alpha A+\beta B)/(\alpha+\beta)$ and prefactor
$\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$. This is the basis of the analytic evaluation of GTO
integrals.
-/
theorem gauss1D_product_eq (α β A B x : ℝ) (h : α + β ≠ 0) :
    gauss1D α (x - A) * gauss1D β (x - B) =
      Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) *
        gauss1D (α + β) (x - (α * A + β * B) / (α + β)) := by
  unfold gauss1D
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/--
【中文】一维 Gaussian 原初的积分有闭式 $\int_{\mathbb R}e^{-\alpha x^2}dx=\sqrt{\pi/\alpha}$。

[English] The integral of a one-dimensional Gaussian primitive has the closed form
$\int_{\mathbb R}e^{-\alpha x^2}dx=\sqrt{\pi/\alpha}$.
-/
theorem gauss1D_integral (α : ℝ) : ∫ x : ℝ, gauss1D α x = Real.sqrt (Real.pi / α) :=
  integral_gaussian α

/--
【中文】两个 s 型 GTO（中心 $A$、$B$，指数 $\alpha>0$、$\beta>0$）的重叠积分可解析求值：
$$\int_{\mathbb R}e^{-\alpha(x-A)^2}e^{-\beta(x-B)^2}dx
=\sqrt{\frac{\pi}{\alpha+\beta}}\exp\!\left(-\frac{\alpha\beta}{\alpha+\beta}(A-B)^2\right).$$
这是卡片“GTO 便于解析计算标准分子单电子积分”的代表性实例（一维 s 型重叠积分）。

[English] The overlap integral of two s-type GTOs (centers $A$, $B$, exponents $\alpha>0$, $\beta>0$) can be
evaluated analytically:
$$\int_{\mathbb R}e^{-\alpha(x-A)^2}e^{-\beta(x-B)^2}dx
=\sqrt{\frac{\pi}{\alpha+\beta}}\exp\!\left(-\frac{\alpha\beta}{\alpha+\beta}(A-B)^2\right).$$
This is the representative instance (one-dimensional s-type overlap integral) of the card's statement
that GTOs permit analytical evaluation of the standard molecular one-electron integrals.
-/
theorem gauss1D_overlap_integral (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, gauss1D α (x - A) * gauss1D β (x - B) =
      Real.sqrt (Real.pi / (α + β)) * Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) := by
  have h : α + β ≠ 0 := by linarith
  have hprod : ∀ x : ℝ, gauss1D α (x - A) * gauss1D β (x - B) =
      Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) *
        gauss1D (α + β) (x - (α * A + β * B) / (α + β)) :=
    fun x => gauss1D_product_eq α β A B x h
  simp_rw [hprod]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self]
  unfold gauss1D
  rw [integral_gaussian]
  ring

/-! ## Atom-centered s-type GTOs are radial -/

/--
【中文】以原子核 `A` 为中心的 s 型 GTO（$l=m=n=0$）等于其径向因子在电子–核距离 `dist3 A r` 处的取值
乘以归一化常数；这说明 `gtoRadial` / `gauss1D` 上的定理确实描述了以原子为中心的笛卡尔 GTO。

[English] An s-type GTO ($l=m=n=0$) centered on the nucleus `A` equals its radial factor evaluated at the
electron–nucleus distance `dist3 A r`, times the normalization constant; this shows that the theorems on
`gtoRadial` / `gauss1D` really describe the atom-centered Cartesian GTO.
-/
theorem gtoCentered_s_eq_radial (A : Vec3) (N α : ℝ) (r : Vec3) :
    gtoCentered A N α 0 0 0 r = N * gtoRadial α (dist3 A r) := by
  have hS : 0 ≤ (r 0 - A 0) ^ 2 + (r 1 - A 1) ^ 2 + (r 2 - A 2) ^ 2 := by positivity
  unfold gtoCentered gto gtoRadial dist3
  simp only [pow_zero, mul_one]
  rw [Real.sq_sqrt hS]

/--
【中文】s 型 GTO 在其中心（原子核）处的取值为归一化常数 $N$。

[English] The value of an s-type GTO at its own center (the nucleus) is the normalization constant $N$.
-/
theorem gtoCentered_s_at_center (A : Vec3) (N α : ℝ) : gtoCentered A N α 0 0 0 A = N := by
  unfold gtoCentered gto
  simp

end BASIS

/-! ### verbatim copy of `Proofs/Properties.lean` (source module of the accepted artifact) -/
/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Proofs.Properties / 性质模块：分子轨道展开的线性结构、系数可恢复性、收缩函数的线性结构，
  以及 6-31G ⊂ 6-31G* ⊂ 6-31G** 的加极化偏序.

  【中文】本模块证明：
  * `expandMO` 关于展开系数是线性的（零系数、和、标量倍）；
  * 在基函数线性无关这一显式假设下，展开系数由分子轨道唯一确定（`expandMO_injective`）；
  * 收缩 Gaussian 型函数关于收缩系数是线性的，且单个原初的收缩函数就是一个 GTO；
  * `Polarizes` 是自反、传递的加极化关系，保持内层/价层收缩方案不变、极化函数个数不减，
    且 6-31G ⊂ 6-31G* ⊂ 6-31G** 严格成立（反向不成立）。

  [English] This module proves:
  * `expandMO` is linear in the expansion coefficients (zero coefficients, sums, scalar multiples);
  * under the explicit hypothesis that the basis functions are linearly independent, the expansion
    coefficients are uniquely determined by the molecular orbital (`expandMO_injective`);
  * a contracted Gaussian-type function is linear in the contraction coefficients, and a
    one-primitive contraction is a single GTO;
  * `Polarizes` is a reflexive and transitive polarization-augmentation relation that keeps the
    core/valence contraction schemes and does not decrease the number of polarization functions, and
    6-31G ⊂ 6-31G* ⊂ 6-31G** holds strictly (the converse fails).
-/

namespace BASIS

open scoped BigOperators

/-! ## The MO expansion is linear in the coefficients -/

/--
【中文】零系数向量给出零分子轨道。

[English] The zero coefficient vector gives the zero molecular orbital.
-/
theorem expandMO_zero {n : ℕ} (B : AtomCenteredBasis n) : expandMO B 0 = 0 := by
  funext r
  simp [expandMO]

/--
【中文】展开对系数可加：`expandMO B (c + c') = expandMO B c + expandMO B c'`。

[English] The expansion is additive in the coefficients: `expandMO B (c + c') = expandMO B c + expandMO B c'`.
-/
theorem expandMO_add {n : ℕ} (B : AtomCenteredBasis n) (c c' : Fin n → ℝ) :
    expandMO B (c + c') = fun r => expandMO B c r + expandMO B c' r := by
  funext r
  simp only [expandMO, Pi.add_apply, Finset.sum_add_distrib, add_mul]

/--
【中文】展开对系数齐次：把全部系数乘以 `a` 等于把分子轨道乘以 `a`。

[English] The expansion is homogeneous in the coefficients: multiplying all coefficients by `a`
multiplies the molecular orbital by `a`.
-/
theorem expandMO_const_mul {n : ℕ} (B : AtomCenteredBasis n) (a : ℝ) (c : Fin n → ℝ) :
    expandMO B (fun i => a * c i) = fun r => a * expandMO B c r := by
  funext r
  simp only [expandMO, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/--
【中文】系数相同的两个展开给出同一个分子轨道。

[English] Two expansions with equal coefficients give the same molecular orbital.
-/
theorem expandMO_congr {n : ℕ} (B : AtomCenteredBasis n) {c c' : Fin n → ℝ} (h : c = c') :
    expandMO B c = expandMO B c' := by
  rw [h]

/--
【中文】若有限基组的基函数线性无关，则分子轨道展开的系数由分子轨道唯一确定：展开映射
`expandMO B` 是单射。线性无关性作为显式假设 `h` 出现，不隐藏在定义中。

[English] If the functions of the finite basis set are linearly independent, then the expansion
coefficients are uniquely determined by the molecular orbital: the expansion map `expandMO B` is
injective. Linear independence appears as the explicit hypothesis `h` and is not hidden in any
definition.
-/
theorem expandMO_injective {n : ℕ} (B : AtomCenteredBasis n)
    (h : LinearIndependent ℝ (fun i => (B.funcs i).eval)) :
    Function.Injective (expandMO B) := by
  intro c c' hEq
  have hzero : ∑ i, (c i - c' i) • (B.funcs i).eval = 0 := by
    funext r
    simp only [Pi.zero_apply]
    have h1 : (∑ i, (c i - c' i) • (B.funcs i).eval) r =
        ∑ i, (c i - c' i) * (B.funcs i).eval r := by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : (∑ i, (c i - c' i) * (B.funcs i).eval r) =
        (∑ i, c i * (B.funcs i).eval r) - (∑ i, c' i * (B.funcs i).eval r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : expandMO B c r = expandMO B c' r := congrFun hEq r
    simp only [expandMO] at h2
    rw [h1, h3, h2, sub_self]
  funext i
  have h4 : c i - c' i = 0 := (Fintype.linearIndependent_iff.mp h) (fun j => c j - c' j) hzero i
  linarith

/-! ## Contracted Gaussian-type functions -/

/--
【中文】只含一个原初的收缩函数就是一个 Gaussian 型轨道。

[English] A contraction with a single primitive is one Gaussian-type orbital.
-/
theorem contractedGTO_one (coef expo : Fin 1 → ℝ) (A : Vec3) (l m n : ℕ) (r : Vec3) :
    contractedGTO 1 coef expo A l m n r = gtoCentered A (coef 0) (expo 0) l m n r := by
  simp [contractedGTO]

/--
【中文】收缩系数全为零的收缩函数恒为零。

[English] A contracted function whose contraction coefficients are all zero is identically zero.
-/
theorem contractedGTO_zero_coef (k : ℕ) (expo : Fin k → ℝ) (A : Vec3) (l m n : ℕ) (r : Vec3) :
    contractedGTO k (fun _ => 0) expo A l m n r = 0 := by
  unfold contractedGTO
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [gtoCentered, gto]

/--
【中文】收缩函数关于收缩系数可加。

[English] A contracted function is additive in the contraction coefficients.
-/
theorem contractedGTO_add_coef (k : ℕ) (coef coef' expo : Fin k → ℝ) (A : Vec3) (l m n : ℕ)
    (r : Vec3) :
    contractedGTO k (fun i => coef i + coef' i) expo A l m n r =
      contractedGTO k coef expo A l m n r + contractedGTO k coef' expo A l m n r := by
  simp only [contractedGTO, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gtoCentered, gto]
  ring

/-! ## The polarization-augmentation order -/

/--
【中文】`Polarizes` 是自反的。

[English] `Polarizes` is reflexive.
-/
theorem polarizes_refl (s : BasisSetSpec) : Polarizes s s :=
  ⟨rfl, rfl, [], by simp⟩

/--
【中文】`Polarizes` 是传递的。

[English] `Polarizes` is transitive.
-/
theorem polarizes_trans {s t u : BasisSetSpec} (h1 : Polarizes s t) (h2 : Polarizes t u) :
    Polarizes s u := by
  rcases h1 with ⟨hc1, hv1, e1, hp1⟩
  rcases h2 with ⟨hc2, hv2, e2, hp2⟩
  refine ⟨hc2.trans hc1, hv2.trans hv1, e1 ++ e2, ?_⟩
  rw [hp2, hp1, List.append_assoc]

/--
【中文】加极化不会减少极化函数的个数。

[English] Polarization augmentation does not decrease the number of polarization functions.
-/
theorem polarizes_nPolarization_le {s t : BasisSetSpec} (h : Polarizes s t) :
    s.nPolarization ≤ t.nPolarization := by
  rcases h with ⟨_, _, extra, hp⟩
  simp only [BasisSetSpec.nPolarization, hp, List.length_append]
  exact Nat.le_add_right _ _

/--
【中文】加极化保持内层与价层的收缩方案（从而原初 GTO 总数）不变。

[English] Polarization augmentation keeps the core and valence contraction schemes (and hence the total
number of primitive GTOs) unchanged.
-/
theorem polarizes_totalPrimitives_eq {s t : BasisSetSpec} (h : Polarizes s t) :
    t.totalPrimitives = s.totalPrimitives := by
  rcases h with ⟨hc, hv, _⟩
  simp only [BasisSetSpec.totalPrimitives, ContractedShell.totalPrimitives, hc, hv]

/--
【中文】6-31G 加极化得到 6-31G*。

[English] Polarization augmentation of 6-31G gives 6-31G*.
-/
theorem g631_polarizes_g631Star : Polarizes g631 g631Star :=
  ⟨rfl, rfl, [dOnHeavy], rfl⟩

/--
【中文】6-31G* 再加极化得到 6-31G**。

[English] Further polarization augmentation of 6-31G* gives 6-31G**.
-/
theorem g631Star_polarizes_g631StarStar : Polarizes g631Star g631StarStar :=
  ⟨rfl, rfl, [pOnHydrogen], rfl⟩

/--
【中文】6-31G** 保持 6-31G 的内层与价层收缩方案（6 + 3 + 1 个原初 GTO）。

[English] 6-31G** keeps the core and valence contraction schemes of 6-31G (6 + 3 + 1 primitive GTOs).
-/
theorem g631StarStar_keeps_g631_contractions :
    g631StarStar.totalPrimitives = g631.totalPrimitives :=
  polarizes_totalPrimitives_eq (polarizes_trans g631_polarizes_g631Star g631Star_polarizes_g631StarStar)

/--
【中文】加极化关系严格：6-31G* 不是 6-31G 的加极化结果（反向不成立）。

[English] The polarization relation is strict: 6-31G* is not a polarization augmentation of 6-31G (the
converse fails).
-/
theorem not_g631Star_polarizes_g631 : ¬ Polarizes g631Star g631 := by
  rintro ⟨_, _, extra, hp⟩
  have h : ([] : List PolarizationFunction) = dOnHeavy :: extra := hp
  simp at h

/--
【中文】加极化关系严格：6-31G** 不是 6-31G* 的加极化结果。

[English] The polarization relation is strict: 6-31G** is not a polarization augmentation of 6-31G*.
-/
theorem not_g631StarStar_polarizes_g631Star : ¬ Polarizes g631StarStar g631Star := by
  rintro ⟨_, _, extra, hp⟩
  have h : ([dOnHeavy] : List PolarizationFunction) = dOnHeavy :: pOnHydrogen :: extra := hp
  simp at h

/-! ## Polarization functions on heavy atoms and on hydrogen -/

/--
【中文】6-31G* 的极化函数全部加在重原子上（卡片：重原子加 d 函数）。

[English] All polarization functions of 6-31G* are added on heavy atoms (the card: d functions on heavy
atoms).
-/
theorem g631Star_no_hydrogen_polarization :
    ∀ f ∈ g631Star.polarization, f.onHydrogen = false := by
  intro f hf
  have hf' : f ∈ ([dOnHeavy] : List PolarizationFunction) := hf
  simp only [List.mem_singleton] at hf'
  rw [hf']
  rfl

/--
【中文】6-31G** 含有加在氢原子上的极化函数（卡片：H 再加 p 函数）。

[English] 6-31G** contains a polarization function on hydrogen (the card: also p functions on H).
-/
theorem g631StarStar_has_hydrogen_polarization :
    ∃ f ∈ g631StarStar.polarization, f.onHydrogen = true := by
  refine ⟨pOnHydrogen, ?_, rfl⟩
  have h : pOnHydrogen ∈ ([dOnHeavy, pOnHydrogen] : List PolarizationFunction) := by simp
  exact h

/-! ## Primitive and function counts of the named contraction schemes -/

/--
【中文】STO-3G 的收缩方案：每个 STO 由 3 个原初 GTO 收缩而成，对应 1 个收缩函数。

[English] The STO-3G contraction scheme: each STO is contracted from 3 primitive GTOs, giving 1
contracted function.
-/
theorem sto3GShell_counts : sto3GShell.totalPrimitives = 3 ∧ sto3GShell.nFunctions = 1 := by
  decide

/--
【中文】6-31G 内层：一个由 6 个 GTO 收缩而成的函数。

[English] The 6-31G core: one function contracted from 6 GTOs.
-/
theorem g631_core_counts : g631.core.totalPrimitives = 6 ∧ g631.core.nFunctions = 1 := by
  decide

/--
【中文】6-31G 价层：3 个与 1 个 GTO 收缩而成的两个函数。

[English] The 6-31G valence: two functions contracted from 3 and 1 GTOs.
-/
theorem g631_valence_counts : g631.valence.totalPrimitives = 4 ∧ g631.valence.nFunctions = 2 := by
  decide

/--
【中文】6-31G 每个原子的内层与价层共使用 6 + 3 + 1 = 10 个原初 GTO、3 个收缩函数。

[English] Per atom, 6-31G uses 6 + 3 + 1 = 10 primitive GTOs and 3 contracted functions in its core and
valence shells.
-/
theorem g631_counts : g631.totalPrimitives = 10 ∧ g631.nFunctions = 3 := by
  decide

/--
【中文】极化函数个数沿 6-31G ⊂ 6-31G* ⊂ 6-31G** 严格增加。

[English] The number of polarization functions increases strictly along 6-31G ⊂ 6-31G* ⊂ 6-31G**.
-/
theorem polarization_counts_strict :
    g631.nPolarization = 0 ∧ g631Star.nPolarization = 1 ∧ g631StarStar.nPolarization = 2 := by
  decide

/--
【中文】6-31G* 不含氢原子上的极化函数，6-31G** 恰含一个。

[English] 6-31G* has no polarization function on hydrogen, while 6-31G** has exactly one.
-/
theorem hydrogen_polarization_counts :
    g631Star.nHydrogenPolarization = 0 ∧ g631StarStar.nHydrogenPolarization = 1 := by
  decide

/--
【中文】极化函数的角动量：重原子上的 d 函数 `l = 2`，氢原子上的 p 函数 `l = 1`，且 `1 < 2`。

[English] Angular momenta of the polarization functions: the d function on heavy atoms has `l = 2`, the
p function on hydrogen has `l = 1`, and `1 < 2`.
-/
theorem polarization_angular_momenta :
    dOnHeavy.l = 2 ∧ pOnHydrogen.l = 1 ∧ pOnHydrogen.l < dOnHeavy.l := by
  decide

end BASIS

/-! ### verbatim copy of `Proofs/Checks.lean` (source module of the accepted artifact) -/
/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Proofs.Checks / 非平凡性与非空性检查模块：具体见证.

  【中文】本模块为主定理提供具体见证（非空性/非平凡性检查）：
  * 尖点：$\zeta=1$ 时 1s Slater 径向因子在核处斜率为 $-1$，s 型 Gaussian 为 0；
  * 解析积分：同中心、$\alpha=\beta=1$ 的重叠积分等于 $\sqrt{\pi/2}$；
  * 展开系数可恢复性：给出一个满足线性无关假设的具体基组（常值函数），并给出一个不满足该假设
    的基组（零函数），说明假设既可满足又必要；
  * 加极化链：`Polarizes g631 g631StarStar` 的具体实例。

  [English] This module provides concrete witnesses for the main theorems (non-vacuity /
  nontriviality checks):
  * cusp: for $\zeta=1$ the 1s Slater radial factor has slope $-1$ at the nucleus, the s-type
    Gaussian has slope 0;
  * analytic integral: the same-center overlap integral with $\alpha=\beta=1$ equals $\sqrt{\pi/2}$;
  * recoverability of the expansion coefficients: a concrete basis satisfying the linear-independence
    hypothesis (a constant function) and one violating it (the zero function), showing that the
    hypothesis is both satisfiable and necessary;
  * polarization chain: the concrete instance `Polarizes g631 g631StarStar`.
-/

namespace BASIS

open scoped BigOperators

/-! ## Cusp witnesses -/

/--
【中文】具体见证：$\zeta=1$ 的 1s Slater 径向因子在核处的斜率为 $-1$。

[English] Concrete witness: the 1s Slater radial factor with $\zeta=1$ has slope $-1$ at the nucleus.
-/
theorem check_sto_cusp_slope : deriv (stoRadial 1 1) 0 = -1 := by
  rw [deriv_stoRadial_one_zero]

/--
【中文】具体见证：s 型 Gaussian 径向因子在核处的斜率为 0。

[English] Concrete witness: the s-type Gaussian radial factor has slope 0 at the nucleus.
-/
theorem check_gto_flat_slope : deriv (gtoRadial 1) 0 = 0 :=
  deriv_gtoRadial_zero 1

/--
【中文】具体见证：单个 GTO（$\alpha=1$、$N=1$）与 1s STO（$\zeta=1$）在核处的斜率确实不同，即主定理
`single_gto_cannot_match_sto_cusp` 的前提可满足、结论非空。

[English] Concrete witness: a single GTO ($\alpha=1$, $N=1$) and a 1s STO ($\zeta=1$) really have
different slopes at the nucleus, i.e. the hypotheses of `single_gto_cannot_match_sto_cusp` are
satisfiable and its conclusion is nonempty.
-/
theorem check_single_gto_cusp_mismatch :
    deriv (fun r : ℝ => (1 : ℝ) * gtoRadial 1 r) 0 ≠ deriv (stoRadial 1 1) 0 :=
  single_gto_cannot_match_sto_cusp 1 1 1 (by norm_num)

/--
【中文】具体见证：一个 3 原初的 s 型收缩 Gaussian（中心 $A=0$）在中心处的斜率与 1s STO 的不同。

[English] Concrete witness: a 3-primitive s-type contracted Gaussian (center $A=0$) has a slope at its
center different from that of the 1s STO.
-/
theorem check_contracted_cusp_mismatch :
    deriv (fun x : ℝ => contractedGauss1D 3 (fun _ => 1) (fun i => (i.val : ℝ) + 1) 0 x) 0 ≠
      deriv (stoRadial 1 1) 0 :=
  contracted_s_gto_cannot_match_sto_cusp 3 (fun _ => 1) (fun i => (i.val : ℝ) + 1) 0 1 (by norm_num)

/-! ## Analytic-integral witnesses -/

/--
【中文】具体见证：同中心（$A=B=0$）、$\alpha=\beta=1$ 的重叠积分等于 $\sqrt{\pi/2}$，即闭式确实给出
数值结果。

[English] Concrete witness: the same-center ($A=B=0$) overlap integral with $\alpha=\beta=1$ equals
$\sqrt{\pi/2}$, i.e. the closed form really yields a numerical value.
-/
theorem check_overlap_same_center :
    ∫ x : ℝ, gauss1D 1 x * gauss1D 1 x = Real.sqrt (Real.pi / 2) := by
  have h := gauss1D_overlap_integral 1 1 0 0 (by norm_num) (by norm_num)
  have hL : (∫ x : ℝ, gauss1D 1 x * gauss1D 1 x) =
      (∫ x : ℝ, gauss1D 1 (x - 0) * gauss1D 1 (x - 0)) := by
    simp only [sub_zero]
  rw [hL, h]
  have h1 : (Real.pi : ℝ) / (1 + 1) = Real.pi / 2 := by norm_num
  have h2 : -((1 : ℝ) * 1 / (1 + 1)) * (0 - 0) ^ 2 = 0 := by norm_num
  rw [h1, h2, Real.exp_zero, mul_one]

/--
【中文】具体见证：中心相距 1（$A=0$、$B=1$）、$\alpha=\beta=1$ 的重叠积分等于
$\sqrt{\pi/2}\,\exp(-1/2)$，即前置因子随中心距离衰减。

[English] Concrete witness: the overlap integral with centers 1 apart ($A=0$, $B=1$) and
$\alpha=\beta=1$ equals $\sqrt{\pi/2}\,\exp(-1/2)$, i.e. the prefactor decays with the distance between
the centers.
-/
theorem check_overlap_shifted :
    ∫ x : ℝ, gauss1D 1 x * gauss1D 1 (x - 1) =
      Real.sqrt (Real.pi / 2) * Real.exp (-(1 / 2 : ℝ)) := by
  have h := gauss1D_overlap_integral 1 1 0 1 (by norm_num) (by norm_num)
  have hL : (∫ x : ℝ, gauss1D 1 x * gauss1D 1 (x - 1)) =
      (∫ x : ℝ, gauss1D 1 (x - 0) * gauss1D 1 (x - 1)) := by
    simp only [sub_zero]
  rw [hL, h]
  have h1 : (Real.pi : ℝ) / (1 + 1) = Real.pi / 2 := by norm_num
  have h2 : -((1 : ℝ) * 1 / (1 + 1)) * (0 - 1) ^ 2 = -(1 / 2 : ℝ) := by norm_num
  rw [h1, h2]

/-! ## Expansion-coefficient recoverability witnesses -/

/--
【中文】一个具体的单函数基组：位于原点的原子上、恒等于 1 的基函数。

[English] A concrete one-function basis: the basis function equal to 1 everywhere, on an atom at the
origin.
-/
def constBasis : AtomCenteredBasis 1 where
  funcs := fun _ => { center := fun _ => 0, eval := fun _ => 1 }

/--
【中文】`constBasis` 的基函数线性无关。

[English] The function of `constBasis` is linearly independent.
-/
theorem constBasis_linearIndependent :
    LinearIndependent ℝ (fun i => (constBasis.funcs i).eval) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg (fun _ => 0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_one,
    constBasis, mul_one] at h
  have hi : i = 0 := by
    ext
    have := i.isLt
    omega
  rw [hi]
  exact h

/--
【中文】具体见证：`expandMO_injective` 的线性无关假设可满足（常值基函数），故该定理非空。

[English] Concrete witness: the linear-independence hypothesis of `expandMO_injective` is satisfiable
(the constant basis function), so the theorem is nonempty.
-/
theorem check_expandMO_injective_witness : Function.Injective (expandMO constBasis) :=
  expandMO_injective constBasis constBasis_linearIndependent

/--
【中文】具体见证：常值基组上系数为 `a` 的展开在原点取值为 `a`。

[English] Concrete witness: on the constant basis, the expansion with coefficient `a` has value `a` at
the origin.
-/
theorem check_expandMO_constBasis_value (a : ℝ) :
    expandMO constBasis (fun _ => a) (fun _ => 0) = a := by
  simp [expandMO, constBasis]

/--
【中文】一个具体的单函数基组，其基函数恒为零（线性相关）。

[English] A concrete one-function basis whose basis function is identically zero (linearly dependent).
-/
def zeroBasis : AtomCenteredBasis 1 where
  funcs := fun _ => { center := fun _ => 0, eval := fun _ => 0 }

/--
【中文】具体见证：线性无关假设是必要的——在 `zeroBasis` 上两个不同的系数向量给出同一个（零）分子轨道，
故 `expandMO` 不是单射。

[English] Concrete witness: the linear-independence hypothesis is necessary — on `zeroBasis` two
different coefficient vectors give the same (zero) molecular orbital, so `expandMO` is not injective.
-/
theorem check_linear_independence_necessary :
    ∃ c c' : Fin 1 → ℝ, c ≠ c' ∧ expandMO zeroBasis c = expandMO zeroBasis c' := by
  refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · funext r
    simp [expandMO, zeroBasis]

/-! ## Polarization-chain witness -/

/--
【中文】具体见证：6-31G 经两次加极化得到 6-31G**（`Polarizes` 的传递性实例）。

[English] Concrete witness: two polarization augmentations take 6-31G to 6-31G** (an instance of the
transitivity of `Polarizes`).
-/
theorem check_polarization_chain : Polarizes g631 g631StarStar :=
  polarizes_trans g631_polarizes_g631Star g631Star_polarizes_g631StarStar

/--
【中文】具体见证：6-31G、6-31G*、6-31G** 的内层与价层原初 GTO 总数都是 10，极化函数个数分别为 0、1、2。

[English] Concrete witness: 6-31G, 6-31G* and 6-31G** all use 10 primitive GTOs in their core and
valence shells, with 0, 1 and 2 polarization functions respectively.
-/
theorem check_named_basis_counts :
    g631.totalPrimitives = 10 ∧ g631Star.totalPrimitives = 10 ∧ g631StarStar.totalPrimitives = 10 ∧
      g631.nPolarization = 0 ∧ g631Star.nPolarization = 1 ∧ g631StarStar.nPolarization = 2 := by
  decide

end BASIS

/-! ### verbatim copy of `Statements.lean` (source module of the accepted artifact) -/
/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Statements module / 定理陈述模块.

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

  本模块把卡片陈述整理为定理级声明；证明见 `Proofs.Derivation`、`Proofs.Properties`、
  `Proofs.Checks`。
  This module packages the card's statements as theorem-level declarations; the proofs live in
  `Proofs.Derivation`, `Proofs.Properties` and `Proofs.Checks`.
-/

namespace BASIS

open scoped BigOperators

/-! ## Primary card statement -/

/--
【中文】主定理（卡片：单个GTO在核附近不能很好模仿STO，故采用收缩基组）：对任意 Gaussian 指数
$\alpha$、任意归一化常数 $N$ 与任意 $\zeta>0$，单个 s 型 GTO $N e^{-\alpha r^2}$ 在核处（$r=0$）的
径向斜率都不等于 1s Slater 径向因子 $e^{-\zeta r}$ 在核处的斜率。唯一的假设是 $\zeta>0$，与卡片
“n为主量子数、ζ为指数”的指数正性一致。

[English] Primary theorem (card: because a single GTO poorly mimics an STO near the nucleus, contracted
sets are used): for any Gaussian exponent $\alpha$, any normalization constant $N$ and any
$\zeta>0$, the radial slope of a single s-type GTO $N e^{-\alpha r^2}$ at the nucleus ($r=0$) differs
from the slope of the 1s Slater radial factor $e^{-\zeta r}$ there. The only hypothesis is
$\zeta>0$, matching the positivity of the exponent in the card.
-/
theorem sto_cusp_not_matched_by_single_gto (α N ζ : ℝ) (hζ : 0 < ζ) :
    deriv (fun r : ℝ => N * gtoRadial α r) 0 ≠ deriv (stoRadial 1 ζ) 0 :=
  single_gto_cannot_match_sto_cusp α N ζ hζ

/-! ## Contractions do not restore the cusp -/

/--
【中文】有限个以原子为中心的 s 型 Gaussian 原初的收缩组合（任意原初个数、任意系数、任意指数）在其
中心处的径向斜率仍为 0，因此同样不能重现 1s STO 在核处的斜率。

[English] A finite contracted combination of atom-centered s-type Gaussian primitives (any number of
primitives, any coefficients, any exponents) still has radial slope 0 at its center, so it cannot
reproduce the slope of a 1s STO at the nucleus either.
-/
theorem contracted_s_gto_cusp_not_matched (k : ℕ) (coef expo : Fin k → ℝ) (A ζ : ℝ) (hζ : 0 < ζ) :
    deriv (fun x : ℝ => contractedGauss1D k coef expo A x) A ≠ deriv (stoRadial 1 ζ) 0 :=
  contracted_s_gto_cannot_match_sto_cusp k coef expo A ζ hζ

/-! ## GTO integrals are analytic -/

/--
【中文】卡片“GTO 便于解析计算标准分子单电子积分”的代表性实例：两个 s 型 GTO（中心 $A$、$B$，指数
$\alpha>0$、$\beta>0$）的重叠积分有闭式
$\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$。

[English] Representative instance of the card's statement that GTOs permit analytical evaluation of the
standard molecular one-electron integrals: the overlap integral of two s-type GTOs (centers $A$, $B$,
exponents $\alpha>0$, $\beta>0$) has the closed form
$\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$.
-/
theorem gto_overlap_integral_closed_form (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, gauss1D α (x - A) * gauss1D β (x - B) =
      Real.sqrt (Real.pi / (α + β)) * Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) :=
  gauss1D_overlap_integral α β A B hα hβ

/--
【中文】Gaussian 乘积定理（解析可积性的代数基础）：两个一维 Gaussian 原初的乘积仍是 Gaussian。

[English] Gaussian product theorem (the algebraic basis of analytic integrability): the product of two
one-dimensional Gaussian primitives is again a Gaussian.
-/
theorem gaussian_product_theorem (α β A B x : ℝ) (h : α + β ≠ 0) :
    gauss1D α (x - A) * gauss1D β (x - B) =
      Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) *
        gauss1D (α + β) (x - (α * A + β * B) / (α + β)) :=
  gauss1D_product_eq α β A B x h

/-! ## Molecular orbitals expanded in a finite atom-centered basis -/

/--
【中文】卡片“分子轨道按以原子为中心的有限基组展开”：展开 $\psi=\sum_i c_i\chi_i$ 关于系数可加。

[English] The card's "molecular orbitals are expanded in finite basis sets of atom-centered functions":
the expansion $\psi=\sum_i c_i\chi_i$ is additive in the coefficients.
-/
theorem mo_expansion_add {n : ℕ} (B : AtomCenteredBasis n) (c c' : Fin n → ℝ) :
    expandMO B (c + c') = fun r => expandMO B c r + expandMO B c' r :=
  expandMO_add B c c'

/--
【中文】展开关于系数齐次。

[English] The expansion is homogeneous in the coefficients.
-/
theorem mo_expansion_const_mul {n : ℕ} (B : AtomCenteredBasis n) (a : ℝ) (c : Fin n → ℝ) :
    expandMO B (fun i => a * c i) = fun r => a * expandMO B c r :=
  expandMO_const_mul B a c

/--
【中文】若有限基组的基函数线性无关（显式假设 `h`），则分子轨道展开的系数由分子轨道唯一确定。

[English] If the functions of the finite basis set are linearly independent (the explicit hypothesis
`h`), then the expansion coefficients are uniquely determined by the molecular orbital.
-/
theorem mo_expansion_coefficients_unique {n : ℕ} (B : AtomCenteredBasis n)
    (h : LinearIndependent ℝ (fun i => (B.funcs i).eval)) :
    Function.Injective (expandMO B) :=
  expandMO_injective B h

/--
【中文】以原子核 `A` 为中心的 s 型 GTO 等于其径向因子在电子–核距离处的取值乘以归一化常数：把
`gtoRadial` 上的定理与以原子为中心的笛卡尔 GTO 联系起来。

[English] An s-type GTO centered on the nucleus `A` equals its radial factor evaluated at the
electron–nucleus distance, times the normalization constant: this connects the theorems on
`gtoRadial` with the atom-centered Cartesian GTO.
-/
theorem atom_centered_s_gto_radial (A : Vec3) (N α : ℝ) (r : Vec3) :
    gtoCentered A N α 0 0 0 r = N * gtoRadial α (dist3 A r) :=
  gtoCentered_s_eq_radial A N α r

/-! ## The named contraction schemes -/

/--
【中文】卡片点名的收缩方案的原初与函数计数：STO-3G 每个 STO 用 3 个 GTO；6-31G 内层 1 个 6-GTO 收缩
函数，价层 3+1 两个收缩函数。

[English] Primitive and function counts of the contraction schemes named by the card: STO-3G fits each
STO with 3 GTOs; 6-31G has one 6-GTO contracted core function and the two 3+1 contracted valence
functions.
-/
theorem named_basis_contraction_counts :
    sto3GShell.totalPrimitives = 3 ∧ sto3GShell.nFunctions = 1 ∧
      g631.core.totalPrimitives = 6 ∧ g631.core.nFunctions = 1 ∧
      g631.valence.totalPrimitives = 4 ∧ g631.valence.nFunctions = 2 :=
  ⟨sto3GShell_counts.1, sto3GShell_counts.2, g631_core_counts.1, g631_core_counts.2,
    g631_valence_counts.1, g631_valence_counts.2⟩

/--
【中文】卡片的加极化关系：6-31G ⊂ 6-31G* ⊂ 6-31G** 成立且严格（反向不成立），并且加极化保持内层与
价层收缩方案不变。

[English] The card's polarization-augmentation relation: 6-31G ⊂ 6-31G* ⊂ 6-31G** holds and is strict
(the converse fails), and polarization augmentation keeps the core and valence contraction schemes.
-/
theorem split_valence_polarization_chain :
    Polarizes g631 g631Star ∧ Polarizes g631Star g631StarStar ∧
      ¬ Polarizes g631Star g631 ∧ ¬ Polarizes g631StarStar g631Star ∧
      g631StarStar.totalPrimitives = g631.totalPrimitives :=
  ⟨g631_polarizes_g631Star, g631Star_polarizes_g631StarStar,
    not_g631Star_polarizes_g631, not_g631StarStar_polarizes_g631Star,
    g631StarStar_keeps_g631_contractions⟩

/--
【中文】卡片“6-31G*（重原子加d函数）或6-31G**（H再加p函数）”：6-31G* 的极化函数全部在重原子上，
6-31G** 另有加在氢原子上的极化函数；角动量分别为 `l = 2`（d）与 `l = 1`（p）。

[English] The card's "6-31G* (d functions on heavy atoms) or 6-31G** (also p functions on H)": all
polarization functions of 6-31G* are on heavy atoms, while 6-31G** additionally has a polarization
function on hydrogen; their angular momenta are `l = 2` (d) and `l = 1` (p).
-/
theorem polarization_targets_and_angular_momenta :
    (∀ f ∈ g631Star.polarization, f.onHydrogen = false) ∧
      (∃ f ∈ g631StarStar.polarization, f.onHydrogen = true) ∧
      dOnHeavy.l = 2 ∧ pOnHydrogen.l = 1 :=
  ⟨g631Star_no_hydrogen_polarization, g631StarStar_has_hydrogen_polarization,
    polarization_angular_momenta.1, polarization_angular_momenta.2.1⟩

end BASIS
