import ChemLean.Kernel.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Second-order reduced density matrix of a single determinant (TH-000264) — definitions

The occupied spin orbitals are indexed by `Fin N`, matching the card's
`N_occ = N`.  A coordinate type `X` is abstract, so it can include spin; the
measure `μ` only enters through the orthonormality interface.  The complex
2-RDM `gamma2` is the card's explicit double sum of direct minus exchange
products.  The real 2-RDM `realGamma2` is the corresponding real double sum;
`complexOfReal` embeds real orbitals into complex orbitals.

The direct and exchange pieces are kept separate because they are the two
structural terms in the card and because the factorization into products of the
1-RDM is the algebraic expression of the Hartree–Fock (exchange-only) content.
No N-particle Slater determinant or electron-electron energy integral is
constructed here; the explicit sum is taken as the definition supplied by the
card.

自旋轨道用 `Fin N` 编号，以匹配卡片中的 `N_occ=N`。坐标类型 `X` 保持抽象，
因此可把自旋并入坐标；测度 `μ` 只通过正交归一接口出现。复二阶约化密度矩阵
`gamma2` 即卡片给出的直接项减交换项的显式二重和。实版本 `realGamma2` 是对应的
实二重和；`complexOfReal` 把实轨道嵌入复轨道。

直接项与交换项分开保留，因为它们是卡片中的两个结构项，且分解为 1-RDM 乘积
正是 Hartree–Fock（仅交换）内容的代数表达。本文件不构造 $N$ 粒子 Slater 行列式
或电子-电子能量积分；显式求和作为卡片提供的定义。
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace RDM2

variable {X : Type*}

/-! ## Orthonormality interfaces -/

/-- The complex overlap integral
`S_ij = ∫ x, conj (φ i x) * φ j x ∂μ`. -/
def complexOverlap [MeasurableSpace X] (μ : Measure X) {N : ℕ}
    (φ : Fin N → X → ℂ) (i j : Fin N) : ℂ :=
  ∫ x, conj (φ i x) * φ j x ∂μ

/-- The card's orthonormality condition in the complex spin-orbital case. -/
def Orthonormal [MeasurableSpace X] (μ : Measure X) {N : ℕ}
    (φ : Fin N → X → ℂ) : Prop :=
  ∀ i j, complexOverlap μ φ i j = if i = j then 1 else 0

/-- Orthonormal occupied spin orbitals for a single Slater determinant. -/
structure OccupiedSpinOrbitals [MeasurableSpace X] (μ : Measure X) (N : ℕ) where
  orbital : Fin N → X → ℂ
  orthonormal : Orthonormal μ orbital

/-- The real overlap integral `S_ij = ∫ x, φ i x * φ j x ∂μ`. -/
def realOverlap [MeasurableSpace X] (μ : Measure X) {N : ℕ}
    (φ : Fin N → X → ℝ) (i j : Fin N) : ℝ :=
  ∫ x, φ i x * φ j x ∂μ

/-- The card's orthonormality condition in the real spin-orbital case. -/
def OrthonormalReal [MeasurableSpace X] (μ : Measure X) {N : ℕ}
    (φ : Fin N → X → ℝ) : Prop :=
  ∀ i j, realOverlap μ φ i j = if i = j then 1 else 0

/-- Orthonormal real occupied spin orbitals for a single Slater determinant. -/
structure RealOccupiedSpinOrbitals [MeasurableSpace X] (μ : Measure X) (N : ℕ) where
  orbital : Fin N → X → ℝ
  orthonormal : OrthonormalReal μ orbital

/-- Embed a family of real spin orbitals into complex spin orbitals. -/
def complexOfReal {N : ℕ} (φ : Fin N → X → ℝ) : Fin N → X → ℂ :=
  fun i x => (φ i x : ℂ)

/-! ## One-particle and two-particle kernels -/

/-- The complex 1-RDM kernel `γ_1(r,r') = ∑_i φ_i^*(r) φ_i(r')`. -/
def gamma1 {N : ℕ} (φ : Fin N → X → ℂ) (r r' : X) : ℂ :=
  ∑ i, conj (φ i r) * φ i r'

/-- The real 1-RDM kernel `γ_1(r,r') = ∑_i φ_i(r) φ_i(r')`. -/
def realGamma1 {N : ℕ} (φ : Fin N → X → ℝ) (r r' : X) : ℝ :=
  ∑ i, φ i r * φ i r'

/-- The diagonal electron density `ρ(r) = ∑_i |φ_i(r)|²`. -/
def density {N : ℕ} (φ : Fin N → X → ℂ) (r : X) : ℝ :=
  ∑ i, ‖φ i r‖ ^ 2

/-- The real diagonal electron density `ρ(r) = ∑_i φ_i(r)²`. -/
def realDensity {N : ℕ} (φ : Fin N → X → ℝ) (r : X) : ℝ :=
  ∑ i, (φ i r) ^ 2

/-- The direct (Hartree) part of the complex 2-RDM. -/
def gamma2Direct {N : ℕ} (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) : ℂ :=
  ∑ i, ∑ j, conj (φ i r1') * conj (φ j r2') * φ i r1 * φ j r2

/-- The exchange (Fock) part of the complex 2-RDM. -/
def gamma2Exchange {N : ℕ} (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) : ℂ :=
  ∑ i, ∑ j, conj (φ i r1') * conj (φ j r2') * φ j r1 * φ i r2

/-- The complex 2-RDM defined by the card's direct-minus-exchange double sum. -/
def gamma2 {N : ℕ} (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) : ℂ :=
  ∑ i, ∑ j, (conj (φ i r1') * conj (φ j r2') * φ i r1 * φ j r2
    - conj (φ i r1') * conj (φ j r2') * φ j r1 * φ i r2)

/-- The `(i,j)` summand of `gamma2`. -/
def gamma2Term {N : ℕ} (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X)
    (i j : Fin N) : ℂ :=
  conj (φ i r1') * conj (φ j r2') * φ i r1 * φ j r2
    - conj (φ i r1') * conj (φ j r2') * φ j r1 * φ i r2

/-- The direct (Hartree) part of the real 2-RDM. -/
def realGamma2Direct {N : ℕ} (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) : ℝ :=
  ∑ i, ∑ j, (φ i r1' * φ j r2' * φ i r1 * φ j r2)

/-- The exchange (Fock) part of the real 2-RDM. -/
def realGamma2Exchange {N : ℕ} (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) : ℝ :=
  ∑ i, ∑ j, (φ i r1' * φ j r2' * φ j r1 * φ i r2)

/-- The real 2-RDM defined by the card's real direct-minus-exchange double sum. -/
def realGamma2 {N : ℕ} (φ : Fin N → X → ℝ) (r1 r2 r1' r2' : X) : ℝ :=
  ∑ i, ∑ j, (φ i r1' * φ j r2' * φ i r1 * φ j r2
    - φ i r1' * φ j r2' * φ j r1 * φ i r2)

/-- The diagonal complex 2-RDM, written as the pair density `ρ(r1)ρ(r2) - |γ1(r1,r2)|²`. -/
def pairDensity {N : ℕ} (φ : Fin N → X → ℂ) (r1 r2 : X) : ℝ :=
  density φ r1 * density φ r2 - ‖gamma1 φ r1 r2‖ ^ 2

/-- The diagonal real 2-RDM, written as `ρ(r1)ρ(r2) - γ1(r1,r2)²`. -/
def realPairDensity {N : ℕ} (φ : Fin N → X → ℝ) (r1 r2 : X) : ℝ :=
  realDensity φ r1 * realDensity φ r2 - (realGamma1 φ r1 r2) ^ 2

/-- The second-order cumulant.  For a single determinant it vanishes because the
2-RDM is the antisymmetrized product of the two 1-RDM factors. -/
def twoCumulant {N : ℕ} (φ : Fin N → X → ℂ) (r1 r2 r1' r2' : X) : ℂ :=
  gamma2 φ r1 r2 r1' r2' -
    (gamma1 φ r1' r1 * gamma1 φ r2' r2 - gamma1 φ r1' r2 * gamma1 φ r2' r1)

/-- Unit convention: coordinates are abstract and no energy is assigned.  If
`X` carries lengths in bohr, the 2-RDM kernel has dimension `bohr⁻⁶`. -/
def quantityConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "gamma_2(r1,r2;r1',r2')"
  unit := "bohr^-6 if coordinates are lengths; no unit is fixed by the card"
  reference := "single Slater determinant; abstract space-spin coordinates; no energy assigned"

end RDM2
