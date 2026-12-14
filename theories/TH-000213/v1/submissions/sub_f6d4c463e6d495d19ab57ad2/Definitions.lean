/-
  ChemLean — Kato electron–nuclear and electron–electron cusp conditions
  (TH-000213), definitions.

  Kato 电子–核与电子–电子尖点条件：定义。

  A `CoulombRadialChannel` is a local radial projection of an exact Coulombic
  wavefunction.  For angular momentum `ℓ`, reduced mass `μ` and Coulomb charge
  `q`, the coefficient of `r^(ℓ-1)` in the radial Schrödinger equation gives
  the singular balance `(ℓ+1) ψ'(0) = μ q ψ(0)`.  This is the kinetic–potential
  cancellation premise, not the desired numerical cusp relation itself.

  `CoulombRadialChannel` 表示精确 Coulomb 波函数的局域径向投影。对角动量
  `ℓ`、约化质量 `μ` 和 Coulomb 电荷参数 `q`，径向 Schrödinger 方程中
  `r^(ℓ-1)` 项的系数给出奇异平衡 `(ℓ+1) ψ'(0) = μ q ψ(0)`。这是动能–势能
  抵消前提，而不是待证明的数值尖点关系本身。

  The zero-angular-momentum profile represents the spherical average with all
  spectator coordinates fixed.  The rank-one profile represents the selected
  `r Y_1m` component.  Only this projected radial derivative is used; no
  unrestricted directional differentiability of the many-body wavefunction is
  asserted.  Nodes are allowed because the balance is linear in `ψ(0)`.

  零角动量剖面表示其余坐标固定时的球平均；一阶剖面表示选定的 `r Y_1m`
  分量。这里只使用投影后的径向导数，不断言多体波函数沿任意方向可微。
  平衡关于 `ψ(0)` 是线性的，因此允许节点。
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace ChemLean.KATO

/-- Local radial data obtained from an exact nonrelativistic Coulomb channel.

The field `singular_balance` is the first nonzero singular-coefficient equation
of the local radial Schrödinger problem.  Radial differentiability is required
only for the projected scalar profile at the coalescence point. -/
structure CoulombRadialChannel where
  radialProfile : ℝ → ℝ
  angularMomentum : ℕ
  reducedMass : ℝ
  coulombCharge : ℝ
  reducedMass_pos : 0 < reducedMass
  radial_differentiableAt_zero : DifferentiableAt ℝ radialProfile 0
  singular_balance :
    ((angularMomentum : ℝ) + 1) * deriv radialProfile 0 =
      reducedMass * coulombCharge * radialProfile 0

/-- Electron–nuclear channel: `ℓ = 0`, `μ = 1`, and `q = -Z`. -/
def IsElectronNuclear (c : CoulombRadialChannel) (Z : ℝ) : Prop :=
  c.angularMomentum = 0 ∧ c.reducedMass = 1 ∧ c.coulombCharge = -Z

/-- Opposite-spin electron–electron channel: `ℓ = 0`, `μ = 1/2`, and `q = 1`. -/
def IsOppositeSpin (c : CoulombRadialChannel) : Prop :=
  c.angularMomentum = 0 ∧ c.reducedMass = (1 / 2 : ℝ) ∧ c.coulombCharge = 1

/-- Parallel-spin rank-one channel: `ℓ = 1`, `μ = 1/2`, and `q = 1`. -/
def IsParallelSpin (c : CoulombRadialChannel) : Prop :=
  c.angularMomentum = 1 ∧ c.reducedMass = (1 / 2 : ℝ) ∧ c.coulombCharge = 1

/-- An affine radial profile with prescribed value and slope at zero. -/
def affineProfile (value slope : ℝ) : ℝ → ℝ := fun r => value + slope * r

/-- The affine profile has its prescribed derivative at every radius. -/
theorem hasDerivAt_affineProfile (value slope x : ℝ) :
    HasDerivAt (affineProfile value slope) slope x := by
  change HasDerivAt (fun r => value + slope * r) slope x
  convert (hasDerivAt_const x value).add ((hasDerivAt_id x).const_mul slope) using 1
  · ext r
    rfl
  · simp

/-- Derivative formula for an affine radial profile. -/
theorem deriv_affineProfile (value slope : ℝ) :
    deriv (affineProfile value slope) 0 = slope :=
  (hasDerivAt_affineProfile value slope 0).deriv

/-- Value formula for an affine radial profile at coalescence. -/
theorem affineProfile_zero (value slope : ℝ) : affineProfile value slope 0 = value := by
  simp [affineProfile]

/-- A nonempty affine model of the singular balance for every channel and value. -/
noncomputable def affineChannel (ℓ : ℕ) (μ q value : ℝ) (hμ : 0 < μ) : CoulombRadialChannel where
  radialProfile := affineProfile value (μ * q * value / ((ℓ : ℝ) + 1))
  angularMomentum := ℓ
  reducedMass := μ
  coulombCharge := q
  reducedMass_pos := hμ
  radial_differentiableAt_zero :=
    (hasDerivAt_affineProfile value (μ * q * value / ((ℓ : ℝ) + 1)) 0).differentiableAt
  singular_balance := by
    rw [deriv_affineProfile]
    have hden : ((ℓ : ℝ) + 1) ≠ 0 := by
      have hnonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      linarith
    simp only [affineProfile, mul_zero, add_zero]
    field_simp [hden]

end ChemLean.KATO
