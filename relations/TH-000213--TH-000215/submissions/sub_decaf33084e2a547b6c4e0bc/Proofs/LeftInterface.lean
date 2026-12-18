/-
  Proofs/LeftInterface.lean — interface copy of theory TH-000213
  theory_no: TH-000213
  version: 1
  submission_id: sub_f6d4c463e6d495d19ab57ad2
  Entry namespace: ChemLean.KATO
  Content copied verbatim from the accepted formalization (Definitions, Proofs,
  Statements, Theory); declaration names and signatures are unchanged.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Comp

/- ===== source: left/Definitions.lean ===== -/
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

/- ===== source: left/Proofs/Radial.lean ===== -/
/-
  General radial consequences of the Coulomb singular balance.
  Coulomb 奇异平衡的一般径向推论。
-/

namespace ChemLean.KATO

/-- Solve the singular balance for the radial derivative. -/
theorem radialDerivative_eq (c : CoulombRadialChannel) :
    deriv c.radialProfile 0 =
      (c.reducedMass * c.coulombCharge * c.radialProfile 0) /
        ((c.angularMomentum : ℝ) + 1) := by
  have hden : ((c.angularMomentum : ℝ) + 1) ≠ 0 := by
    have hnonneg : (0 : ℝ) ≤ (c.angularMomentum : ℝ) := Nat.cast_nonneg _
    linarith
  apply (eq_div_iff hden).2
  calc
    deriv c.radialProfile 0 * ((c.angularMomentum : ℝ) + 1) =
        ((c.angularMomentum : ℝ) + 1) * deriv c.radialProfile 0 := by ring
    _ = c.reducedMass * c.coulombCharge * c.radialProfile 0 := c.singular_balance

/-- At a node the cusp relation forces zero projected radial derivative. -/
theorem radialDerivative_eq_zero_of_value_eq_zero (c : CoulombRadialChannel)
    (hnode : c.radialProfile 0 = 0) : deriv c.radialProfile 0 = 0 := by
  rw [radialDerivative_eq, hnode]
  ring

/--
A differentiable even radial profile has zero derivative at coalescence.
This is the local mathematical reason a smooth Gaussian-only radial expansion
has zero nuclear cusp derivative; it is not an assertion about exact Coulombic
wavefunctions.
-/
theorem smooth_even_radial_derivative_zero (f : ℝ → ℝ)
    (hdiff : DifferentiableAt ℝ f 0) (heven : ∀ r, f (-r) = f r) :
    deriv f 0 = 0 := by
  have hneg : HasDerivAt (fun r : ℝ => -r) (-1) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).neg using 1
    · ext r
      rfl
  have hcomp : HasDerivAt (fun r => f (-r)) (-deriv f 0) 0 := by
    convert HasDerivAt.comp (𝕜 := ℝ) (𝕜' := ℝ) 0 hdiff.hasDerivAt hneg using 1 <;>
      simp [Function.comp_def]
  have hfun : (fun r => f (-r)) = f := funext heven
  rw [hfun] at hcomp
  have hunique := hcomp.unique hdiff.hasDerivAt
  linarith

end ChemLean.KATO

/- ===== source: left/Proofs/Examples.lean ===== -/
/-
  Concrete nonzero and nodal checks for the Kato radial interface.
  Kato 径向接口的具体非零与节点检查。
-/

namespace ChemLean.KATO.Examples

/-- A nonzero electron–nuclear model: value `1`, derivative `-2` for `Z = 2`. -/
theorem nonempty_electronNuclear :
    ∃ c : CoulombRadialChannel, IsElectronNuclear c 2 ∧
      c.radialProfile 0 = 1 ∧ deriv c.radialProfile 0 = -2 := by
  let c := affineChannel 0 1 (-2) 1 (by norm_num)
  refine ⟨c, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · simp [c, affineChannel, deriv_affineProfile]

/-- A nonzero opposite-spin model: value `2`, derivative `1`. -/
theorem nonempty_oppositeSpin :
    ∃ c : CoulombRadialChannel, IsOppositeSpin c ∧
      c.radialProfile 0 = 2 ∧ deriv c.radialProfile 0 = 1 := by
  let c := affineChannel 0 (1 / 2 : ℝ) 1 2 (by norm_num)
  refine ⟨c, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · simp [c, affineChannel, deriv_affineProfile]

/-- A nonzero rank-one algebraic model: value `4`, derivative `1`. -/
theorem nonempty_parallelSpin :
    ∃ c : CoulombRadialChannel, IsParallelSpin c ∧
      c.radialProfile 0 = 4 ∧ deriv c.radialProfile 0 = 1 := by
  let c := affineChannel 1 (1 / 2 : ℝ) 1 4 (by norm_num)
  refine ⟨c, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · norm_num [c, affineChannel, deriv_affineProfile, div_eq_mul_inv]

/-- Nodes are inhabited and do not create a nonzero-value side condition. -/
theorem nodal_channel :
    ∃ c : CoulombRadialChannel, c.radialProfile 0 = 0 ∧
      deriv c.radialProfile 0 = 0 := by
  let c := affineChannel 0 (1 / 2 : ℝ) 1 0 (by norm_num)
  refine ⟨c, ?_, ?_⟩
  · simp [c, affineChannel, affineProfile]
  · simp [c, affineChannel, deriv_affineProfile]

end ChemLean.KATO.Examples

/- ===== source: left/Statements.lean ===== -/
/-
  ChemLean — Kato cusp conditions (TH-000213), card-facing statements.
  Kato 尖点条件：面向理论卡的陈述。

  The three channel theorems instantiate the general singular balance without
  assuming that the coalescence value is nonzero.  The primary result packages
  all three, and the unpacked theorem exposes the primitive balance hypotheses
  directly so that no assumption is hidden in the channel structure.

  三个通道定理在不假设重合值非零的情况下实例化一般奇异平衡。主结果合并三者；
  解包定理直接暴露原始平衡假设，确保没有前提隐藏在通道结构中。
-/

namespace ChemLean.KATO

/-- Electron–nuclear Kato cusp condition for the spherically averaged profile. -/
theorem electronNuclear_cusp (c : CoulombRadialChannel) (Z : ℝ)
    (hc : IsElectronNuclear c Z) :
    deriv c.radialProfile 0 = -Z * c.radialProfile 0 := by
  rcases hc with ⟨hℓ, hμ, hq⟩
  rw [radialDerivative_eq, hℓ, hμ, hq]
  norm_num

/-- Opposite-spin electron–electron Kato cusp condition. -/
theorem oppositeSpin_cusp (c : CoulombRadialChannel) (hc : IsOppositeSpin c) :
    deriv c.radialProfile 0 = (1 / 2 : ℝ) * c.radialProfile 0 := by
  rcases hc with ⟨hℓ, hμ, hq⟩
  rw [radialDerivative_eq, hℓ, hμ, hq]
  norm_num

/-- Parallel-spin rank-one Kato cusp condition, literally evaluated at `r = 0`. -/
theorem parallelSpin_cusp (c : CoulombRadialChannel) (hc : IsParallelSpin c) :
    deriv c.radialProfile 0 = (1 / 4 : ℝ) * c.radialProfile 0 := by
  rcases hc with ⟨hℓ, hμ, hq⟩
  rw [radialDerivative_eq, hℓ, hμ, hq]
  norm_num [div_eq_mul_inv]
  ring

/-- Primary packaged Kato electron–nuclear and electron–electron cusp theorem. -/
theorem kato_cusp_conditions (Z : ℝ)
    (en opposite parallel : CoulombRadialChannel)
    (hen : IsElectronNuclear en Z)
    (hopposite : IsOppositeSpin opposite)
    (hparallel : IsParallelSpin parallel) :
    deriv en.radialProfile 0 = -Z * en.radialProfile 0 ∧
      deriv opposite.radialProfile 0 = (1 / 2 : ℝ) * opposite.radialProfile 0 ∧
      deriv parallel.radialProfile 0 = (1 / 4 : ℝ) * parallel.radialProfile 0 :=
  ⟨electronNuclear_cusp en Z hen,
    oppositeSpin_cusp opposite hopposite,
    parallelSpin_cusp parallel hparallel⟩

/--
Unpacked form with no structure hypotheses: the three premises are precisely
the first singular-coefficient balances for `(ℓ,μ,q) = (0,1,-Z)`, `(0,1/2,1)`
and `(1,1/2,1)`.  No nonzero-value or full directional-differentiability premise
is present.
-/
theorem kato_cusp_conditions_unpacked (Z : ℝ)
    (en opposite parallel : ℝ → ℝ)
    (hen : (1 : ℝ) * deriv en 0 = 1 * (-Z) * en 0)
    (hopposite : (1 : ℝ) * deriv opposite 0 =
      (1 / 2 : ℝ) * 1 * opposite 0)
    (hparallel : (2 : ℝ) * deriv parallel 0 =
      (1 / 2 : ℝ) * 1 * parallel 0) :
    deriv en 0 = -Z * en 0 ∧
      deriv opposite 0 = (1 / 2 : ℝ) * opposite 0 ∧
      deriv parallel 0 = (1 / 4 : ℝ) * parallel 0 := by
  norm_num at hen hopposite hparallel ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ChemLean.KATO

/- ===== source: left/Proofs.lean ===== -/
/- Proof modules for TH-000213 (KATO). -/

/- ===== source: left/Theory.lean ===== -/
/-
  ChemLean — Kato Electron–Nuclear and Electron–Electron Cusp Conditions
  TH-000213 v1, discipline v2.

  Kato 电子–核与电子–电子尖点条件。

  In Hartree atomic units, the first singular coefficient of an exact local
  Coulomb radial equation obeys `(ℓ+1) ψ'(0) = μ q ψ(0)`.  This artifact proves
  the general derivative formula and specializes it to the electron–nuclear
  `(0,1,-Z)`, opposite-spin `(0,1/2,1)`, and parallel-spin rank-one `(1,1/2,1)`
  channels.  The conclusions are precisely the coefficients `-Z`, `1/2`, and
  `1/4`.  The proof is algebraic cancellation of a nonzero positive integer
  factor, not unfolding a definition of the desired cusp conditions.

  在 Hartree 原子单位下，精确局域 Coulomb 径向方程的首个奇异系数满足
  `(ℓ+1) ψ'(0) = μ q ψ(0)`。本工件证明一般导数公式，并实例化到电子–核
  `(0,1,-Z)`、异自旋 `(0,1/2,1)` 与同自旋一阶 `(1,1/2,1)` 通道，得到
  `-Z`、`1/2`、`1/4`。证明是消去正整数因子的代数推导，而非展开目标尖点定义。

  Scope: the radial profiles are scalar projections with spectator coordinates
  fixed.  The local balances and projected radial differentiability are explicit
  model premises; this artifact does not derive them from a fully formalized
  many-body Hamiltonian.  It imposes no nonzero-value condition and proves that
  a node forces zero projected radial derivative.  It also proves the separate
  smooth-even-profile zero-derivative result relevant to Gaussian-only models.
  No claim is made for smeared nuclei, pseudopotentials, or relativistic models.

  范围：径向剖面是其余坐标固定的标量投影。局域平衡与投影径向可微性是显式
  模型前提；本工件不从完整形式化的多体 Hamilton 量推导它们，也不附加非零值
  条件，并证明节点导致零投影径向导数。另证明与 Gaussian-only 模型相关的
  光滑偶剖面零导数结论；不对弥散核、赝势或相对论模型作结论。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

#print axioms ChemLean.KATO.kato_cusp_conditions
#print axioms ChemLean.KATO.kato_cusp_conditions_unpacked
#print axioms ChemLean.KATO.electronNuclear_cusp
#print axioms ChemLean.KATO.oppositeSpin_cusp
#print axioms ChemLean.KATO.parallelSpin_cusp
#print axioms ChemLean.KATO.radialDerivative_eq
#print axioms ChemLean.KATO.radialDerivative_eq_zero_of_value_eq_zero
#print axioms ChemLean.KATO.smooth_even_radial_derivative_zero
#print axioms ChemLean.KATO.Examples.nonempty_electronNuclear
#print axioms ChemLean.KATO.Examples.nonempty_oppositeSpin
#print axioms ChemLean.KATO.Examples.nonempty_parallelSpin
#print axioms ChemLean.KATO.Examples.nodal_channel
