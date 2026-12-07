/-
  ChemRelation — Definitions
  关系任务：TH-000053 (Hartree–Fock SCF) 与 TH-000075 (势能面驻点分类) 之间的形式化关系。

  【中文】本模块给出两侧已接受形式化之间的**符号映射**与**桥前提**：

  * 符号映射（symbol mapping）。左侧 `HFSCF.HFModel.detEnergy` 是「单一 Slater 行列式的能量泛函」，
    右侧 `PESStat.StationaryModel.potential` 是「驻点几何附近的二次势能面」。本模块把前者沿一条
    位移轨道族 `displace` 的取值与后者在 `q₀ + v` 处的取值对齐；左侧 `HFSCF.HFModel.IsHFOptimal`
    （行列式类中的变分最优）对应右侧对「任意位移能量不下降」这一条件。
  * 桥前提（bridge premise）`ChemRelation.OrbitalSurfaceBridge`：左侧的行列式能量泛函在
    `M.orbital` 附近的取值就是右侧二次势能面在 `q₀ + v` 处的取值。两侧理论卡都没有给出这一
    认同——它既不是 Fock 方程的推论，也不是 Hessian 谱定理的推论——因此本工件把它作为**显式结构**
    保留，并在 `report.json` 的 `bridge_premises` / `premise_gaps` 中登记；不引入任何无来源的物理
    前提来替代它。
  * 两个非空具体见证：`maxWitnessModel`（满足 Fock 方程但**不**变分最优的 HF 模型）与
    `minWitnessSurface`（与左侧 `HFSCF.exampleModel` 配对的单模二次势能面）。

  [English] This module gives the **symbol mapping** and the **bridge premise** between the two accepted
  formalizations:

  * Symbol mapping. The left `HFSCF.HFModel.detEnergy` is "the energy functional of a single Slater
    determinant", the right `PESStat.StationaryModel.potential` is "the quadratic potential-energy surface
    near a stationary geometry". This module aligns the value of the former along a family of displaced
    orbitals `displace` with the value of the latter at `q₀ + v`; the left
    `HFSCF.HFModel.IsHFOptimal` (variational optimality in the determinant class) corresponds to the
    right-hand condition "no displacement lowers the energy".
  * Bridge premise `ChemRelation.OrbitalSurfaceBridge`: the values of the left determinant-energy
    functional near `M.orbital` are exactly the values of the right quadratic surface at `q₀ + v`.
    Neither theory card supplies this identification — it is neither a consequence of the Fock equations
    nor of the spectral theorem for the Hessian — so this artifact keeps it as an **explicit structure**,
    registers it in `report.json` under `bridge_premises` / `premise_gaps`, and introduces no unsourced
    physical premise in its place.
  * Two non-empty concrete witnesses: `maxWitnessModel` (an HF model satisfying the Fock equations but
    **not** variationally optimal) and `minWitnessSurface` (a one-mode quadratic surface paired with the
    left `HFSCF.exampleModel`).

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Fin

namespace ChemRelation

open HFSCF PESStat

noncomputable section

/-! ### 符号映射 / Symbol mapping -/

/-- 【中文】符号映射（左侧）：行列式能量泛函在占据轨道处的取值，对应右侧 `StationaryModel.level`。

[English] Symbol mapping (left): the value of the determinant-energy functional at the occupied
orbitals, corresponding to the right `StationaryModel.level`. -/
def mappedLevel {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    (M : HFModel χ ι) : ℝ :=
  M.detEnergy M.orbital

/-- 【中文】符号映射（左侧）：行列式能量泛函在任意一组轨道上的取值，对应右侧 `StationaryModel.potential`
在位移几何处的取值。

[English] Symbol mapping (left): the value of the determinant-energy functional on an arbitrary set of
orbitals, corresponding to the right `StationaryModel.potential` at a displaced geometry. -/
def mappedEnergy {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}
    (M : HFModel χ ι) (orb : ι → χ) : ℝ :=
  M.detEnergy orb

/-- 【中文】符号映射（右侧）：二次势能面在驻点几何处的能级，对应左侧 `mappedLevel`。

[English] Symbol mapping (right): the level of the quadratic surface at the stationary geometry,
corresponding to the left `mappedLevel`. -/
def mappedSurfaceLevel {n : ℕ} (S : StationaryModel n) : ℝ :=
  S.level

/-- 【中文】符号映射（右侧）：Hessian 方向曲率（二次型），对应左侧变分最优性所排除的下降方向。

[English] Symbol mapping (right): the Hessian directional curvature (quadratic form), corresponding to
the descending directions excluded by left-hand variational optimality. -/
def mappedCurvatureForm {n : ℕ} (S : StationaryModel n) (v : Fin n → ℝ) : ℝ :=
  S.directionalCurvature v

/-! ### 桥前提 / Bridge premise -/

/-- 【中文】**桥前提**：左侧 HF 行列式能量泛函与右侧二次势能面的认同。

给定左侧模型 `M` 与右侧模型 `S`，本结构要求存在一条位移轨道族 `displace`，使得
* 零位移回到 HF 占据轨道（`displace_zero`）；
* 右侧能级就是 HF 行列式的能量（`level_eq`）；
* 右侧势能面在 `q₀ + v` 处的取值就是左侧行列式能量泛函在 `displace v` 处的取值（`potential_eq`）。

两侧理论卡都没有给出这一认同，因此它作为显式结构保留，而不是从任何一侧推导出来。注意本结构
**不**声称左侧 Fock 本征值 $\varepsilon_i$ 与右侧 Hessian 本征值 $\lambda_i$ 数值相同：本工件只用到
能量泛函层面的对齐，本征值层面的对应在 `report.json` 的 `symbol_mapping` 中记为
`not_established`。

[English] **Bridge premise**: the identification of the left HF determinant-energy functional with the
right quadratic potential-energy surface.

Given a left model `M` and a right model `S`, this structure requires a family of displaced orbitals
`displace` such that
* the zero displacement returns the HF occupied orbitals (`displace_zero`);
* the right level is the energy of the HF determinant (`level_eq`);
* the value of the right surface at `q₀ + v` is the value of the left determinant-energy functional at
  `displace v` (`potential_eq`).

Neither theory card supplies this identification, so it is kept as an explicit structure rather than
derived from either side. Note that this structure does **not** claim that the left Fock eigenvalues
$\varepsilon_i$ equal the right Hessian eigenvalues $\lambda_i$: this artifact only uses the alignment at
the level of energy functionals; the eigenvalue-level correspondence is recorded as `not_established` in
the `symbol_mapping` of `report.json`. -/
structure OrbitalSurfaceBridge.{u, v} {χ : Type u} [AddCommGroup χ] [Module ℝ χ] {ι : Type v}
    {n : ℕ} (M : HFModel χ ι) (S : StationaryModel n) : Type (max u v) where
  /-- 位移轨道族：把内坐标位移 `v` 映到一组轨道 / the family of displaced orbitals -/
  displace : (Fin n → ℝ) → (ι → χ)
  /-- 零位移回到 HF 占据轨道 / the zero displacement returns the HF occupied orbitals -/
  displace_zero : displace 0 = M.orbital
  /-- 右侧能级等于 HF 行列式的能量 / the right level equals the energy of the HF determinant -/
  level_eq : S.level = M.detEnergy M.orbital
  /-- 势能面取值与行列式能量取值一致 / the surface values agree with the determinant energies -/
  potential_eq : ∀ v : Fin n → ℝ, S.potential (S.geometry + v) = M.detEnergy (displace v)

/-! ### 具体见证：满足 Fock 方程但不变分最优的 HF 模型 / Concrete witness: an HF model satisfying the
Fock equations but not variationally optimal -/

/-- 【中文】极大点型见证模型：与左侧 `HFSCF.exampleModel` 使用同一单电子部分 `exampleH`、同一库仑算符
`exampleJ`、零交换算符与同一占据自旋轨道 $(1,1)$，因此它同样满足 Fock 方程（$\varepsilon=3$），
但其行列式能量泛函取
$\frac12\bigl(-(\chi_{1}-1)^2-2(\chi_{2}-1)^2\bigr)$，在占据轨道处为**极大**而不是极小。
它与右侧 `PESStat.StationaryModel.maximumExample`（曲率 `(-1,-2)`）配对。

[English] The maximum-type witness model: it uses the same one-electron part `exampleH`, the same Coulomb
operator `exampleJ`, the zero exchange operator and the same occupied spin-orbital $(1,1)$ as the left
`HFSCF.exampleModel`, so it also satisfies the Fock equations ($\varepsilon=3$), but its determinant-energy
functional is $\frac12\bigl(-(\chi_{1}-1)^2-2(\chi_{2}-1)^2\bigr)$, which is a **maximum** rather than a
minimum at the occupied orbital. It is paired with the right
`PESStat.StationaryModel.maximumExample` (curvatures `(-1,-2)`). -/
def maxWitnessModel : HFModel (ℝ × ℝ) Unit where
  h := exampleH
  J := exampleJ
  K := fun _ => 0
  occ := {()}
  orbital := fun _ => ((1 : ℝ), (1 : ℝ))
  detEnergy := fun orb => (1 / 2) * (-((orb ()).1 - 1) ^ 2 - 2 * ((orb ()).2 - 1) ^ 2)

/-- 【中文】极大点型见证模型的桥前提实例：其行列式能量泛函就是右侧 `maximumExample` 的二次势能面。

[English] The bridge-premise instance for the maximum-type witness model: its determinant-energy functional
is exactly the quadratic surface of the right `maximumExample`. -/
def maxBridge : OrbitalSurfaceBridge maxWitnessModel StationaryModel.maximumExample where
  displace := fun v _ => ((1 : ℝ) + v 0, (1 : ℝ) + v 1)
  displace_zero := by
    funext u
    ext <;> simp [maxWitnessModel]
  level_eq := by
    simp [maxWitnessModel, StationaryModel.maximumExample]
  potential_eq := by
    intro v
    simp only [StationaryModel.potential, StationaryModel.maximumExample, maxWitnessModel,
      Pi.add_apply, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-! ### 具体见证：与左侧 `exampleModel` 配对的单模二次势能面 / Concrete witness: a one-mode quadratic
surface paired with the left `exampleModel` -/

/-- 【中文】极小点型见证势能面：单模二次势能面，能级 $0$、驻点几何 $0$、曲率 $2$，即
$U(q)=q_0^2$。

[English] The minimum-type witness surface: a one-mode quadratic surface with level $0$, stationary
geometry $0$ and curvature $2$, i.e. $U(q)=q_0^2$. -/
def minWitnessSurface : StationaryModel 1 where
  level := 0
  geometry := fun _ => 0
  curvature := fun _ => 2

/-- 【中文】极小点型见证的桥前提实例：左侧 `HFSCF.exampleModel` 的行列式能量泛函
$((\chi_1-1)^2)$ 就是右侧 `minWitnessSurface` 的二次势能面。

[English] The bridge-premise instance for the minimum-type witness: the determinant-energy functional
$((\chi_1-1)^2)$ of the left `HFSCF.exampleModel` is exactly the quadratic surface of the right
`minWitnessSurface`. -/
def minBridge : OrbitalSurfaceBridge exampleModel minWitnessSurface where
  displace := fun v _ => ((1 : ℝ) + v 0, (1 : ℝ))
  displace_zero := by
    funext u
    ext <;> simp [exampleModel]
  level_eq := by
    simp [exampleModel, minWitnessSurface]
  potential_eq := by
    intro v
    simp only [StationaryModel.potential, minWitnessSurface, exampleModel, Pi.add_apply, sub_zero,
      Fin.sum_univ_one]
    ring

end

end ChemRelation
