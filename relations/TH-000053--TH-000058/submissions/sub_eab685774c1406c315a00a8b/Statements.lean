/-
  Relation TH-000053 ⟷ TH-000058 — 桥接定义与主声明 / bridge definitions and main statements.

  【中文】本模块先引入桥接前提 `ChemRelation.LCABridge`（别名 `ChemRelation.bridgePremise`），
  再声明并证明关系的全部结论（`ChemRelation.Result` 等）。`Definitions.lean` 只做再导出，
  因此四个模块（Definitions / Statements / Proofs / Theory）都能直接看到主声明。

  [English] This module first introduces the bridge premise `ChemRelation.LCABridge` (alias
  `ChemRelation.bridgePremise`) and then states and proves every conclusion of the relation
  (`ChemRelation.Result` and the supporting lemmas). `Definitions.lean` only re-exports, so all four
  modules (Definitions / Statements / Proofs / Theory) see the primary declaration directly.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

/-
  Relation TH-000053 ⟷ TH-000058 — bridge definitions / 桥接定义模块.

  【中文】本模块引入两理论之间的桥接对象：
  * `ChemRelation.LCABridge`：把左方（Hartree–Fock）的自旋轨道空间实例化为右方（有限原子中心基组）
    张成的函数空间——左方的占据轨道等于右方 `BASIS.expandMO` 的展开，且右方的基函数线性无关。
  * `ChemRelation.LCABridge.expansion` / `orbital_eq`：展开映射与「占据轨道 = 展开」的等式。

  [English] This module introduces the bridge object between the two theories:
  * `ChemRelation.LCABridge`: realizes the left (Hartree–Fock) spin-orbital space as the function space
    spanned by a finite atom-centered basis of the right theory — the occupied orbitals are the
    `BASIS.expandMO` expansions and the basis functions are linearly independent.
  * `ChemRelation.LCABridge.expansion` / `orbital_eq`: the expansion map and the identity
    "occupied orbital = expansion".
-/

namespace ChemRelation

/--
【中文】桥接前提：左方理论 TH-000053 的自旋轨道空间 `χ = BASIS.Vec3 → ℝ` 由右方理论 TH-000058 的
一个有限原子中心基组 `B` 张成——每个占据自旋轨道都是 `B` 上的展开 `BASIS.expandMO B (c i)`，并且
`B` 的基函数线性无关（右方 `expandMO_injective` 所需的显式假设）。该结构把右方的两条前提（有限基组、
基函数线性无关）与左方的模型（`HFSCF.HFModel`）显式地拼在一起，作为本关系的唯一桥前提。

[English] Bridge premise: the spin-orbital space `χ = BASIS.Vec3 → ℝ` of the left theory TH-000053 is
spanned by a finite atom-centered basis `B` of the right theory TH-000058 — every occupied spin-orbital
is an expansion `BASIS.expandMO B (c i)` over `B`, and the functions of `B` are linearly independent
(the explicit hypothesis required by the right `expandMO_injective`). The structure joins the two right
premises (finite basis, linear independence) with the left model (`HFSCF.HFModel`) and is the single
bridge premise of this relation.
-/
structure LCABridge (n : ℕ) (ι : Type*) where
  /-- 【中文】右方理论的有限原子中心基组。 / [English] The finite atom-centered basis of the right theory. -/
  B : BASIS.AtomCenteredBasis n
  /-- 【中文】基函数线性无关（右方 `expandMO_injective` 的显式假设）。 / [English] The basis functions are linearly independent. -/
  hindep : LinearIndependent ℝ (fun i => (B.funcs i).eval)
  /-- 【中文】左方理论的 HF 模型，其自旋轨道空间取函数空间 `BASIS.Vec3 → ℝ`。 / [English] The left HF model on the function space `BASIS.Vec3 → ℝ`. -/
  M : HFSCF.HFModel (BASIS.Vec3 → ℝ) ι
  /-- 【中文】每个占据轨道的展开系数。 / [English] The expansion coefficients of every occupied orbital. -/
  c : ι → (Fin n → ℝ)
  /-- 【中文】桥接等式：左方的占据轨道等于右方基组上的展开。 / [English] The bridge identity: each left occupied orbital is the expansion over the right basis. -/
  horbital : ∀ i, M.orbital i = BASIS.expandMO B (c i)

namespace LCABridge

variable {n : ℕ} {ι : Type*}

/--
【中文】桥前提的别名（纪律约定的名字 `bridgePremise`）：与 `LCABridge` 是同一结构。

[English] Alias for the bridge premise under the name `bridgePremise` used by the discipline; it is the
same structure as `LCABridge`.
-/
abbrev bridgePremise := LCABridge n ι

/--
【中文】桥接对象上的展开映射 `i ↦ BASIS.expandMO B (c i)`。

[English] The expansion map `i ↦ BASIS.expandMO B (c i)` carried by a bridge object.
-/
noncomputable def expansion (X : LCABridge n ι) : ι → (BASIS.Vec3 → ℝ) :=
  fun i => BASIS.expandMO X.B (X.c i)

/--
【中文】由桥接等式，左方的占据轨道族与展开族是同一个函数族。

[English] By the bridge identity the left occupied orbitals and the expansions are the same family.
-/
theorem orbital_eq (X : LCABridge n ι) : X.M.orbital = X.expansion := by
  funext i
  exact X.horbital i

end LCABridge

/-
  Relation TH-000053 ⟷ TH-000058 — statements / 主声明模块.

  【中文】本模块声明并证明本关系的全部结论：
  * `ChemRelation.expandMO_ne_zero_iff`：在线性无关基组上，「展开不等于零函数」等价于「系数向量非零」；
  * `ChemRelation.Result`（主声明）：在桥接前提下，左方 `HFSCF.HFModel.IsFockSolution` 的非零条件
    可以整体替换为「展开系数非零」——Fock 方程本身不变，转移的正是非零可容许性；
  * `ChemRelation.Result_linearity` / `Result_scalar`：桥接保持左方所需的线性结构；
  * `ChemRelation.premise_necessary`：线性无关前提不可去掉——存在基组使非零系数展开为零函数；
  * `ChemRelation.exampleBridge*`：具体见证（n = 1 常值基组、单电子恒等算符）。

  [English] This module states and proves every conclusion of the relation:
  * `ChemRelation.expandMO_ne_zero_iff`: over a linearly independent basis, "the expansion is not the
    zero function" is equivalent to "the coefficient vector is nonzero";
  * `ChemRelation.Result` (primary declaration): under the bridge premise, the nonzero condition inside
    the left `HFSCF.HFModel.IsFockSolution` can be replaced wholesale by "the expansion coefficients are
    nonzero" — the Fock equation itself is unchanged, and what transfers is exactly nonzero admissibility;
  * `ChemRelation.Result_linearity` / `Result_scalar`: the bridge preserves the linear structure the left
    theory needs;
  * `ChemRelation.premise_necessary`: the linear-independence premise cannot be dropped — there is a
    basis whose nonzero coefficients expand to the zero function;
  * `ChemRelation.exampleBridge*`: concrete witnesses (n = 1 constant basis, identity one-electron part).
-/

open scoped BigOperators

/-! ## Local bases / 本地基组（不重声明端点已接受的 `BASIS.constBasis`、`BASIS.zeroBasis`） -/

/--
【中文】见证用基组：`n = 1`、核在原点、取值为常函数 1 的基函数。

[English] Witness basis: `n = 1`, center at the origin, a single basis function constantly equal to 1.
-/
noncomputable def constBasisLocal : BASIS.AtomCenteredBasis 1 where
  funcs := fun _ => ⟨fun _ => 0, fun _ => 1⟩

/--
【中文】反例用基组：`n = 1`、取值为零函数的基函数（线性相关）。

[English] Counterexample basis: `n = 1`, a single basis function that is the zero function (linearly
dependent).
-/
noncomputable def zeroBasisLocal : BASIS.AtomCenteredBasis 1 where
  funcs := fun _ => ⟨fun _ => 0, fun _ => 0⟩

/-! ## Expansion identities / 展开恒等式 -/

/--
【中文】零系数展开为零函数。

[English] The expansion of zero coefficients is the zero function.
-/
theorem expandMO_zero_local {n : ℕ} (B : BASIS.AtomCenteredBasis n) :
    BASIS.expandMO B (0 : Fin n → ℝ) = 0 := by
  funext r
  simp [BASIS.expandMO]

/--
【中文】展开对系数可加。

[English] The expansion is additive in the coefficients.
-/
theorem expandMO_add_local {n : ℕ} (B : BASIS.AtomCenteredBasis n) (c c' : Fin n → ℝ) :
    BASIS.expandMO B (c + c') = fun r => BASIS.expandMO B c r + BASIS.expandMO B c' r := by
  funext r
  simp [BASIS.expandMO, add_mul, Finset.sum_add_distrib]

/--
【中文】展开对系数齐次。

[English] The expansion is homogeneous in the coefficients.
-/
theorem expandMO_const_mul_local {n : ℕ} (B : BASIS.AtomCenteredBasis n) (a : ℝ) (c : Fin n → ℝ) :
    BASIS.expandMO B (fun i => a * c i) = fun r => a * BASIS.expandMO B c r := by
  funext r
  simp [BASIS.expandMO, Finset.mul_sum, mul_assoc]

/--
【中文】线性无关前提下，展开为零函数蕴含系数向量为零（展开的单射性的核心）。

[English] Under linear independence, an expansion that is the zero function forces zero coefficients
(the core of the injectivity of the expansion).
-/
theorem expandMO_eq_zero {n : ℕ} (B : BASIS.AtomCenteredBasis n)
    (h : LinearIndependent ℝ (fun i => (B.funcs i).eval)) {c : Fin n → ℝ}
    (hc : BASIS.expandMO B c = 0) : c = 0 := by
  funext i
  have hsum : (∑ j : Fin n, c j • (B.funcs j).eval) = 0 := by
    funext r
    have hr := congrFun hc r
    simpa [BASIS.expandMO, smul_eq_mul] using hr
  have hz := (Fintype.linearIndependent_iff.mp h) c hsum i
  simpa using hz

/--
【中文】在线性无关的有限基组上，展开不为零函数当且仅当系数向量非零。这一等价是本关系中
「非零可容许性」得以转移的唯一依据。

[English] Over a linearly independent finite basis, the expansion is the zero function if and only if the
coefficient vector is zero. This equivalence is the only ingredient that lets nonzero admissibility
transfer in the relation.
-/
theorem expandMO_ne_zero_iff {n : ℕ} (B : BASIS.AtomCenteredBasis n)
    (h : LinearIndependent ℝ (fun i => (B.funcs i).eval)) (c : Fin n → ℝ) :
    BASIS.expandMO B c ≠ 0 ↔ c ≠ 0 := by
  constructor
  · intro hne hc
    apply hne
    funext r
    simp [BASIS.expandMO, hc]
  · intro hc hzero
    exact hc (expandMO_eq_zero B h hzero)

/-! ## Main relation / 主关系 -/

/--
【中文】主声明：在桥接前提下，左方 HF 模型的 Fock 解条件（`HFSCF.HFModel.IsFockSolution`）与
「每个占据轨道的展开系数非零、且该轨道是 Fock 算符的本征向量」等价。Fock 方程
$\hat f\chi_i=\varepsilon_i\chi_i$ 在两侧字面相同，被桥接替换的正是左方显式要求的 $\chi_i\neq0$：
在 LCAO 实现下它恰好化为系数向量非零，依据是右方线性无关前提给出的展开单射性。

[English] Primary declaration: under the bridge premise, the Fock-solution condition of the left HF model
(`HFSCF.HFModel.IsFockSolution`) is equivalent to "every occupied orbital has nonzero expansion
coefficients and is an eigenvector of the Fock operator". The Fock equation
$\hat f\chi_i=\varepsilon_i\chi_i$ is literally the same on both sides; what the bridge replaces is
exactly the left requirement $\chi_i\neq0$, which in the LCAO realization becomes "the coefficient vector
is nonzero", by the injectivity of the expansion supplied by the right linear-independence premise.
-/
theorem Result {n : ℕ} {ι : Type*} (X : LCABridge n ι) :
    X.M.IsFockSolution ↔
      (∀ i ∈ X.M.occ, X.c i ≠ 0 ∧
        ∃ ε : ℝ, X.M.fock X.M.orbital (BASIS.expandMO X.B (X.c i)) =
          ε • BASIS.expandMO X.B (X.c i)) := by
  unfold HFSCF.HFModel.IsFockSolution
  constructor
  · rintro h i hi
    obtain ⟨hne, ε, heig⟩ := h i hi
    refine ⟨?_, ε, ?_⟩
    · intro hc
      exact hne (by rw [X.horbital i, hc]; exact expandMO_zero_local X.B)
    · simpa [X.horbital i] using heig
  · rintro h i hi
    obtain ⟨hc, ε, heig⟩ := h i hi
    refine ⟨?_, ε, ?_⟩
    · rw [X.horbital i]
      exact (expandMO_ne_zero_iff X.B X.hindep (X.c i)).2 hc
    · simpa [X.horbital i] using heig

/--
【中文】桥接对系数可加：展开保持左方 Fock 算符所需的加法结构。

[English] The bridge is additive in the coefficients: the expansion preserves the additive structure the
left Fock operator needs.
-/
theorem Result_linearity {n : ℕ} (B : BASIS.AtomCenteredBasis n) (c c' : Fin n → ℝ) :
    BASIS.expandMO B (c + c') = fun r => BASIS.expandMO B c r + BASIS.expandMO B c' r :=
  expandMO_add_local B c c'

/--
【中文】桥接对标量倍齐次：展开保持左方 Fock 算符所需的数乘结构。

[English] The bridge is homogeneous: the expansion preserves the scalar structure the left Fock operator
needs.
-/
theorem Result_scalar {n : ℕ} (B : BASIS.AtomCenteredBasis n) (a : ℝ) (c : Fin n → ℝ) :
    BASIS.expandMO B (fun i => a * c i) = fun r => a * BASIS.expandMO B c r :=
  expandMO_const_mul_local B a c

/--
【中文】前提必要性（关系边界）：线性无关前提不能去掉。存在基组（右方 `zeroBasisLocal`）与**非零**
系数向量，其展开是零函数；在该基组上 `expandMO_ne_zero_iff` 的正向不成立，`ChemRelation.Result`
的非零条件转移随之失效。

[English] Necessity of the premise (relation boundary): the linear-independence premise cannot be dropped.
There is a basis (the right `zeroBasisLocal`) and a **nonzero** coefficient vector whose expansion is the
zero function; on that basis the forward direction of `expandMO_ne_zero_iff` fails, and with it the
transfer of the nonzero condition in `ChemRelation.Result`.
-/
theorem premise_necessary :
    ∃ (B : BASIS.AtomCenteredBasis 1) (c : Fin 1 → ℝ), c ≠ 0 ∧ BASIS.expandMO B c = 0 := by
  refine ⟨zeroBasisLocal, fun _ => 1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · funext r
    simp [BASIS.expandMO, zeroBasisLocal]

/-! ## Concrete witnesses / 具体见证 -/

/--
【中文】`n = 1` 常值基组的基函数线性无关。

[English] The single function of the `n = 1` constant basis is linearly independent.
-/
theorem constBasis_linearIndependent_local :
    LinearIndependent ℝ (fun i : Fin 1 => (constBasisLocal.funcs i).eval) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : (∑ j : Fin 1, g j • (constBasisLocal.funcs j).eval) 0 = 0 := by
    rw [hg]
    rfl
  simp [constBasisLocal] at h0
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  simpa using h0

/--
【中文】具体见证用的左方 HF 模型：单电子部分取恒等算符，库仑与交换算符取零，占据全部标号，
行列式能量取零；自旋轨道取常值基组上的单位系数展开。

[English] The left HF model used for the concrete witness: the one-electron part is the identity, the
Coulomb and exchange operators vanish, every label is occupied, the determinant energy is zero, and the
spin-orbital is the unit-coefficient expansion over the constant basis.
-/
noncomputable def exampleModel : HFSCF.HFModel (BASIS.Vec3 → ℝ) (Fin 1) where
  h := LinearMap.id
  J := fun _ => 0
  K := fun _ => 0
  occ := Finset.univ
  orbital := fun _ => BASIS.expandMO constBasisLocal (fun _ => (1 : ℝ))
  detEnergy := fun _ => 0

/--
【中文】具体见证：`n = 1` 的常值基组、上述 HF 模型与单位系数构成的桥接对象（非空性见证）。

[English] Concrete witness: the bridge object built from the `n = 1` constant basis, the HF model above
and unit coefficients (non-emptiness witness).
-/
noncomputable def exampleBridge : LCABridge 1 (Fin 1) where
  B := constBasisLocal
  hindep := constBasis_linearIndependent_local
  M := exampleModel
  c := fun _ => fun _ => (1 : ℝ)
  horbital := fun _ => rfl

/--
【中文】具体见证：该桥接对象的左方模型确实是 Fock 解（轨道非零，本征值 1），故 `ChemRelation.Result`
的两侧同时成立、并非空真。

[English] Concrete witness: the left model of this bridge object is indeed a Fock solution (nonzero
orbital, eigenvalue 1), so both sides of `ChemRelation.Result` hold and are not vacuous.
-/
theorem exampleBridge_isFockSolution : exampleBridge.M.IsFockSolution := by
  intro i hi
  constructor
  · intro hzero
    have hpt := congrFun hzero (fun _ => (0 : ℝ))
    simp [exampleBridge, exampleModel, BASIS.expandMO, constBasisLocal] at hpt
  · refine ⟨1, ?_⟩
    simp [exampleBridge, exampleModel, HFSCF.HFModel.fock, HFSCF.HFModel.fockOn,
      HFSCF.HFModel.meanField]

/--
【中文】具体见证：该桥接对象的展开系数非零，故 `ChemRelation.Result` 右侧的非零条件成立。

[English] Concrete witness: the expansion coefficients of this bridge object are nonzero, so the nonzero
condition on the right of `ChemRelation.Result` holds.
-/
theorem exampleBridge_coeff_ne_zero : exampleBridge.c 0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [exampleBridge] at h0

end ChemRelation
