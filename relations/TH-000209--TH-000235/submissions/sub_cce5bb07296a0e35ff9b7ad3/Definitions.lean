/-
Bridge definitions and symbol mapping for the relation between
TH-000209 (FOCK: Fermionic Second Quantization and Fock Algebra) and
TH-000235 (CISEAM: Conical-Intersection Seam Accessibility in a Compact
Confined Domain).

Candidate space and bridge (bilingual summary):

* Left (FOCK) contributes two ordered fermionic modes (`K = 2`, indices
  `0, 1 : Fin 2`), the real Fock space `FOCK.Fock 2` of dimension `2 ^ 2 = 4`
  with occupation basis `FOCK.fockBasis`, annihilation/creation operators
  `FOCK.ann` / `FOCK.cre` in the Jordan–Wigner convention `FOCK.jwSign`,
  mode number operators `FOCK.numOp` and total number operator
  `FOCK.totalNum`.
* Right (CISEAM) contributes the continuous real coefficients `a, b, d : Q → ℝ`
  on an arbitrary topological nuclear-coordinate space `Q`, the real symmetric
  two-level Hamiltonian `CISEAM.hamiltonian`, the adiabatic gap `CISEAM.gap`,
  the seam `CISEAM.seam`, compact confined domains `D` and confined continuous
  paths `CISEAM.ConfinedPath`.
* Bridge convention `BP1`: mode `0` carries diagonal entry `a(q)` and mode `1`
  carries diagonal entry `d(q)`; off-diagonal coupling `b(q)` multiplies the
  one-body hopping `a_0† a_1 + a_1† a_0`; all matrix entries share one real
  energy unit (plain `ℝ` in Lean, no numerical unit conversion).
* Bridge restriction `BP2`: CISEAM's two-level Hamiltonian is read as the
  restriction of the second-quantized one-body operator
  `fockHamiltonian a b d q = a(q) n̂₀ + d(q) n̂₁ + b(q) (a_0† a_1 + a_1† a_0)`
  to the one-particle sector `oneParticleSector` (`totalNum` eigenvalue `1`,
  spanned by `state10 = |1,0⟩` and `state01 = |0,1⟩`).  Nuclear coordinate
  space `Q`, domain `D`, and paths `CISEAM.ConfinedPath D` are not mapped into
  Fock space: they parametrize the coefficients of the Fock operator.

本文件定义 TH-000209（FOCK）与 TH-000235（CISEAM）关系的桥定义与符号映射。
左侧两模费米子 Fock 空间（维数 4）中的单体二次量子化算符
`a(q) n̂₀ + d(q) n̂₁ + b(q)(a_0† a_1 + a_1† a_0)` 限制到单粒子扇区
`oneParticleSector`（总粒子数算符本征值 1，由 `|1,0⟩` 与 `|0,1⟩` 张成）时，
其矩阵正是右侧 `CISEAM.hamiltonian`。核坐标空间 `Q`、紧致域 `D` 与路径不映射为
Fock 矢量，只作为 Fock 算符实系数的参数。单粒子扇区限制 `BP2` 是桥适用范围的
显式限制，并非两条理论自然等价；真空 `|0,0⟩` 与双占据态 `|1,1⟩` 在桥外。
-/

import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

set_option linter.unusedVariables false

namespace ChemRelation

noncomputable section

/-! ## Occupation basis states and the one-particle sector -/

/-- Basis state `|1,0⟩` with mode `0` occupied (`FOCK.occOne0`). -/
abbrev state10 : FOCK.Fock 2 := FOCK.fockBasis FOCK.occOne0

/-- Basis state `|0,1⟩` with mode `1` occupied (`FOCK.occOne1`). -/
abbrev state01 : FOCK.Fock 2 := FOCK.fockBasis FOCK.occOne1

/-- Doubly occupied basis state `|1,1⟩` (`FOCK.occFull2`), outside `oneParticleSector`. -/
abbrev state11 : FOCK.Fock 2 := FOCK.fockBasis FOCK.occFull2

/-- The one-particle sector `span ℝ {|1,0⟩, |0,1⟩}` of the two-mode Fock space. -/
def oneParticleSector : Submodule ℝ (FOCK.Fock 2) :=
  Submodule.span ℝ {state10, state01}

/-! ## Second-quantized Hamiltonians and adiabatic levels -/

/-- The second-quantized one-body operator on two fermionic modes with real
symmetric one-particle matrix `[[α, β], [β, γ]]`:
`α • numOp 0 + γ • numOp 1 + β • (a₀† a₁ + a₁† a₀)`. -/
def fockOneBody (α β γ : ℝ) : FOCK.Fock 2 →ₗ[ℝ] FOCK.Fock 2 :=
  α • FOCK.numOp 0 + γ • FOCK.numOp 1 +
    β • ((FOCK.cre 0).comp (FOCK.ann 1) + (FOCK.cre 1).comp (FOCK.ann 0))

/-- Parameterized fermionic one-body Hamiltonian built from CISEAM coefficient
functions `a, b, d` at nuclear coordinate `q`. -/
def fockHamiltonian {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) : FOCK.Fock 2 →ₗ[ℝ] FOCK.Fock 2 :=
  fockOneBody (a q) (b q) (d q)

/-- Upper adiabatic eigenvalue on the one-particle sector:
`E_up(q) = (a(q) + d(q) + ΔE(q)) / 2`, with `ΔE(q) = CISEAM.gap a b d q`. -/
def adiabaticUpper {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) : ℝ :=
  (a q + d q + CISEAM.gap a b d q) / 2

/-- Lower adiabatic eigenvalue on the one-particle sector:
`E_low(q) = (a(q) + d(q) - ΔE(q)) / 2`. -/
def adiabaticLower {Q : Type*} [TopologicalSpace Q] (a b d : Q → ℝ) (q : Q) : ℝ :=
  (a q + d q - CISEAM.gap a b d q) / 2

/-! ## Two-body interaction used for the out-of-sector distinguishability boundary -/

/-- Two-body density-density operator `n̂₀ n̂₁` on the two-mode Fock space. -/
def twoBodyNum : FOCK.Fock 2 →ₗ[ℝ] FOCK.Fock 2 :=
  (FOCK.numOp 0).comp (FOCK.numOp 1)

/-- Interacting two-mode fermionic Hamiltonian `fockOneBody α β γ + U • n̂₀ n̂₁`.
On `oneParticleSector` it coincides with `fockOneBody α β γ`, but shifts the
doubly occupied state energy by `U`. -/
def interactingFockOneBody (U α β γ : ℝ) : FOCK.Fock 2 →ₗ[ℝ] FOCK.Fock 2 :=
  fockOneBody α β γ + U • twoBodyNum

/-! ## Machine-readable bridge premise register -/

/-- One bridge premise with provenance and fixed status string (matching
`report.json` and `manifest.json`). -/
structure BridgePremiseRecord where
  id : String
  statement_zh : String
  statement_en : String
  source : String
  status : String
  discharged_by : String
  deriving Repr

/-- Bridge premises of this relation (`BP1`–`BP8`).  Statuses are the fixed
values of discipline v2 §5 and agree with `report.json` and `manifest.json`. -/
def bridgePremises : List BridgePremiseRecord :=
  [ { id := "BP1"
      statement_zh := "符号、模式标号与能量单位约定：右侧两个电子能级按顺序映射到左侧模式 `0`、`1`（`a(q)` 乘 `FOCK.numOp 0`，`d(q)` 乘 `FOCK.numOp 1`，`b(q)` 乘单体重叠跳跃 `a_0† a_1 + a_1† a_0`），沿用左侧 `FOCK.jwSign` 固定次序约定；`a, b, d` 与 Fock 算符系数共享同一实数能量单位（Lean 中为无量纲类型的 `ℝ`，不做数值单位换算）。"
      statement_en := "Symbol, mode-label, and energy-unit convention: the right-hand two levels map in order to left modes `0` and `1` (`a(q)` multiplies `FOCK.numOp 0`, `d(q)` multiplies `FOCK.numOp 1`, `b(q)` multiplies one-body hopping `a_0† a_1 + a_1† a_0`), keeping the left `FOCK.jwSign` ordering convention; `a, b, d` and Fock operator coefficients share one real energy unit (untyped `ℝ` in Lean, no numerical unit conversion)."
      source := "Explicit dictionary in `ChemRelation.fockOneBody` and `ChemRelation.fockHamiltonian`; uses `FOCK.numOp`, `FOCK.cre`, `FOCK.ann` and `CISEAM.hamiltonian` coefficients"
      status := "convention"
      discharged_by := "Convention encoded in definitions `ChemRelation.fockOneBody`, `ChemRelation.fockHamiltonian`, `state10`, `state01`; not a physical theorem and no unit conversion is performed." }
  , { id := "BP2"
      statement_zh := "单粒子单体二能级扇区限制：把右侧二能级 Hamilton 量 `CISEAM.hamiltonian a b d q` 解释为两模费米子单体算符 `ChemRelation.fockHamiltonian a b d q` 限制在单粒子扇区 `oneParticleSector`（`FOCK.totalNum` 本征值 1，基态 `state10`、`state01`）上的矩阵。核坐标空间 `Q`、紧致域 `D`、路径 `CISEAM.ConfinedPath D` 保持右侧原类型，仅参数化 Fock 算符系数。"
      statement_en := "One-particle one-body two-level sector restriction: the right two-level Hamiltonian `CISEAM.hamiltonian a b d q` is interpreted as the matrix on `oneParticleSector` (eigenvalue 1 of `FOCK.totalNum`, basis `state10`, `state01`) of the two-mode fermionic one-body operator `ChemRelation.fockHamiltonian a b d q`. The nuclear-coordinate space `Q`, compact domain `D`, and paths `CISEAM.ConfinedPath D` keep their right-hand types and only parametrize Fock operator coefficients."
      source := "Model-slice specialization connecting `FOCK.Fock 2` / `FOCK.totalNum` to `CISEAM.hamiltonian`; neither card asserts that a general CI two-level Hamiltonian is a one-particle sector of a two-mode Hamiltonian"
      status := "explicit_hypothesis"
      discharged_by := "Not discharged as a universal physical law; retained as the sector and dictionary restriction in the statement of `ChemRelation.Result`. Satisfiability is witnessed non-vacuously by `ChemRelation.Witness.witnessPos_Result_instance` and `ChemRelation.Witness.witnessCross_Result_instance`; its algebraic consequences (BP3) are proved." }
  , { id := "BP3"
      statement_zh := "扇区矩阵、本征对与简并缝识别（在 Lean 中已证）：在 `oneParticleSector` 上，`fockHamiltonian` 的作用与 `CISEAM.hamiltonian` 的 `Matrix.mulVec` 完全一致；`adiabaticUpper` 与 `adiabaticLower` 是具扇区内非零本征矢的本征值，其差恒等于 `CISEAM.gap`，且二者相等当且仅当 `q ∈ CISEAM.seam`。"
      statement_en := "Sector matrix, eigenpair, and degeneracy-seam identification (proved in Lean): on `oneParticleSector`, `fockHamiltonian` acts by `Matrix.mulVec` of `CISEAM.hamiltonian`; `adiabaticUpper` and `adiabaticLower` are eigenvalues with nonzero eigenvectors inside `oneParticleSector`, their difference equals `CISEAM.gap` identically, and they coincide if and only if `q ∈ CISEAM.seam`."
      source := "Proved from left `FOCK.numOp_basis`, `FOCK.totalNum_basis`, `FOCK.ann_vacuum`, `FOCK.ann_basis`, `FOCK.cre_annBasis_of`, `FOCK.cre_annBasis_zero` and right `CISEAM.seam_eq_zeroSet`"
      status := "discharged"
      discharged_by := "`ChemRelation.Result` first four conjuncts; `ChemRelation.fockHamiltonian_comb_mulVec`, `ChemRelation.eigen_pair_pure`, `ChemRelation.upper_sub_lower_eq_gap`, `ChemRelation.upper_eq_lower_iff_mem_seam`." }
  , { id := "BP4"
      statement_zh := "紧致域缝可达性的条件组合传递（在 Lean 中已证）：在右侧连续性 `Continuous a, b, d` 与紧致性 `IsCompact D` 假设下，若 `D` 避开 CI 缝，则费米子单粒子能级劈裂在 `D` 上有一致正下界 `ε > 0` 且 `D` 内连续路径不遇费米子简并点；若 `D` 与缝相交非空，则 `D` 内存在零劈裂点；对任意紧致 `D` 二分成立。"
      statement_en := "Conditional composition transfer of compact-domain seam accessibility (proved in Lean): under right continuity `Continuous a, b, d` and compactness `IsCompact D`, if `D` avoids the CI seam then the fermionic one-particle level splitting has a uniform positive lower bound `ε > 0` on `D` and no confined continuous path meets a fermionic degeneracy point; if `D` meets the seam then a zero-splitting point exists in `D`; the dichotomy holds for every compact `D`."
      source := "Right `CISEAM.exists_pos_gap_of_seam_disjoint`, `CISEAM.no_path_reaches_seam`, `CISEAM.exists_zero_gap_of_inter_nonempty`, `CISEAM.seam_accessibility_dichotomy` composed with BP3"
      status := "discharged"
      discharged_by := "Last three conjuncts of `ChemRelation.Result` together with `CISEAM.exists_pos_gap_of_seam_disjoint`, `CISEAM.no_path_reaches_seam`, `CISEAM.exists_zero_gap_of_inter_nonempty`, `CISEAM.seam_accessibility_dichotomy`." }
  , { id := "BP5"
      statement_zh := "继承右侧静态连续性与紧致性前提及静态范围：主结论保留右侧接口 `Continuous a`、`Continuous b`、`Continuous d`、`IsCompact D` 及分支前提 `D ∩ CISEAM.seam = ∅` 或 `(D ∩ CISEAM.seam).Nonempty`；不推导非绝热耦合、轨迹通量、非辐射速率或聚集对 `D` 的影响。"
      statement_en := "Inherited right-hand static continuity/compactness hypotheses and static scope: the main result keeps `Continuous a`, `Continuous b`, `Continuous d`, `IsCompact D`, and branch hypotheses `D ∩ CISEAM.seam = ∅` or `(D ∩ CISEAM.seam).Nonempty`; it derives no nonadiabatic couplings, trajectory flux, nonradiative rates, or aggregation effects on `D`."
      source := "Right interface assumptions A2–A6 and right premise gap on static accessibility (`TH-000235`)"
      status := "inherited"
      discharged_by := "Inheritance from right interface: these are explicit hypotheses of `ChemRelation.Result` and of the cited `CISEAM.*` theorems; static non-claims are respected throughout." }
  , { id := "BP6"
      statement_zh := "继承左侧有限实系数模式范围：`K = 2` 有限模式，Fock 空间 `FOCK.Fock 2` 为实值函数空间、算符为实线性映射；不声称复系数波函数/复内积结构、无限模式 Fock 空间、玻色对易关系、正规编序、Wick 定理或一般多体哈密顿量能谱已由左侧给出。"
      statement_en := "Inherited left-hand finite real-mode scope: `K = 2` finite modes, Fock space `FOCK.Fock 2` of real-valued functions with real-linear operators; no claim of complex wavefunctions/inner-product structure, infinite-mode Fock space, bosonic commutation, normal ordering, Wick's theorem, or a general many-body Hamiltonian spectrum from the left artifact."
      source := "Left interface assumptions A1, A4, A6 and left premise gaps on real coefficients, finite mode number, and coordinate-level normalization (`TH-000209`)"
      status := "inherited"
      discharged_by := "Inheritance from left scope: all Fock constructions use `K = 2` and real scalars `ℝ`; no inner-product-space or complex-wavefunction claim is made." }
  , { id := "BP7"
      statement_zh := "候选排除——完整模型内等价/整体结果等价：把完整两模 Fock 空间 `FOCK.Fock 2`（维数 4）与右侧二维能级空间等同，或在全 Fock 空间上把右侧二能级 Hamilton 量等同于单个两模算符，被明确排除。"
      statement_en := "Excluded candidate — full model equivalence / global result equivalence: identifying the full two-mode Fock space `FOCK.Fock 2` (dimension 4) with the right two-dimensional level space, or identifying CISEAM's two-level Hamiltonian with a single two-mode operator on all of Fock space, is excluded."
      source := "Dimension mismatch `FOCK.fock_dim` and extra sectors `FOCK.vacuumVec` (`totalNum = 0`) and `state11` (`totalNum = 2`) outside `oneParticleSector`"
      status := "excluded"
      discharged_by := "Refuted in Lean by `ChemRelation.full_fock_finrank_eq_four`, `ChemRelation.no_linearEquiv_full_fock_two_level`, and `ChemRelation.extra_sector_not_mem_oneParticleSector`." }
  , { id := "BP8"
      statement_zh := "候选排除——由右侧静态能隙/缝数据唯一恢复或观测等价于完整费米子 Hamilton 量：向 `fockOneBody` 加入二体相互作用 `U • n̂₀ n̂₁`（`U ≠ 0`）后，单粒子扇区谱、能级劈裂、简并缝与全部 CISEAM 静态结论完全不变，但双占据态能量改变 `U`。此外，左侧费米交换符号/JW 规范不被识别为 CI 几何相位。"
      statement_en := "Excluded candidate — unique recovery of, or observational equivalence to, the full fermionic Hamiltonian from CISEAM's static gap/seam data: adding the two-body interaction `U • n̂₀ n̂₁` (`U ≠ 0`) to `fockOneBody` leaves the one-particle spectrum, level splitting, degeneracy seam, and all CISEAM static conclusions unchanged, while shifting the doubly occupied state energy by `U`. Nor is the left fermionic exchange sign/JW gauge identified with a CI geometric phase."
      source := "Left two-body number operator built from `FOCK.numOp` (`ChemRelation.twoBodyNum`) versus right `CISEAM.gap` and `CISEAM.seam`"
      status := "excluded"
      discharged_by := "Refuted in Lean by `ChemRelation.interacting_eq_on_sector`, `ChemRelation.interacting_state11`, and `ChemRelation.interacting_differs_off_sector` (explicit witness `U = 1`, `α = β = γ = 0` in `ChemRelation.Witness.interaction_blindness_witness`)." }
  ]

end

end ChemRelation
