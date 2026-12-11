/-
  ChemRelation — main relation statements between

  * TH-000001 "Born–Oppenheimer Approximation" (`BO`), primary card result
    `BO.domain_mono` with the auxiliary accepted results `BO.gap_eq` and
    `BO.crossing_excludes`, and
  * TH-000059 "Closed-Shell Density-Matrix Formalism" (`CSDM`), primary card
    result `CSDM.closed_shell_trace_identity` with the accepted result
    `CSDM.density_matrix_hermitian_statement`.

  ## What is and is not claimed / 主张与不主张

  The strict relation is a **conditional composition** (`conditionalComposition`),
  not an implication, a model equivalence or a result equivalence.

  `BO` consumes an abstract clamped-nuclei model: a surface is the electronic
  energy plus the nuclear repulsion.  `CSDM` produces a concrete closed-shell
  electronic energy and total molecular energy.  Under the explicit bridge
  premise `ChemRelation.bridgePremise` (the electronic energy of one designated
  `BO` state is the closed-shell electronic energy of a `CSDM` family, and the
  two nuclear repulsions agree, both read through the decoding `decode κ`),
  `ChemRelation.Result` proves:

  1. **Surface composition**: the `BO` surface of the designated state is the
     decoded `CSDM` total molecular energy.
  2. **Gap composition**: the `BO` gap between two bridged states is the
     converted difference of their electronic energies; the nuclear repulsion
     cancels on both sides.
  3. **Domain transfer**: the accepted `BO.domain_mono` applies verbatim to the
     composed surface.
  4. **Crossing exclusion**: equal electronic energies of two relevant distinct
     bridged states exclude every single-surface domain (`BO.crossing_excludes`).
  5. **Reality**: with Hermitian `H^core` and `F` the closed-shell energy is real
     (using `CSDM.density_matrix_hermitian_statement`), so the real-part
     decoding is lossless.
  6. **Boundary**: on a one-state space the `BO` single-surface predicate is
     equivalent to positivity of the thresholds, so a `CSDM`-only state space
     carries no `BO` content.
  7. **Electron number**: `CSDM.closed_shell_trace_identity` gives the same
     value $2m$ at every geometry.
  8. A concrete non-empty witness for every positive clause.

  No claim is made that either theory implies the other, that the two model
  classes coincide, that the two main theorems state the same result, or that
  `CSDM` data certify `BO` validity: gaps to other states and derivative
  couplings are outside the `CSDM` interface, and the identification of the
  clamped-nuclei electronic energy with a closed-shell SCF energy is a modelling
  premise recorded in `report.json.premise_gaps`.

  严格关系是**条件组合**（`conditionalComposition`），不是蕴含、模型内等价或结果等价。
  在显式桥前提 `ChemRelation.bridgePremise` 下，`ChemRelation.Result` 证明：势能面组合、
  能隙组合（核排斥能消去）、`BO.domain_mono` 的迁移、以电子能相等表述的交叉排除、
  厄米输入下电子能的实性、单态态空间上 `BO` 判据的空洞性、每个构型处相同的电子数 $2m$，
  以及各肯定条款的具体非空见证。不主张两理论相互蕴含、模型类重合、两条主定理表述同一结果，
  也不主张 `CSDM` 数据能认证 `BO` 的有效性：与其他态之间的能隙和导数耦合不在 `CSDM`
  接口之内，而把固定核电子能与闭壳层 SCF 能量等同起来是一项建模前提，已记入
  `report.json.premise_gaps`。

  ## Layout / 模块布局

  * `Proofs/LeftInterface.lean` — TH-000001 accepted artifact (submission
    `sub_1266695b8eaa37e931d89363`, repo commit
    `0be42584d89ebd4711015c461856d508af592f58`), namespace `BO`;
  * `Proofs/RightInterface.lean` — TH-000059 accepted artifact (submission
    `sub_5238bb2907afb2fc0405e887`, repo commit
    `acf5d3219524f61e1d491f4459472159eca98368`), namespace `CSDM`;
  * `Definitions.lean` — symbol mapping (`decode`, `SCFFamily`, `DensityFamily`),
    bridge premises (`bridgePremise`, `hermitianInputs`) and witness data;
  * `Proofs.lean` — the composition theorems, the boundary lemmas and the
    witness computations;
  * `Statements.lean` — this file: `ChemRelation.Result`,
    `ChemRelation.compatibility_boundary` and `ChemRelation.Examples`;
  * `Theory.lean` — root module with the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

open BO CSDM
open ChemLean.Kernel

universe u v

/-- **Main declaration `ChemRelation.Result`** (Chinese): the conditional
composition of `CSDM` into `BO`.  For every conversion factor `κ` and every `BO`
model with a designated state bridged to a closed-shell family:

1. the `BO` surface of the designated state is the decoded `CSDM` total energy;
2. the `BO` gap between two bridged states is `κ` times the difference of their
   electronic energies (nuclear repulsion cancels);
3. the single-surface domain of the composed state is monotone in its thresholds;
4. equal electronic energies of two relevant distinct bridged states exclude
   every single-surface domain;
5. with Hermitian core-Hamiltonian and Fock matrices the closed-shell energy is
   real and the real-part decoding is lossless;
6. on a one-state space the single-surface predicate reduces to positivity of
   the thresholds;
7. the integrated density of a closed-shell family is $2m$ at every geometry;
8. concrete witnesses exist for the clauses above, together with an exclusion
   point for the Hermiticity premise.

Every bridge premise is an explicit hypothesis (`bridgePremise`,
`hermitianInputs`, `DensityConventions`, `OrbitalsNormalized`), not an axiom.

**主声明 `ChemRelation.Result`**：`CSDM` 到 `BO` 的条件组合。对每个换算因子 `κ` 以及每个
带有桥接到闭壳层族的指定态的 `BO` 模型：(1) 指定态的 `BO` 势能面等于解码后的 `CSDM`
总能量；(2) 两个桥接态之间的 `BO` 能隙等于 `κ` 乘以二者电子能之差（核排斥能消去）；
(3) 组合态的单曲面域关于阈值单调；(4) 两个相关且不同的桥接态电子能相等时，任何阈值都
不能给出单曲面域；(5) 核哈密顿矩阵与 Fock 矩阵厄米时闭壳层能量为实数，实部解码无损；
(6) 在单态态空间上单曲面谓词退化为阈值为正；(7) 闭壳层族的积分密度在每个构型处都为
$2m$；(8) 上述条款都有具体见证，并附厄米性前提的排除点。

所有桥前提都是显式假设（`bridgePremise`、`hermitianInputs`、`DensityConventions`、
`OrbitalsNormalized`），不是公理。 -/
theorem Result :
    (∀ (κ : ℝ) {G : Type u} {S : Type v} {n m : ℕ} (M : BO.Model G S) (n₀ : S)
        (D : SCFFamily G n m), bridgePremise κ M n₀ D → ∀ R : G,
          (BO.surface M R n₀).val = (decode κ (totalEnergyAt D R)).val) ∧
    (∀ (κ : ℝ) {G : Type u} {S : Type v} {n m : ℕ} (M : BO.Model G S) (n₀ m₀ : S)
        (D₁ D₂ : SCFFamily G n m), bridgePremise κ M n₀ D₁ → bridgePremise κ M m₀ D₂ →
        ∀ R : G, (BO.gap M R n₀ m₀).val =
          κ * ((electronicEnergyAt D₂ R).re - (electronicEnergyAt D₁ R).re)) ∧
    (∀ (κ : ℝ) {G : Type u} {S : Type v} {n m : ℕ} (M : BO.Model G S) (n₀ : S)
        (D : SCFFamily G n m), bridgePremise κ M n₀ D → ∀ {ε tol ε' tol' : ℝ},
          BO.SingleSurface M n₀ ε tol → 0 < ε' → ε' ≤ ε → tol ≤ tol' →
          BO.SingleSurface M n₀ ε' tol') ∧
    (∀ (κ : ℝ) {G : Type u} {S : Type v} {n m : ℕ} (M : BO.Model G S) (n₀ m₀ : S),
        m₀ ≠ n₀ → ∀ (D₁ D₂ : SCFFamily G n m), bridgePremise κ M n₀ D₁ →
          bridgePremise κ M m₀ D₂ → ∀ R : G, M.relevant R n₀ m₀ →
            electronicEnergyAt D₂ R = electronicEnergyAt D₁ R →
            ∀ ε tol : ℝ, ¬ BO.SingleSurface M n₀ ε tol) ∧
    (∀ {n m : ℕ} (C : Fin n → Fin m → ℂ) (H F : Fin n → Fin n → ℂ), IsHermitian H →
        IsHermitian F → (electronicEnergy (densityMatrix C) H F).im = 0) ∧
    (∀ (κ : ℝ) {G : Type u} {n m : ℕ} (D : SCFFamily G n m), hermitianInputs D →
        ∀ R : G, (decode κ (electronicEnergyAt D R)).val = κ * (electronicEnergyAt D R).re ∧
          electronicEnergyAt D R = ((electronicEnergyAt D R).re : ℂ)) ∧
    (∀ {G : Type u} (M : BO.Model G Unit) (ε tol : ℝ),
        BO.SingleSurface M () ε tol ↔ 0 < ε ∧ 0 < tol) ∧
    (∀ {G : Type u} {Space : Type} {n m : ℕ} (D : DensityFamily G Space n m) (R R' : G),
        electronNumber D R = (2 * m : ℂ) ∧ electronNumber D R = electronNumber D R') ∧
    (∃ (M : BO.Model Unit Bool) (D : SCFFamily Unit 2 1),
        bridgePremise 1 M false D ∧ hermitianInputs D ∧ BO.SingleSurface M false 3 1 ∧
        ¬ BO.SingleSurface M false 4 1 ∧ ¬ BO.SingleSurface M false 3 (1 / 10) ∧
        ∀ R : Unit, (BO.surface M R false).val = -2) ∧
    (∃ (M : BO.Model Unit Bool) (D₁ D₂ : SCFFamily Unit 2 1),
        bridgePremise 1 M false D₁ ∧ bridgePremise 1 M true D₂ ∧
        hermitianInputs D₁ ∧ hermitianInputs D₂ ∧
        ∀ ε tol : ℝ, ¬ BO.SingleSurface M false ε tol) ∧
    (∃ (M : BO.Model Unit Unit) (D : SCFFamily Unit 2 1), bridgePremise 1 M () D ∧
        ∀ ε tol : ℝ, BO.SingleSurface M () ε tol ↔ 0 < ε ∧ 0 < tol) ∧
    (∃ (D : DensityFamily Unit Unit 2 1), ∀ R : Unit, electronNumber D R = 2) ∧
    ((electronicEnergy (densityMatrix badC) badH badF).im = 1 ∧ ¬ IsHermitian badH) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ G S n m M n₀ D hb R
    exact surface_compose κ M n₀ D hb R
  · intro κ G S n m M n₀ m₀ D₁ D₂ hb₁ hb₂ R
    exact gap_compose κ M n₀ m₀ D₁ D₂ hb₁ hb₂ R
  · intro κ G S n m M n₀ D hb ε tol ε' tol' h hp hg ht
    exact domain_mono_compose κ M n₀ D hb h hp hg ht
  · intro κ G S n m M n₀ m₀ hne D₁ D₂ hb₁ hb₂ R hr hdeg ε tol
    exact crossing_compose κ M n₀ m₀ hne D₁ D₂ hb₁ hb₂ R hr hdeg ε tol
  · intro n m C H F hH hF
    exact electronicEnergy_real C H F hH hF
  · intro κ G n m D hh R
    exact decode_lossless κ D R hh
  · intro G M ε tol
    exact single_state_vacuous M ε tol
  · intro G Space n m D R R'
    exact ⟨electron_number_eq D R, electron_number_invariant D R R'⟩
  · exact ⟨witnessModelA, witnessFamily1, witnessA_bridge, witness1_hermitian, witnessA_domain.1,
      witnessA_domain.2.1, witnessA_domain.2.2, witnessA_surface⟩
  · exact ⟨witnessModelB, witnessFamily1, witnessFamily2, witnessB_bridge1, witnessB_bridge2,
      witness1_hermitian, witness2_hermitian, witnessB_excluded⟩
  · exact ⟨witnessModelS, witnessFamily1, witnessS_bridge, fun _ _ => single_state_vacuous _ _ _⟩
  · exact ⟨witnessDensity, witness_density_number⟩
  · exact ⟨bad_im, bad_not_hermitian⟩

/-- **Compatibility boundary / exclusion points** (Chinese): the composition is
conditional in three ways.

1. *Composable is not single-surface.*  There are bridged closed-shell states
   with Hermitian inputs that belong to no single-surface domain, because their
   electronic energies coincide.
2. *Single-state vacuity.*  On a state space holding only the closed-shell
   determinant the `BO` criterion holds for every positive thresholds, so the
   composition alone certifies nothing about `BO` validity.
3. *Hermiticity is load-bearing.*  Without Hermitian inputs the closed-shell
   energy can be non-real, and the real-part decoding then discards a nonzero
   part of it.

**相容性边界/排除点**：组合在三个方面是有条件的。(1) 可组合不等于单曲面：存在输入厄米、
满足桥前提、却不属于任何单曲面域的闭壳层态，原因是二者电子能相等。(2) 单态空洞性：
在只含闭壳层行列式的态空间上，`BO` 判据对任何正阈值都成立，所以仅凭组合不能对 `BO`
的有效性给出任何认证。(3) 厄米性前提是实质性的：输入非厄米时闭壳层能量可以为复数，
实部解码会丢掉其中非零的部分。 -/
theorem compatibility_boundary :
    (∃ (M : BO.Model Unit Bool) (D₁ D₂ : SCFFamily Unit 2 1),
        bridgePremise 1 M false D₁ ∧ bridgePremise 1 M true D₂ ∧
          hermitianInputs D₁ ∧ hermitianInputs D₂ ∧
          ∀ ε tol : ℝ, ¬ BO.SingleSurface M false ε tol) ∧
    (∃ (M : BO.Model Unit Unit) (D : SCFFamily Unit 2 1), bridgePremise 1 M () D ∧
        ∀ ε tol : ℝ, BO.SingleSurface M () ε tol ↔ 0 < ε ∧ 0 < tol) ∧
    (¬ hermitianInputs badFamily ∧ electronicEnergyAt badFamily () = Complex.I ∧
      (decode 1 (electronicEnergyAt badFamily ())).val = 0 ∧
      electronicEnergyAt badFamily () ≠ ((electronicEnergyAt badFamily ()).re : ℂ)) :=
  ⟨⟨witnessModelB, witnessFamily1, witnessFamily2, witnessB_bridge1, witnessB_bridge2,
      witness1_hermitian, witness2_hermitian, witnessB_excluded⟩,
    ⟨witnessModelS, witnessFamily1, witnessS_bridge, fun _ _ => single_state_vacuous _ _ _⟩,
    ⟨bad_not_hermitian_inputs, bad_decode.1, bad_decode.2.1, bad_decode.2.2⟩⟩

/-- **Concrete non-empty witness** (Chinese): in a basis of two functions the
first closed-shell state has $P=\operatorname{diag}(2,0)$ and electronic energy
$\tfrac12\cdot2\cdot(-2-1)=-3$, the nuclear repulsion is $1$, so the surface is
$-2$; the second state lies $3$ energy units higher, the coupling is $1$ and
$\eta=\frac{1}{6}$.  The state is in the single-surface domain for
$(\varepsilon,tol)=(3,1)$.  The integrated density is $2$.

**具体非空见证**：在含两个基函数的基组中，第一个闭壳层态的 $P=\operatorname{diag}(2,0)$，
电子能为 $\tfrac12\cdot2\cdot(-2-1)=-3$，核排斥能为 $1$，故势能面为 $-2$；第二个态高出
$3$ 个能量单位，耦合为 $1$，$\eta=\frac16$。该态属于 $(\varepsilon,tol)=(3,1)$ 的单曲面域。
积分密度为 $2$。 -/
theorem Examples :
    electronicEnergyAt witnessFamily1 () = -3 ∧ electronicEnergyAt witnessFamily2 () = -3 ∧
      (BO.surface witnessModelA () false).val = -2 ∧
      (BO.gap witnessModelA () false true).val = 3 ∧
      BO.eta witnessModelA () false true = 1 / 6 ∧
      BO.SingleSurface witnessModelA false 3 1 ∧
      electronNumber witnessDensity () = (2 : ℂ) :=
  ⟨witness1_energy (), witness2_energy (), witnessA_surface (), witnessA_gap (), witnessA_eta (),
    witnessA_domain.1, witness_density_number ()⟩

end ChemRelation
