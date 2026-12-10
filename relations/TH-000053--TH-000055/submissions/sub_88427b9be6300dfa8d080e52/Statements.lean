import Proofs

/-!
  Relation TH-000053 (Hartree–Fock SCF) ⟷ TH-000055 (Hückel MO) — Statements module.

  【中文】本模块给出关系主声明 `ChemRelation.Result`：在零平均场（单电子）极限下，Hartree–Fock 的
  Fock 算符退化为 Hückel 单电子算符，Fock 本征方程恰为 Hückel 久期本征方程，久期行列式与本征向量
  存在性互相支持，从而三碳链的三个 π 轨道能量 `α + √2β`、`α`、`α − √2β` 就是该 Fock 算符的本征值；
  一旦平均场非零，两个算符就可区分。本模块还给出非空具体见证（`α = 0`、`β = −1` 时的三个本征值与
  非零平均场的区分实例）。

  [English] This module states the main relation declaration `ChemRelation.Result`: in the
  zero-mean-field (one-electron) limit the Hartree–Fock Fock operator degenerates to the Hückel
  one-electron operator, the Fock eigen-equation is exactly the Hückel secular eigen-equation, the
  secular determinant and the existence of eigenvectors support each other, so the three π orbital
  energies `α + √2β`, `α`, `α − √2β` of the three-carbon chain are eigenvalues of that Fock operator;
  as soon as the mean field is nonzero the two operators are distinguishable. The module also provides
  nonempty concrete witnesses (the three eigenvalues at `α = 0`, `β = −1` and a nonzero-mean-field
  distinguishability instance).
-/

namespace ChemRelation

open HFSCF

/-- 【中文】主结果：零平均场（单电子）极限下 HF 与 HMO 的严格关系。五项合取：
(1) Fock 算符等于 Hückel 单电子算符；
(2) `ψ_+` 是 Fock 自洽解；
(3) 非零 Hückel 本征向量 ⟹ 久期行列式为零；
(4) 久期方程的每个根都有非零 Fock 本征向量；
(5) 非零平均场使 Fock 算符与单电子算符可区分。

[English] The main result: the exact relation between HF and HMO in the zero-mean-field
(one-electron) limit, as a five-fold conjunction:
(1) the Fock operator equals the Hückel one-electron operator;
(2) `ψ_+` is a Fock self-consistent solution;
(3) a nonzero Hückel eigenvector implies the secular determinant vanishes;
(4) every root of the secular equation has a nonzero Fock eigenvector;
(5) a nonzero mean field makes the Fock operator distinguishable from the one-electron operator. -/
theorem Result (P : HMO.HückelParameters) :
    (hückelHF P).fock orbital = hückelOperator P ∧
    (hückelHF P).IsFockSolution ∧
    (∀ (E : ℝ) (x : Fin 3 → ℝ), x ≠ 0 → (HMO.chain3 P).mulVec x = E • x →
      HMO.SecularEquation (HMO.chain3 P) E) ∧
    (∀ E : ℝ, HMO.SecularEquation (HMO.chain3 P) E →
      ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (hückelHF P).fock orbital x = E • x) ∧
    (∀ L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), L ≠ 0 →
      (meanFieldHF P L).fock orbital ≠ hückelOperator P) :=
  ⟨fock_eq_oneElectron P orbital, psiPlus_fock_solution P,
   fun E x hx heig => hückel_eigen_implies_secular P E x hx heig,
   fun E hE => secular_implies_fock_eigen P E hE,
   fun L hL => meanField_distinguishes P L hL⟩

/-! ### 非空具体见证 / Nonempty concrete witnesses -/

/-- 【中文】见证 1：在 `α = 0`、`β = −1` 时，`ψ_+` 是 Fock 算符的本征向量，本征值为 `−√2`。

[English] Witness 1: at `α = 0`, `β = −1`, `ψ_+` is an eigenvector of the Fock operator with
eigenvalue `−√2`. -/
theorem witness_psiPlus_eigen :
    (HMO.chain3 ⟨0, -1⟩).mulVec HMO.psiPlus = (-(Real.sqrt 2)) • HMO.psiPlus := by
  have h := HMO.chain3_mulVec_psiPlus (⟨0, -1⟩ : HMO.HückelParameters)
  simpa [HMO.Eplus] using h

/-- 【中文】见证 2：在 `α = 0`、`β = −1` 时，三个 π 轨道能量 `−√2`、`0`、`√2` 都是 Fock 算符的本征值。

[English] Witness 2: at `α = 0`, `β = −1`, the three π orbital energies `−√2`, `0`, `√2` are all
eigenvalues of the Fock operator. -/
theorem witness_eigenvalues :
    (∃ ε : ℝ, (hückelHF ⟨0, -1⟩).fock orbital HMO.psiPlus = ε • HMO.psiPlus) ∧
    (∃ ε : ℝ, (hückelHF ⟨0, -1⟩).fock orbital HMO.psiZero = ε • HMO.psiZero) ∧
    (∃ ε : ℝ, (hückelHF ⟨0, -1⟩).fock orbital HMO.psiMinus = ε • HMO.psiMinus) := by
  refine ⟨⟨-(Real.sqrt 2), ?_⟩, ⟨0, ?_⟩, ⟨Real.sqrt 2, ?_⟩⟩
  · rw [fock_equation_iff_hückel]
    simpa [HMO.Eplus] using HMO.chain3_mulVec_psiPlus (⟨0, -1⟩ : HMO.HückelParameters)
  · rw [fock_equation_iff_hückel]
    simpa [HMO.Ezero] using HMO.chain3_mulVec_psiZero (⟨0, -1⟩ : HMO.HückelParameters)
  · rw [fock_equation_iff_hückel]
    simpa [HMO.Eminus] using HMO.chain3_mulVec_psiMinus (⟨0, -1⟩ : HMO.HückelParameters)

/-- 【中文】见证 3：取平均场 `L = id`（非零），Fock 算符 `ĥ + id` 与 Hückel 单电子算符不同，故极限关系
不是恒等。

[English] Witness 3: with the nonzero mean field `L = id`, the Fock operator `ĥ + id` differs from the
Hückel one-electron operator, so the limit relation is not an identity. -/
theorem witness_meanField_distinct :
    (meanFieldHF ⟨0, -1⟩ (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))).fock orbital ≠
      hückelOperator (⟨0, -1⟩ : HMO.HückelParameters) :=
  meanField_distinguishes _ _ id_ne_zero

end ChemRelation
