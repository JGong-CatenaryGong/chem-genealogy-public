import Definitions

/-!
  Relation TH-000053 (Hartree–Fock SCF) ⟷ TH-000055 (Hückel MO) — Proofs module.

  【中文】本模块证明关系主结果所需的全部引理：
  * `psiPlus_ne_zero` 等：三个 LCAO 向量非零；
  * `fock_eq_oneElectron`：零平均场下一轨道 HF 模型的 Fock 算符等于 Hückel 单电子算符；
  * `fock_equation_iff_hückel`：Fock 本征方程与 Hückel 本征方程逐点等价；
  * `psiPlus_fock_solution`：`ψ_+` 给出一个 Fock 自洽解（占据集为单元素集时）；
  * `hückel_eigen_implies_secular`：Hückel 本征向量存在 ⟹ 久期行列式为零（用
    `Matrix.exists_mulVec_eq_zero_iff`）；
  * `secular_implies_fock_eigen`：久期方程的三个根都有非零 Fock 本征向量；
  * `meanField_distinguishes`：非零平均场使 Fock 算符与单电子算符可区分；
  * 三个桥前提的解除定理。

  [English] This module proves every lemma needed by the main relation result:
  * `psiPlus_ne_zero` and friends: the three LCAO vectors are nonzero;
  * `fock_eq_oneElectron`: at zero mean field the one-orbital HF Fock operator equals the Hückel
    one-electron operator;
  * `fock_equation_iff_hückel`: the Fock eigen-equation and the Hückel eigen-equation coincide
    pointwise;
  * `psiPlus_fock_solution`: `ψ_+` gives a Fock self-consistent solution for a singleton occupied set;
  * `hückel_eigen_implies_secular`: existence of a Hückel eigenvector implies the secular determinant
    vanishes (via `Matrix.exists_mulVec_eq_zero_iff`);
  * `secular_implies_fock_eigen`: each of the three secular roots has a nonzero Fock eigenvector;
  * `meanField_distinguishes`: a nonzero mean field makes the Fock operator distinguishable from the
    one-electron operator;
  * the discharge theorems for the three bridge premises.
-/

namespace ChemRelation

open HFSCF

/-! ### 非零性 / Nonvanishing -/

theorem psiPlus_ne_zero : HMO.psiPlus ≠ 0 := by
  intro h
  have h1 := HMO.psiPlus_normalized
  rw [h] at h1
  simp at h1

theorem psiZero_ne_zero : HMO.psiZero ≠ 0 := by
  intro h
  have h1 := HMO.psiZero_normalized
  rw [h] at h1
  simp at h1

theorem psiMinus_ne_zero : HMO.psiMinus ≠ 0 := by
  intro h
  have h1 := HMO.psiMinus_normalized
  rw [h] at h1
  simp at h1

/-! ### Fock 算符的单电子极限 / The one-electron limit of the Fock operator -/

/-- 【中文】零平均场下，单占据轨道的 Fock 算符恰为 Hückel 单电子算符。

[English] At zero mean field the one-orbital Fock operator is exactly the Hückel one-electron
operator. -/
theorem fock_eq_oneElectron (P : HMO.HückelParameters) (orb : Fin 1 → (Fin 3 → ℝ)) :
    (hückelHF P).fock orb = hückelOperator P := by
  simp [HFSCF.HFModel.fock, HFSCF.HFModel.fockOn, HFSCF.HFModel.meanField, hückelHF]

/-- 【中文】带非零平均场 `L` 的 Fock 算符为 `ĥ + L`。

[English] The Fock operator with a nonzero mean field `L` is `ĥ + L`. -/
theorem fock_meanField (P : HMO.HückelParameters) (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (orb : Fin 1 → (Fin 3 → ℝ)) :
    (meanFieldHF P L).fock orb = hückelOperator P + L := by
  simp [HFSCF.HFModel.fock, HFSCF.HFModel.fockOn, HFSCF.HFModel.meanField, meanFieldHF]

/-- 【中文】Fock 本征方程与 Hückel 本征方程逐点等价。

[English] The Fock eigen-equation and the Hückel eigen-equation are pointwise equivalent. -/
theorem fock_equation_iff_hückel (P : HMO.HückelParameters) (orb : Fin 1 → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) (ε : ℝ) :
    (hückelHF P).fock orb x = ε • x ↔ (HMO.chain3 P).mulVec x = ε • x := by
  rw [fock_eq_oneElectron, hückelOperator, Matrix.mulVecLin_apply]

/-- 【中文】`ψ_+`（能量 `E_+ = α + √2 β`）是零平均场 HF 模型的一个 Fock 自洽解。

[English] `ψ_+` (energy `E_+ = α + √2 β`) is a Fock self-consistent solution of the zero-mean-field
HF model. -/
theorem psiPlus_fock_solution (P : HMO.HückelParameters) : (hückelHF P).IsFockSolution := by
  intro i _
  refine ⟨psiPlus_ne_zero, HMO.Eplus P, ?_⟩
  rw [fock_equation_iff_hückel]
  exact HMO.chain3_mulVec_psiPlus P

/-! ### 久期行列式与本征向量 / Secular determinant and eigenvectors -/

/-- 【中文】Hückel 本征向量存在 ⟹ 久期行列式 `det(H − E·1) = 0`。

[English] A nonzero Hückel eigenvector implies the secular determinant `det(H − E·1) = 0`. -/
theorem hückel_eigen_implies_secular (P : HMO.HückelParameters) (E : ℝ) (x : Fin 3 → ℝ)
    (hx : x ≠ 0) (heig : (HMO.chain3 P).mulVec x = E • x) :
    HMO.SecularEquation (HMO.chain3 P) E := by
  show (HMO.secularMatrix (HMO.chain3 P) E).det = 0
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x, hx, ?_⟩
  simp only [HMO.secularMatrix, HMO.overlapMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  rw [heig]
  exact sub_self _

/-- 【中文】久期方程的每个根都有非零 Fock 本征向量（分别取 `ψ_+`、`ψ_0`、`ψ_-`）。

[English] Each root of the secular equation has a nonzero Fock eigenvector (`ψ_+`, `ψ_0`, `ψ_-`
respectively). -/
theorem secular_implies_fock_eigen (P : HMO.HückelParameters) (E : ℝ)
    (hE : HMO.SecularEquation (HMO.chain3 P) E) :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (hückelHF P).fock orbital x = E • x := by
  rw [HMO.chain3_SecularEquation_iff] at hE
  rcases hE with h | h | h
  · subst h
    exact ⟨HMO.psiPlus, psiPlus_ne_zero, by
      rw [fock_equation_iff_hückel]; exact HMO.chain3_mulVec_psiPlus P⟩
  · subst h
    exact ⟨HMO.psiZero, psiZero_ne_zero, by
      rw [fock_equation_iff_hückel]; exact HMO.chain3_mulVec_psiZero P⟩
  · subst h
    exact ⟨HMO.psiMinus, psiMinus_ne_zero, by
      rw [fock_equation_iff_hückel]; exact HMO.chain3_mulVec_psiMinus P⟩

/-! ### 可区分性 / Distinguishability -/

/-- 【中文】非零平均场使 Fock 算符严格区别于单电子 Hückel 算符，因此该关系是真极限而非恒等。

[English] A nonzero mean field makes the Fock operator strictly differ from the one-electron Hückel
operator, so the relation is a genuine regime limit rather than an identity. -/
theorem meanField_distinguishes (P : HMO.HückelParameters)
    (L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (hL : L ≠ 0) :
    (meanFieldHF P L).fock orbital ≠ hückelOperator P := by
  rw [fock_meanField]
  intro h
  exact hL (by
    have h' := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => f - hückelOperator P) h
    simpa using h')

/-- 【中文】恒等算符非零，用于可区分性见证。

[English] The identity operator is nonzero, used as a distinguishability witness. -/
theorem id_ne_zero : (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ≠ 0 := by
  intro h
  have h' := congrArg (fun f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) => f (fun _ => (1:ℝ))) h
  have h'' := congrFun h' 0
  norm_num at h''

/-! ### 桥前提的解除 / Discharge of the bridge premises -/

theorem hückelSymbolBridge (P : HMO.HückelParameters) : HückelSymbolBridge P where
  diag_eq i := HMO.hückelMatrix_diag P HMO.chain3_isHückelAdjacency i
  bond_eq i j h := by
    have hne : i ≠ j := by
      intro hij
      subst hij
      simp [HMO.chain3Adjacency] at h
    show HMO.hückelMatrix P HMO.chain3Adjacency i j = P.beta
    rw [HMO.hückelMatrix_offdiag P hne, h, mul_one]

theorem zeroMeanFieldBridge (P : HMO.HückelParameters) : ZeroMeanFieldBridge P where
  fock_eq := fock_eq_oneElectron P orbital

theorem occupiedOrbitalBridge (P : HMO.HückelParameters) : OccupiedOrbitalBridge P where
  ne_zero := psiPlus_ne_zero
  eigen := ⟨HMO.Eplus P, by
    rw [fock_equation_iff_hückel]
    exact HMO.chain3_mulVec_psiPlus P⟩

end ChemRelation
