/-
  ChemRelation — statements and primary result for the relation between
  TH-000050 Linear Variation Method (Rayleigh–Ritz) and TH-000055
  Hückel Molecular-Orbital Theory.

  【中文】主结果 `ChemRelation.Result` 在显式桥 `canonicalBridge P` 上组合
  两侧的具体声明：
  * 左端久期根谓词 `IsSecularRoot` 与右端久期方程 `SecularEquation` 等价
    （`bridge_isSecularRoot_iff`）；
  * Hückel 的三个显式 LCAO 向量 `psiPlus`、`psiZero`、`psiMinus` 是左端的
    久期解，且其 Rayleigh 商分别等于 `Eplus`、`Ezero`、`Eminus`
    （`bridge_variationalEnergy_*`）；
  * 烯丙基 π 总能量等于占据数加权的 Rayleigh 商之和
    （`bridge_totalPiEnergy_eq`）；
  * 在 `β<0` 下，左端的变分上界定理 `secular_root_ge_exact_ground` 经显式
    谱分解 `chain3SpectralResolution` 特化，重新得到右端的最小根定理
    `Eplus ≤ E`（`hückel_ground_le_of_ritz`）。

  另给出一个排除点：若试探基不是正交归一的（`S ≠ 1`），桥恒等式失效，
  左端久期根与零重叠久期方程不再一致（`bridge_zero_overlap_essential`）。

  【English】The primary result `ChemRelation.Result` composes the concrete
  declarations of both endpoints on the explicit bridge `canonicalBridge P`:
  * the left secular-root predicate `IsSecularRoot` is equivalent to the right
    secular equation `SecularEquation` (`bridge_isSecularRoot_iff`);
  * the three explicit Hückel LCAO vectors `psiPlus`, `psiZero`, `psiMinus`
    are left secular solutions, and their Rayleigh quotients equal `Eplus`,
    `Ezero`, `Eminus` respectively (`bridge_variationalEnergy_*`);
  * the allyl total π energy equals the occupation-weighted sum of Rayleigh
    quotients (`bridge_totalPiEnergy_eq`);
  * for `β<0`, the left endpoint's variational upper-bound theorem
    `secular_root_ge_exact_ground`, specialised through the explicit spectral
    decomposition `chain3SpectralResolution`, re-derives the right endpoint's
    minimal-root theorem `Eplus ≤ E` (`hückel_ground_le_of_ritz`).

  An exclusion point is also given: if the trial basis is not orthonormal
  (`S ≠ 1`), the bridge identity fails and the left secular root no longer
  agrees with the zero-overlap secular equation
  (`bridge_zero_overlap_essential`).

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

open scoped BigOperators Matrix

namespace ChemRelation

/-- 【中文】主关系陈述：在规范桥 `P` 上，左右两侧的久期问题、显式 LCAO 解、
Rayleigh 商与最小根结论同时成立。

[English] Primary relation statement: on the canonical bridge `P`, the secular
problems of both endpoints, the explicit LCAO solutions, the Rayleigh
quotients and the minimal-root conclusion all hold simultaneously. -/
def ResultStatement (P : HMO.HückelParameters) : Prop :=
  (∀ E : ℝ,
      LinearVariation.IsSecularRoot (ritzHamiltonian P) ritzBasis E ↔
        HMO.SecularEquation (HMO.chain3 P) E) ∧
  (LinearVariation.IsSecularSolution (ritzHamiltonian P) ritzBasis
      (HMO.Eplus P) HMO.psiPlus ∧
    LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiPlus =
      HMO.Eplus P) ∧
  (LinearVariation.IsSecularSolution (ritzHamiltonian P) ritzBasis
      (HMO.Ezero P) HMO.psiZero ∧
    LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiZero =
      HMO.Ezero P) ∧
  (LinearVariation.IsSecularSolution (ritzHamiltonian P) ritzBasis
      (HMO.Eminus P) HMO.psiMinus ∧
    LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiMinus =
      HMO.Eminus P) ∧
  (HMO.totalPiEnergy (HMO.orbitalEnergies P) HMO.occupationAllyl =
      2 * LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiPlus +
      1 * LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiZero) ∧
  (∀ E : ℝ, HMO.SecularEquation (HMO.chain3 P) E → HMO.Eplus P ≤ E)

/-- 【中文】**主结果**：对任意 Hückel 参数 `P` 与成键符号约定 `β<0`，规范桥
上左右两侧的全部关系成立。

[English] **Primary result**: for every Hückel parameter `P` and bonding sign
convention `β<0`, all the relations between the two endpoints hold on the
canonical bridge. -/
theorem Result (P : HMO.HückelParameters) (hβ : P.beta < 0) :
    ResultStatement P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E
    exact bridge_isSecularRoot_iff (canonicalBridge P) E
  · exact ⟨by simpa [canonicalBridge] using bridge_solution_psiPlus (canonicalBridge P),
      by simpa [canonicalBridge] using bridge_variationalEnergy_psiPlus (canonicalBridge P)⟩
  · exact ⟨by simpa [canonicalBridge] using bridge_solution_psiZero (canonicalBridge P),
      by simpa [canonicalBridge] using bridge_variationalEnergy_psiZero (canonicalBridge P)⟩
  · exact ⟨by simpa [canonicalBridge] using bridge_solution_psiMinus (canonicalBridge P),
      by simpa [canonicalBridge] using bridge_variationalEnergy_psiMinus (canonicalBridge P)⟩
  · simpa [canonicalBridge] using bridge_totalPiEnergy_eq (canonicalBridge P)
  · intro E hE
    exact hückel_ground_le_of_ritz P hβ hE

/-- 【中文】**左端驻定链在 Hückel 模型中的翻译**：若在规范桥上变分能量在
系数 `c` 处驻定且范数非零，则 `c` 满足 Hückel 久期方程组，且对应的
Rayleigh 商满足 Hückel 久期方程。这把左端的 `stationary_implies_secular`
与 `det_eq_zero_of_secular_solution` 直接搬到右端。

[English] **Translation of the left stationarity chain into the Hückel
model**: if the variational energy is stationary at `c` on the canonical
bridge and the norm is nonzero, then `c` satisfies the Hückel secular system
and the corresponding Rayleigh quotient satisfies the Hückel secular
equation.  This transports the left `stationary_implies_secular` and
`det_eq_zero_of_secular_solution` directly to the right endpoint. -/
theorem stationary_gives_hückel (P : HMO.HückelParameters) (c : Fin 3 → ℝ)
    (hden : LinearVariation.overlapDenominator ritzBasis c ≠ 0)
    (hst : LinearVariation.IsVariationalStationary (ritzHamiltonian P) ritzBasis c) :
    HMO.secularMatrix (HMO.chain3 P)
        (LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis c) *ᵥ c = 0 ∧
      HMO.SecularEquation (HMO.chain3 P)
        (LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis c) := by
  have hsec : LinearVariation.IsSecularSolution (ritzHamiltonian P) ritzBasis
      (LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis c) c :=
    LinearVariation.stationary_implies_secular (isSymm_ritz P) ritzBasis c hden hst
  have hc : c ≠ 0 :=
    LinearVariation.c_ne_zero_of_overlapDenominator_ne_zero ritzBasis c hden
  have hdet : (LinearVariation.secularMatrix (ritzHamiltonian P) ritzBasis
      (LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis c)).det = 0 :=
    LinearVariation.det_eq_zero_of_secular_solution (ritzHamiltonian P) ritzBasis _ c hc hsec
  refine ⟨?_, ?_⟩
  · exact (isSecularSolution_ritz_iff P _ c).mp hsec
  · rw [HMO.SecularEquation, HMO.secularDet, ← secularMatrix_ritz P _]
    exact hdet

/-- 【中文】**离域能的 Rayleigh 商表示**：把烯丙基 π 总能量写成占据数加权的
Rayleigh 商之和后，离域能公式与右端的 `allyl_delocalizationEnergy` 一致。

[English] **Delocalization energy in terms of Rayleigh quotients**: after
writing the allyl total π energy as the occupation-weighted sum of Rayleigh
quotients, the delocalization-energy formula agrees with the right endpoint's
`allyl_delocalizationEnergy`. -/
theorem delocalizationEnergy_eq_of_ritz (P : HMO.HückelParameters) :
    HMO.delocalizationEnergy (HMO.allylLocalizedReference P)
        (2 * LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiPlus +
          1 * LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiZero) =
      (2 * Real.sqrt 2 - 2) * (-P.beta) := by
  have h : HMO.totalPiEnergy (HMO.orbitalEnergies P) HMO.occupationAllyl =
      2 * LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiPlus +
        1 * LinearVariation.variationalEnergy (ritzHamiltonian P) ritzBasis HMO.psiZero := by
    simpa [canonicalBridge] using bridge_totalPiEnergy_eq (canonicalBridge P)
  rw [← h]
  exact HMO.allyl_delocalizationEnergy P

/-- 【中文】**排除点**：桥前提 $S=1$ 不可省略。取一维模型
$A=(2)$、试探基 $F=(2)$，则 $S=(4)\ne1$、$H=(8)$：左端久期矩阵在 $E=2$
处奇异（$8-2\cdot4=0$），但零重叠久期矩阵 $8-2\cdot1=6$ 非奇异。

[English] **Exclusion point**: the bridge premise $S=1$ cannot be dropped.
Take the one-dimensional model $A=(2)$ with trial basis $F=(2)$; then
$S=(4)\ne1$ and $H=(8)$: the left secular matrix is singular at $E=2$
($8-2\cdot4=0$), while the zero-overlap secular matrix $8-2\cdot1=6$ is
nonsingular. -/
theorem bridge_zero_overlap_essential :
    ∃ (A : LinearVariation.ExactHamiltonian 1) (F : LinearVariation.BasisFunctions 1 1),
      LinearVariation.overlapMatrix F ≠ (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      LinearVariation.IsSecularRoot A F 2 ∧
      (LinearVariation.hamiltonianMatrix A F -
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det ≠ 0 := by
  refine ⟨(!![2] : Matrix (Fin 1) (Fin 1) ℝ), (!![2] : Matrix (Fin 1) (Fin 1) ℝ),
    ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h (0 : Fin 1)) (0 : Fin 1)
    simp [LinearVariation.overlapMatrix, Matrix.mul_apply] at h00
    norm_num at h00
  · rw [LinearVariation.IsSecularRoot, LinearVariation.secularMatrix, Matrix.det_fin_one]
    simp [LinearVariation.hamiltonianMatrix, LinearVariation.overlapMatrix, Matrix.mul_apply]
    norm_num
  · rw [Matrix.det_fin_one]
    simp [LinearVariation.hamiltonianMatrix, Matrix.mul_apply]
    norm_num

/-- 【中文】**符号前提排除点**：成键约定 $\beta<0$ 不可省略。取
$\alpha=0,\ \beta=1$，则 $E_+=\sqrt2$ 不再是久期方程的最小根：$-\sqrt2$
也是根，但 $E_+\le-\sqrt2$ 不成立。

[English] **Sign-premise exclusion point**: the bonding convention $\beta<0$
cannot be dropped.  For $\alpha=0,\ \beta=1$, $E_+=\sqrt2$ is no longer the
minimal root of the secular equation: $-\sqrt2$ is also a root, but
$E_+\le-\sqrt2$ fails. -/
theorem beta_sign_essential :
    ∃ P : HMO.HückelParameters,
      0 < P.beta ∧
      HMO.SecularEquation (HMO.chain3 P) (-Real.sqrt 2) ∧
      ¬ HMO.Eplus P ≤ -Real.sqrt 2 := by
  refine ⟨{ alpha := 0, beta := 1 }, by norm_num, ?_, ?_⟩
  · rw [HMO.chain3_SecularEquation_iff]
    exact Or.inr (Or.inr (by ring))
  · simp [HMO.Eplus]

/-- 【中文】**非空具体见证**：对右端的具体参数见证
$\\alpha=0,\\ \\beta=-1$（`HMO.Examples.params`，其 `β<0` 已由
`HMO.Examples.params_beta_neg` 证明），主结果成立。

[English] **Non-empty concrete witness**: the primary result holds for the
right endpoint's concrete parameter witness $\\alpha=0,\\ \\beta=-1$
(`HMO.Examples.params`, whose `β<0` is proved by
`HMO.Examples.params_beta_neg`). -/
theorem witness : ResultStatement HMO.Examples.params :=
  Result HMO.Examples.params HMO.Examples.params_beta_neg

/-- 【中文】具体数值检查：在 $\\alpha=0,\\ \\beta=-1$ 下，`psiPlus` 的
Rayleigh 商为 $-\\sqrt2$（即 $E_+$）。

[English] Concrete numerical check: for $\\alpha=0,\\ \\beta=-1$, the
Rayleigh quotient of `psiPlus` is $-\\sqrt2$ (i.e. $E_+$). -/
theorem witness_plus_energy :
    LinearVariation.variationalEnergy (ritzHamiltonian HMO.Examples.params) ritzBasis
      HMO.psiPlus = -Real.sqrt 2 := by
  rw [show LinearVariation.variationalEnergy (ritzHamiltonian HMO.Examples.params) ritzBasis
      HMO.psiPlus = HMO.Eplus HMO.Examples.params from
    bridge_variationalEnergy_psiPlus (canonicalBridge HMO.Examples.params)]
  simp [HMO.Eplus, HMO.Examples.params]

/-- 【中文】具体数值检查：在 $\\alpha=0,\\ \\beta=-1$ 下，`psiMinus` 的
Rayleigh 商为 $+\\sqrt2$，并且 $+\\sqrt2$ 同时是左右两侧的久期根。

[English] Concrete numerical check: for $\\alpha=0,\\ \\beta=-1$, the
Rayleigh quotient of `psiMinus` is $+\\sqrt2$, and $+\\sqrt2$ is a secular
root on both sides. -/
theorem witness_minus_energy :
    LinearVariation.variationalEnergy (ritzHamiltonian HMO.Examples.params) ritzBasis
        HMO.psiMinus = Real.sqrt 2 ∧
      LinearVariation.IsSecularRoot (ritzHamiltonian HMO.Examples.params) ritzBasis
        (Real.sqrt 2) ∧
      HMO.SecularEquation (HMO.chain3 HMO.Examples.params) (Real.sqrt 2) := by
  have henergy :
      LinearVariation.variationalEnergy (ritzHamiltonian HMO.Examples.params) ritzBasis
        HMO.psiMinus = HMO.Eminus HMO.Examples.params :=
    bridge_variationalEnergy_psiMinus (canonicalBridge HMO.Examples.params)
  have henergy' : HMO.Eminus HMO.Examples.params = Real.sqrt 2 := by
    simp [HMO.Eminus, HMO.Examples.params]
  have hroot : HMO.SecularEquation (HMO.chain3 HMO.Examples.params) (Real.sqrt 2) :=
    HMO.Examples.example_secular_root
  refine ⟨by rw [henergy, henergy'], ?_, hroot⟩
  exact (bridge_isSecularRoot_iff (canonicalBridge HMO.Examples.params) (Real.sqrt 2)).mpr hroot

end ChemRelation
