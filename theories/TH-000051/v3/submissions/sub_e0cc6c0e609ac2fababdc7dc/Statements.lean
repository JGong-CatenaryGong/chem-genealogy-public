/-
  TH-000051 — Nondegenerate Perturbation Theory (NDPT)
  Statements module: the card-level results and their concrete instances.

  The theory card states the Rayleigh–Schrödinger expansion for a
  nondegenerate unperturbed level `E_n⁰` with normalized eigenfunction
  `ψ_n⁰`:

  * `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`,
  * `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`,
  * `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`,

  meaningful when the matrix elements are small compared with the spacings.

  The capstone `rayleigh_schrodinger_expansion` collects the three defining
  properties of this expansion: the first-order energy is real and equals the
  expectation value, the first-order state is orthogonal to the unperturbed
  state, the residual of the eigenvalue equation vanishes at first order, and
  the second-order sum equals the expectation of `Ĥ′` in the first-order
  state.  `rayleigh_schrodinger_ground_state` and
  `rayleigh_schrodinger_small_coupling` state the sign and small-coupling
  consequences of the second-order formula.  `twoLevel_rayleigh_schrodinger`
  and `twoLevel_rayleigh_schrodinger_expansion` instantiate everything on the
  explicit two-level model, where `E₀⁽¹⁾ = 0`, `E₀⁽²⁾ = -1` and
  `ψ₀⁽¹⁾ = -ψ₁⁰`.

  理论卡 TH-000051 —— 非简并微扰论（NDPT），陈述模块：卡片级结果及其具体实例。

  理论卡给出非简并未微扰能级 `E_n⁰`（本征函数 `ψ_n⁰` 已归一化）的
  Rayleigh–Schrödinger 展开：

  * `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩`，
  * `E_n⁽²⁾ = Σ_{m≠n} |⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩|² / (E_n⁰-E_m⁰)`，
  * `ψ_n⁽¹⁾ = Σ_{m≠n} [⟨ψ_m⁰|Ĥ′|ψ_n⁰⟩/(E_n⁰-E_m⁰)] ψ_m⁰`，

  仅当矩阵元相对能级间距很小时展开才有意义。

  总定理 `rayleigh_schrodinger_expansion` 汇集该展开的三条定义性质：一级能量
  为实数且等于期望值、一级态与未微扰态正交、本征方程在一阶上的残差为零、
  二级求和等于 `Ĥ′` 在一级态中的期望值。`rayleigh_schrodinger_ground_state`
  与 `rayleigh_schrodinger_small_coupling` 给出二级公式的符号结论与
  小耦合界。`twoLevel_rayleigh_schrodinger` 与
  `twoLevel_rayleigh_schrodinger_expansion` 在显式二能级模型上实例化全部
  结论：`E₀⁽¹⁾ = 0`、`E₀⁽²⁾ = -1`、`ψ₀⁽¹⁾ = -ψ₁⁰`。
-/
import Proofs

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open scoped ComplexInnerProductSpace ComplexConjugate

namespace NDPT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The nondegenerate Rayleigh–Schrödinger expansion (card capstone).**

  Let `Ĥ = Ĥ⁰ + Ĥ′` on a complex inner-product space, let `b` be a complete
  orthonormal family of eigenfunctions of `Ĥ⁰` with real eigenvalues `E`, let
  `V` be a self-adjoint perturbation and let the level `n` be nondegenerate.
  Then:

  1. the first-order energy `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` is real;
  2. the real first-order shift is this expectation value;
  3. the first-order state `ψ_n⁽¹⁾` is orthogonal to `ψ_n⁰`;
  4. `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`;
  5. the second-order sum `E_n⁽²⁾` equals `⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`.

  **非简并 Rayleigh–Schrödinger 展开（卡片总定理）。**

  设复内积空间上 `Ĥ = Ĥ⁰ + Ĥ′`，`b` 是 `Ĥ⁰` 的完备正交归一本征函数族，
  对应实本征值 `E`，`V` 是自伴微扰，且能级 `n` 非简并。则：

  1. 一级能量 `E_n⁽¹⁾ = ⟨ψ_n⁰|Ĥ′|ψ_n⁰⟩` 为实数；
  2. 实的一级移动就是该期望值；
  3. 一级态 `ψ_n⁽¹⁾` 与 `ψ_n⁰` 正交；
  4. `(Ĥ⁰ - E_n⁰)ψ_n⁽¹⁾ + (Ĥ′ - E_n⁽¹⁾)ψ_n⁰ = 0`；
  5. 二级求和 `E_n⁽²⁾` 等于 `⟨ψ_n⁽¹⁾|Ĥ′|ψ_n⁰⟩`。 -/
theorem rayleigh_schrodinger_expansion
    (H0 : H →ₗ[ℂ] H) (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H) (n : ι)
    (hV : V.IsSymmetric) (hH0 : ∀ i, H0 (b i) = (E i : ℂ) • b i)
    (hnd : NondegenerateAt E n) :
    (firstOrderEnergy V b n).im = 0 ∧
    (firstOrderShift V b n : ℂ) = firstOrderEnergy V b n ∧
    ⟪b n, firstOrderState E V b n⟫ = 0 ∧
    (H0 (firstOrderState E V b n) - (E n : ℂ) • firstOrderState E V b n
        + V (b n) - firstOrderEnergy V b n • b n = 0) ∧
    (secondOrderEnergy E V b n : ℂ) = ⟪firstOrderState E V b n, V (b n)⟫ := by
  exact ⟨firstOrderEnergy_im_zero hV b n, firstOrderEnergy_eq_shift hV b n,
    firstOrderState_orthogonal E V b n, firstOrder_equation H0 E V b n hH0 hnd,
    secondOrderEnergy_eq_inner E V b n⟩

/-- **The second-order energy in the shifted form**
  `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`.

  **二级能量的平移形式**
  `E_n⁽²⁾ = ⟨ψ_n⁽¹⁾|(Ĥ′ - E_n⁽¹⁾)|ψ_n⁰⟩`。 -/
theorem rayleigh_schrodinger_second_order_relation (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) :
    (secondOrderEnergy E V b n : ℂ)
      = ⟪firstOrderState E V b n, V (b n) - firstOrderEnergy V b n • b n⟫ :=
  secondOrderEnergy_eq_inner_perturbation E V b n

/-- **Ground-state second-order shift.**  If `E n` is the lowest level and the
  level is nondegenerate, then the second-order correction is non-positive.

  **基态二级移动。** 若 `E n` 是最低能级且非简并，则二级修正非正。 -/
theorem rayleigh_schrodinger_ground_state (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) (hnd : NondegenerateAt E n)
    (hground : ∀ m, E n ≤ E m) :
    secondOrderEnergy E V b n ≤ 0 :=
  secondOrderEnergy_nonpos_ground E V b n hnd hground

/-- **Small-coupling validity bound.**  If all matrix elements are bounded by
  `ε` times the corresponding level spacing, the second-order correction is at
  most `ε` times the total coupling.  This makes quantitative the card's
  statement that the expansion is meaningful only when the matrix elements are
  small compared with the spacings.

  **小耦合有效性界。** 若所有矩阵元都被对应能级间距的 `ε` 倍界住，则二级
  修正不超过总耦合的 `ε` 倍。这定量表达了卡片中“仅当矩阵元远小于能级间距
  时展开才有意义”的陈述。 -/
theorem rayleigh_schrodinger_small_coupling (E : ι → ℝ) (V : H →ₗ[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (n : ι) (hnd : NondegenerateAt E n) {ε : ℝ}
    (hsmall : ∀ m, m ≠ n → ‖matrixElement V b m n‖ ≤ ε * |levelGap E n m|) :
    |secondOrderEnergy E V b n| ≤ ε * ∑ m ∈ Finset.univ.erase n, ‖matrixElement V b m n‖ :=
  secondOrderEnergy_abs_le_of_small E V b n hnd hsmall

/-- **Concrete two-level Rayleigh–Schrödinger data.**  The two-level model has
  `E₀⁽¹⁾ = 0`, `E₀⁽²⁾ = -1` and `ψ₀⁽¹⁾ = -ψ₁⁰`.

  **具体二能级 Rayleigh–Schrödinger 数据。** 二能级模型满足
  `E₀⁽¹⁾ = 0`、`E₀⁽²⁾ = -1`、`ψ₀⁽¹⁾ = -ψ₁⁰`。 -/
theorem twoLevel_rayleigh_schrodinger :
    (firstOrderEnergy twoLevelV twoLevelBasis 0).im = 0 ∧
    firstOrderEnergy twoLevelV twoLevelBasis 0 = 0 ∧
    secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 = -1 ∧
    firstOrderState twoLevelE twoLevelV twoLevelBasis 0 = - twoLevelBasis 1 := by
  refine ⟨?_, twoLevel_firstOrderEnergy, twoLevel_secondOrderEnergy, twoLevel_firstOrderState⟩
  rw [twoLevel_firstOrderEnergy]
  rfl

/-- The two-level model satisfies the hypotheses of the card capstone.

  二能级模型满足卡片总定理的全部假设。 -/
theorem twoLevel_rayleigh_schrodinger_expansion :
    (firstOrderEnergy twoLevelV twoLevelBasis 0).im = 0 ∧
    (firstOrderShift twoLevelV twoLevelBasis 0 : ℂ) = firstOrderEnergy twoLevelV twoLevelBasis 0 ∧
    ⟪twoLevelBasis 0, firstOrderState twoLevelE twoLevelV twoLevelBasis 0⟫ = 0 ∧
    (twoLevelH0 (firstOrderState twoLevelE twoLevelV twoLevelBasis 0)
        - (0 : ℂ) • firstOrderState twoLevelE twoLevelV twoLevelBasis 0
        + twoLevelV (twoLevelBasis 0)
        - firstOrderEnergy twoLevelV twoLevelBasis 0 • twoLevelBasis 0 = 0) ∧
    (secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 : ℂ)
      = ⟪firstOrderState twoLevelE twoLevelV twoLevelBasis 0, twoLevelV (twoLevelBasis 0)⟫ :=
  rayleigh_schrodinger_expansion twoLevelH0 twoLevelE twoLevelV twoLevelBasis 0
    twoLevelV_isSymmetric twoLevel_eigen twoLevel_nondegenerate

/-- The ground-state ordering in the two-level model: `E₀ = 0 ≤ E₁ = 1`.

  二能级模型中的基态序：`E₀ = 0 ≤ E₁ = 1`。 -/
theorem twoLevel_ground : ∀ m, twoLevelE 0 ≤ twoLevelE m := by
  intro m
  fin_cases m <;> simp [twoLevelE]

/-- The two-level second-order correction is non-positive, as predicted by the
  ground-state theorem.

  二能级二级修正非正，与基态定理一致。 -/
theorem twoLevel_secondOrder_nonpos :
    secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0 ≤ 0 :=
  rayleigh_schrodinger_ground_state twoLevelE twoLevelV twoLevelBasis 0
    twoLevel_nondegenerate twoLevel_ground

/-- The two-level model satisfies the small-coupling hypothesis with `ε = 1`,
  which reproduces the bound `|E₀⁽²⁾| ≤ 1` and is tight at `E₀⁽²⁾ = -1`.

  二能级模型在 `ε = 1` 时满足小耦合假设，给出界 `|E₀⁽²⁾| ≤ 1`，并在
  `E₀⁽²⁾ = -1` 处取到等号。 -/
theorem twoLevel_smallCoupling_bound :
    |secondOrderEnergy twoLevelE twoLevelV twoLevelBasis 0| ≤ 1 := by
  have hsmall : ∀ m, m ≠ (0 : Fin 2) →
      ‖matrixElement twoLevelV twoLevelBasis m 0‖ ≤ (1 : ℝ) * |levelGap twoLevelE 0 m| := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · simp [twoLevelE, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun, levelGap]
  have h := rayleigh_schrodinger_small_coupling twoLevelE twoLevelV twoLevelBasis 0
    twoLevel_nondegenerate hsmall
  simpa [twoLevelE, twoLevelV, twoLevelBasis, matrixElement_toEuclideanLin_basisFun,
    levelGap] using h

end NDPT
