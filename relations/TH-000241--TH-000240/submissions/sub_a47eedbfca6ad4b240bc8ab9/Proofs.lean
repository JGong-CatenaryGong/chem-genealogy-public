/-
  Proofs for the relation between TH-000241 (Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State) and TH-000240 (Two-Site Frenkel Exciton
  Bright and Dark State Selection).

  The substantive content is a conditional composition under the explicit
  bridge premise `ChemRelation.bridgePremise Mplus Mminus κ μ`:

  * at `Q = 0`, the left rate functional `C ‖μ₀‖²` agrees with the right
    Frenkel rate functional `κ |μ|²` for both `μ_+` and `μ_-`;
  * for parallel dipoles the right dark eigenstate has `μ_- = 0`, hence the
    aligned left `-` model is Condon-dark (`μ₀ = 0`) with `k_r(0) = 0`, while
    the left Herzberg–Teller theorems make `k_r(Q) = κ ‖b‖² Q²` strictly
    positive at `Q ≠ 0` when `b ≠ 0`, and give mean rate
    `κ ‖b‖² variance` over a zero-mean environment;
  * the right bright eigenstate has `|μ_+|² = 2|μ|²`, matching the left
    `Q = 0` rate `2 κ |μ|² = 2 × monomer rate` when `0 < κ`.

  This is not a model or result equivalence: the right model excludes vibronic
  coupling and has no nuclear coordinate, while the left activation result
  lives on the `Q ≠ 0` / environmental-variance extension.

  此处证明 TH-000241 与 TH-000240 在显式桥前提
  `ChemRelation.bridgePremise Mplus Mminus κ μ` 下的条件组合：`Q=0` 时左速率
  泛函 `C‖μ₀‖²` 与右 Frenkel 速率泛函 `κ|μ|²` 对 `μ_+`、`μ_-` 一致；平行偶极
  下右暗本征态满足 `μ_-=0`，因此对齐后的左 `-` 模型为 Condon 暗态且
  `k_r(0)=0`，而左 Herzberg–Teller 定理给出 `k_r(Q)=κ‖b‖²Q²`，在 `Q≠0`、
  `b≠0` 时严格为正，零均值环境下平均速率为 `κ‖b‖² variance`；右亮本征态
  `|μ_+|²=2|μ|²` 在 `Q=0` 与左速率 `2κ|μ|²=2×单体速率` 一致。这不是模型
  等价或结果等价：右模型不含振动耦合且没有核坐标，左激活结果位于 `Q≠0`/环境
  方差扩张上。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option linter.unusedVariables false

noncomputable section

namespace ChemRelation

open MeasureTheory

/-- The parallel-dipole dark transition dipole vanishes as a vector:
`μ_- = (μ - μ)/√2 = 0`.

平行偶极暗态跃迁偶极作为矢量为零：`μ_- = (μ - μ)/√2 = 0`。 -/
theorem euclid_muMinus_parallel (μ : FRENKEL2.Dipole) :
    euclid (FRENKEL2.muMinus μ μ) = 0 := by
  ext i
  simp [euclid, FRENKEL2.muMinus]

/-- The antiparallel-dipole dark transition dipole vanishes as a vector:
`μ_+^{anti} = (μ + (-μ))/√2 = 0`.

反平行偶极暗态跃迁偶极作为矢量为零：`μ_+^{anti} = (μ + (-μ))/√2 = 0`。 -/
theorem euclid_muPlus_antiparallel (μ : FRENKEL2.Dipole) :
    euclid (FRENKEL2.muPlus μ (-μ)) = 0 := by
  ext i
  simp [euclid, FRENKEL2.muPlus]

/-- **Definitional rate-law alignment (bridge discharge).**  Whenever a left
model has `C = κ` and zero-displacement dipole `μ₀ = euclid μ`, its
`Q = 0` radiative rate equals the right Frenkel rate `κ |μ|²`.

**定义性速率律对齐（桥前提消去）。** 只要左模型满足 `C = κ` 且零位移偶极
`μ₀ = euclid μ`，其 `Q = 0` 辐射速率就等于右 Frenkel 速率 `κ |μ|²`。 -/
theorem rate_at_zero_eq_right
    (M : HTVIB.Model (EuclideanSpace ℝ (Fin 3)))
    (κ : ℝ) (μ : FRENKEL2.Dipole)
    (hC : M.C = κ) (hmu : M.mu0 = euclid μ) :
    M.radiativeRate 0 = FRENKEL2.radiativeRate κ μ := by
  unfold HTVIB.Model.radiativeRate FRENKEL2.radiativeRate
  have hdip : M.truncatedDipole 0 = M.mu0 := by
    unfold HTVIB.Model.truncatedDipole
    simp
  rw [hdip, hmu, hC, norm_sq_euclid]

/-- **Main relation theorem.**  Under the explicit bridge premise
`bridgePremise Mplus Mminus κ μ`, the right parallel-pair Frenkel selection
rules and rates compose with the left first-order Herzberg–Teller Condon-dark
results as packaged in `ResultStatement`.

**主关系定理。** 在显式桥前提 `bridgePremise Mplus Mminus κ μ` 下，右工件
平行偶极 Frenkel 选择定则与速率同左工件一阶 Herzberg–Teller Condon 暗态结果
条件组合，得到 `ResultStatement` 所打包的结论。 -/
theorem result
    (Mplus Mminus : HTVIB.Model (EuclideanSpace ℝ (Fin 3)))
    (κ : ℝ) (μ : FRENKEL2.Dipole)
    (hbridge : bridgePremise Mplus Mminus κ μ)
    (Γ₁ Γ₂ : HTVIB.Environment) (Q : ℝ) :
    ResultStatement Mplus Mminus κ μ Γ₁ Γ₂ Q := by
  have hCplus : Mplus.C = κ := bridgePremise_C_plus hbridge
  have hCminus : Mminus.C = κ := bridgePremise_C_minus hbridge
  have hmuplus : Mplus.mu0 = euclid (FRENKEL2.muPlus μ μ) :=
    bridgePremise_mu0_plus hbridge
  have hmuminus : Mminus.mu0 = euclid (FRENKEL2.muMinus μ μ) :=
    bridgePremise_mu0_minus hbridge
  have hsel : FRENKEL2.ParallelSelection μ :=
    FRENKEL2.parallel_selection_rules μ
  have hrad : FRENKEL2.ParallelRadiativeSelection κ μ :=
    FRENKEL2.parallel_radiative_rates κ μ
  have hCondon : Mminus.IsCondonDark := by
    unfold HTVIB.Model.IsCondonDark
    rw [hmuminus]
    exact euclid_muMinus_parallel μ
  have hmunit : Mminus.mu0 = 0 := hCondon
  have hdark_rate_eq :
      Mminus.radiativeRate 0 =
        FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ μ) :=
    rate_at_zero_eq_right Mminus κ (FRENKEL2.muMinus μ μ) hCminus hmuminus
  have hdark_right_zero :
      FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ μ) = 0 := hrad.2
  have hdark_zero : Mminus.radiativeRate 0 = 0 := by
    rw [hdark_rate_eq, hdark_right_zero]
  have hbright_rate_eq :
      Mplus.radiativeRate 0 =
        FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ μ) :=
    rate_at_zero_eq_right Mplus κ (FRENKEL2.muPlus μ μ) hCplus hmuplus
  have hbright_twice :
      Mplus.radiativeRate 0 = 2 * FRENKEL2.monomerRate κ μ := by
    rw [hbright_rate_eq]
    exact hrad.1
  have hbright_pos :
      0 < FRENKEL2.dipoleNormSq μ →
        0 < FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ μ) := by
    intro hnorm
    have hκpos : 0 < κ := by
      rw [← hCplus]
      exact Mplus.C_pos
    exact FRENKEL2.bright_channel_rate_positive κ μ hκpos hnorm
  have hrateQ :
      Mminus.radiativeRate Q = κ * ‖Mminus.b‖ ^ 2 * Q ^ 2 := by
    rw [HTVIB.rate_of_condonDark Mminus hmunit Q, hCminus]
  have hposQ :
      Q ≠ 0 → Mminus.b ≠ 0 → 0 < Mminus.radiativeRate Q := by
    intro hQ hb
    exact HTVIB.rate_pos_of_condonDark Mminus hmunit hb hQ
  have hmean :
      Γ₁.mean = 0 →
        ∫ q, Mminus.radiativeRate q ∂Γ₁.μ =
          κ * ‖Mminus.b‖ ^ 2 * Γ₁.variance := by
    intro hmean1
    rw [HTVIB.meanRate_eq_variance Mminus hmunit Γ₁ hmean1, hCminus]
  have hdistinct :
      Γ₁.mean = 0 → Γ₂.mean = 0 → Mminus.b ≠ 0 →
        Γ₁.variance ≠ Γ₂.variance →
        ∫ q, Mminus.radiativeRate q ∂Γ₁.μ ≠
          ∫ q, Mminus.radiativeRate q ∂Γ₂.μ := by
    intro hmean1 hmean2 hb hvar
    exact HTVIB.meanRate_ne_of_variance_ne Mminus hmunit hb
      Γ₁ Γ₂ hmean1 hmean2 hvar
  have hmean_pos :
      Γ₁.mean = 0 → 0 < Γ₁.variance → Mminus.b ≠ 0 →
        FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ μ) = 0 ∧
          0 < ∫ q, Mminus.radiativeRate q ∂Γ₁.μ := by
    intro hmean1 hvarpos hb
    constructor
    · exact hdark_right_zero
    · rw [HTVIB.meanRate_eq_variance Mminus hmunit Γ₁ hmean1, hCminus]
      have hκpos : 0 < κ := by
        rw [← hCminus]
        exact Mminus.C_pos
      have hbpos : 0 < ‖Mminus.b‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hb)
      exact mul_pos (mul_pos hκpos hbpos) hvarpos
  exact ⟨hsel, hrad, hCondon, hdark_rate_eq, hdark_zero, hdark_right_zero,
    hbright_rate_eq, hbright_twice, hbright_pos, hrateQ, hposQ, hmean,
    hdistinct, hmean_pos⟩

/-- **Antiparallel specialization.**  When the right dipoles are antiparallel,
`μ_1 = μ`, `μ_2 = -μ`, the `+` state is the dark eigenstate
(`μ_+^{anti} = 0`) and the `-` state is bright (`|μ_-^{anti}|² = 2|μ|²`).
The left model aligned with the dark `+` dipole is Condon-dark; its rate is
`κ ‖b‖² Q²`, positive at `Q ≠ 0` when `b ≠ 0`, while the aligned bright `-`
model reproduces the right bright rate `2 × monomer` at `Q = 0`.

**反平行特化。** 当右偶极反平行 `μ_1=μ`、`μ_2=-μ` 时，`+` 态为暗本征态
（`μ_+^{anti}=0`），`-` 态为亮态（`|μ_-^{anti}|²=2|μ|²`）。与暗 `+` 偶极
对齐的左模型为 Condon 暗态，其速率为 `κ‖b‖²Q²`，在 `Q≠0`、`b≠0` 时为正；
与亮 `-` 偶极对齐的左模型在 `Q=0` 复现右亮态速率 `2×单体`。 -/
theorem result_antiparallel
    (Mdark Mbright : HTVIB.Model (EuclideanSpace ℝ (Fin 3)))
    (κ : ℝ) (μ : FRENKEL2.Dipole)
    (hCdark : Mdark.C = κ) (hCbright : Mbright.C = κ)
    (hmudark : Mdark.mu0 = euclid (FRENKEL2.muPlus μ (-μ)))
    (hmubright : Mbright.mu0 = euclid (FRENKEL2.muMinus μ (-μ)))
    (Q : ℝ) :
    FRENKEL2.AntiparallelSelection μ ∧
  FRENKEL2.AntiparallelRadiativeSelection κ μ ∧
  Mdark.IsCondonDark ∧
  Mdark.radiativeRate 0 = 0 ∧
  Mbright.radiativeRate 0 = 2 * FRENKEL2.monomerRate κ μ ∧
  Mdark.radiativeRate Q = κ * ‖Mdark.b‖ ^ 2 * Q ^ 2 ∧
  (Q ≠ 0 → Mdark.b ≠ 0 → 0 < Mdark.radiativeRate Q) := by
  have hsel : FRENKEL2.AntiparallelSelection μ :=
    FRENKEL2.antiparallel_selection_rules μ
  have hrad : FRENKEL2.AntiparallelRadiativeSelection κ μ :=
    FRENKEL2.antiparallel_radiative_rates κ μ
  have hCondon : Mdark.IsCondonDark := by
    unfold HTVIB.Model.IsCondonDark
    rw [hmudark]
    exact euclid_muPlus_antiparallel μ
  have hmunit : Mdark.mu0 = 0 := hCondon
  have hdark_eq :
      Mdark.radiativeRate 0 =
        FRENKEL2.radiativeRate κ (FRENKEL2.muPlus μ (-μ)) :=
    rate_at_zero_eq_right Mdark κ (FRENKEL2.muPlus μ (-μ)) hCdark hmudark
  have hdark_zero : Mdark.radiativeRate 0 = 0 := by
    rw [hdark_eq, hrad.1]
  have hbright_eq :
      Mbright.radiativeRate 0 =
        FRENKEL2.radiativeRate κ (FRENKEL2.muMinus μ (-μ)) :=
    rate_at_zero_eq_right Mbright κ (FRENKEL2.muMinus μ (-μ)) hCbright hmubright
  have hbright_twice :
      Mbright.radiativeRate 0 = 2 * FRENKEL2.monomerRate κ μ := by
    rw [hbright_eq]
    exact hrad.2
  have hrateQ :
      Mdark.radiativeRate Q = κ * ‖Mdark.b‖ ^ 2 * Q ^ 2 := by
    rw [HTVIB.rate_of_condonDark Mdark hmunit Q, hCdark]
  have hposQ :
      Q ≠ 0 → Mdark.b ≠ 0 → 0 < Mdark.radiativeRate Q := by
    intro hQ hb
    exact HTVIB.rate_pos_of_condonDark Mdark hmunit hb hQ
  exact ⟨hsel, hrad, hCondon, hdark_zero, hbright_twice, hrateQ, hposQ⟩

end ChemRelation
