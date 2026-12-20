/-
  ChemRelation — Statements.lean

  【中文】主声明 `ChemRelation.Result` 与被排除的相容性边界引理、非平凡具体见证。

  `ChemRelation.Result`（关系类型：conditionalComposition，条件组合）：
  对任意线性刚性转子 `R : ROTOR.RigidRotor`、任意 Morse 参数 `D_e > 0, a > 0`
  与任意 `v J : ℕ`，在符号映射（B1：`μ := R.reducedMass`、`r_e := R.re`、
  `ħ := R.hbar`）下：

  1. (`bridgePremise`) 转子结构证出 MORSE 主定理所需的三个正性前提
     `0 < R.reducedMass`、`0 < R.re`、`0 < R.hbar`；
  2. (`MorseTransfer`) 由此 `MORSE.Result` 的全部结论（曲率-频率一致、两种能量显示一致、
     间距公式、`λ = 1/(2x_e)`、束缚集合有限）在该共享参数下成立；
  3. (`QuadraticLadders`) 两套能级都是半整数量子数的二次多项式：
     `ε_v = (ħω₀)(v+½) − (ħ²a²/(2μ))(v+½)²`，`E_J = B(J+½)² − B/4`；
  4. (`curvatureBridge`) 二阶有限差为常数且符号相反，并满足精确比值律
     `(a r_e)² · Δ²_J E = − Δ²_v ε`（`Δ²_v ε = −ħ²a²/μ`，`Δ²_J E = ħ²/(μ r_e²)`）；
  5. (`AffineSpacings`, `OppositeDiscreteConvexity`) 一阶差（Morse 间距、转子步长）均为
     仿射序列且斜率异号：Morse 间距严格递减，转子步长严格递增；
  6. (`¬ ConstantSpacingMatch`) 不存在常数 `c` 使两套间距序列逐项成比例：
     天真的“常数缩放识别”被排除（可区分性/排除点）；
  7. 共享参数下 Morse 束缚能级集合有限（`MORSE.boundSet_finite`）。

  【English】Main declaration `ChemRelation.Result` plus the excluded-boundary lemma
  and a non-vacuous concrete witness.

  `ChemRelation.Result` (relation_kind: conditionalComposition): for every rigid
  linear rotor `R : ROTOR.RigidRotor`, every Morse parameters `D_e > 0, a > 0` and
  every `v J : ℕ`, under the symbol map (B1: `μ := R.reducedMass`, `r_e := R.re`,
  `ħ := R.hbar`):

  1. (`bridgePremise`) the rigid-rotor structure proves the three positivity
     hypotheses `0 < R.reducedMass`, `0 < R.re`, `0 < R.hbar` needed by MORSE;
  2. (`MorseTransfer`) hence all conclusions of `MORSE.Result` (curvature–frequency
     consistency, agreement of the two energy presentations, spacing formula,
     `λ = 1/(2x_e)`, finiteness of the bound set) hold at the shared parameters;
  3. (`QuadraticLadders`) both ladders are quadratic in the half-integer quantum
     number: `ε_v = (ħω₀)(v+½) − (ħ²a²/(2μ))(v+½)²`, `E_J = B(J+½)² − B/4`;
  4. (`curvatureBridge`) the second finite differences are constants of opposite
     sign obeying the exact ratio law `(a r_e)² · Δ²_J E = − Δ²_v ε`
     (`Δ²_v ε = −ħ²a²/μ`, `Δ²_J E = ħ²/(μ r_e²)`);
  5. (`AffineSpacings`, `OppositeDiscreteConvexity`) both first differences are
     affine sequences with slopes of opposite sign: Morse spacing strictly
     decreases, rotor step strictly increases;
  6. (`¬ ConstantSpacingMatch`) no constant `c` makes the two spacing sequences
     proportional term-by-term: the naive constant-rescaling identification is
     excluded (distinguishability / exclusion point);
  7. the Morse bound-level set at the shared parameters is finite
     (`MORSE.boundSet_finite`).
-/
import Proofs

namespace ChemRelation

noncomputable section

/-! ### Main theorem -/

/-- **Main relation theorem** (`ChemRelation.Result`): conditional composition of the
    MORSE oscillator formalization (TH-000185) and the rigid-rotor formalization
    (TH-000200) on the shared diatomic parameters `(μ, r_e, ħ) = (R.reducedMass, R.re,
    R.hbar)`. -/
theorem Result (R : ROTOR.RigidRotor) (De a : ℝ) (v J : ℕ)
    (hDe : 0 < De) (ha : 0 < a) :
    bridgePremise R De a ∧
    MorseTransfer R De a v ∧
    QuadraticLadders R De a v J ∧
    curvatureBridge R De a v J ∧
    AffineSpacings R De a v J ∧
    OppositeDiscreteConvexity R De a v J ∧
    ¬ ConstantSpacingMatch R De a ∧
    (∃ N : ℕ, ∀ k : ℕ, k ∈ morseBoundSet R De a → k < N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bridgePremise_holds R De a hDe ha
  · exact morseResult_transfer R De a v hDe ha
  · exact ⟨morseEnergy_eq_quadratic R De a v hDe ha,
      rotorEnergy_eq_halfInteger_quadratic R J⟩
  · exact curvatureBridge_holds R De a v J hDe ha
  · exact ⟨morseSpacing_eq_affine R De a v hDe ha, rotorStep_eq_affine R J⟩
  · exact ⟨morseSpacing_succ_lt R De a v hDe ha, rotorStep_succ_gt R J,
      morseSecondDiff_neg R De a v hDe ha, rotorSecondDiff_pos R J⟩
  · exact no_constant_spacing_match R De a hDe ha
  · exact morseBoundSet_finite R De a

/-! ### Exclusion point / compatibility boundary lemma -/

/-- **Exclusion-point lemma.** The naive bridge "Morse spacing is a constant multiple of
    the rigid-rotor step" is impossible for every positive `D_e, a`: the two spacing
    sequences had opposite slopes already at `n = 0, 1`. -/
theorem exclusion_constantSpacingMatch (R : ROTOR.RigidRotor) (De a : ℝ)
    (hDe : 0 < De) (ha : 0 < a) : ¬ ConstantSpacingMatch R De a :=
  no_constant_spacing_match R De a hDe ha

/-! ### Non-vacuous concrete witness -/

/-- **Concrete witness.** Instantiate the rigid rotor with `ROTOR.witnessRotor`
    (`m₁ = m₂ = 1`, `r_e = 1`, `h = 2π`, `c = 1`, so `μ = 1/2`, `ħ = 1`, `B = 1`) and the
    Morse range parameters with `D_e = 1`, `a = 1`. Then `ω₀ = 2`, `x_e = 1/2`,
    `λ = 1`, the only bound Morse level is `v = 0` with `ε₀ = ε₁ = 3/4`,
    `Δ²_v ε = −2`, `Δ²_J E = 2`, so `(a r_e)² · Δ²_J E = 1 · 2 = 2 = −(−2)`. -/
theorem witness :
    bridgePremise ROTOR.witnessRotor 1 1 ∧
    MORSE.Result 1 1 ROTOR.witnessRotor.reducedMass ROTOR.witnessRotor.re ROTOR.witnessRotor.hbar 0 ∧
    morseEnergy ROTOR.witnessRotor 1 1 0 = 3 / 4 ∧
    morseEnergy ROTOR.witnessRotor 1 1 1 = 3 / 4 ∧
    morseSpacing ROTOR.witnessRotor 1 1 0 = 0 ∧
    morseSpacing ROTOR.witnessRotor 1 1 1 = -2 ∧
    morseSecondDiff ROTOR.witnessRotor 1 1 0 = -2 ∧
    rotorStep ROTOR.witnessRotor 0 = 2 ∧
    rotorStep ROTOR.witnessRotor 1 = 4 ∧
    rotorSecondDiff ROTOR.witnessRotor 0 = 2 ∧
    ((1 : ℝ) * ROTOR.witnessRotor.re) ^ 2 * rotorSecondDiff ROTOR.witnessRotor 0
      = -morseSecondDiff ROTOR.witnessRotor 1 1 0 ∧
    (∀ k : ℕ, k ∈ morseBoundSet ROTOR.witnessRotor 1 1 → k = 0) ∧
    ¬ ConstantSpacingMatch ROTOR.witnessRotor 1 1 := by
  have hmu : ROTOR.witnessRotor.reducedMass = 1 / 2 := ROTOR.witness_reducedMass
  have hh : ROTOR.witnessRotor.hbar = 1 := ROTOR.witness_hbar
  have hre : ROTOR.witnessRotor.re = 1 := rfl
  have hω : MORSE.omega0 1 1 ROTOR.witnessRotor.reducedMass = 2 := by
    rw [hmu]
    unfold MORSE.omega0
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bridgePremise_holds ROTOR.witnessRotor 1 1 (by norm_num) (by norm_num)
  · exact MORSE.Result_proof 1 1 ROTOR.witnessRotor.reducedMass ROTOR.witnessRotor.re
      ROTOR.witnessRotor.hbar 0
  · unfold morseEnergy MORSE.epsMorse
    rw [hω, hh]
    norm_num
  · unfold morseEnergy MORSE.epsMorse
    rw [hω, hh]
    norm_num
  · rw [morseSpacing_eq_affine ROTOR.witnessRotor 1 1 0 (by norm_num) (by norm_num)]
    rw [hω, hh, hmu]
    norm_num
  · rw [morseSpacing_eq_affine ROTOR.witnessRotor 1 1 1 (by norm_num) (by norm_num)]
    rw [hω, hh, hmu]
    norm_num
  · rw [morseSecondDiff_eq ROTOR.witnessRotor 1 1 0 (by norm_num) (by norm_num), hh, hmu]
    norm_num
  · unfold rotorStep
    rw [ROTOR.witness_energy_levels.1, ROTOR.witness_energy_levels.2.1]
    norm_num
  · unfold rotorStep
    rw [ROTOR.witness_energy_levels.2.1, ROTOR.witness_energy_levels.2.2]
    norm_num
  · rw [rotorSecondDiff_eq ROTOR.witnessRotor 0, hh, hmu, hre]
    norm_num
  · have hc := curvatureBridge_holds ROTOR.witnessRotor 1 1 0 0 (by norm_num) (by norm_num)
    exact hc.2.2
  · have hlam : MORSE.lambdaParam ROTOR.witnessRotor.reducedMass 1 1 ROTOR.witnessRotor.hbar = 1 := by
      unfold MORSE.lambdaParam
      rw [hmu, hh]
      norm_num
    intro k hk
    unfold morseBoundSet at hk
    rw [hlam] at hk
    unfold MORSE.boundSet at hk
    have hk' : ((k : ℝ) + 1 / 2) < 1 := hk
    have hklt : (k : ℝ) < 1 := by linarith
    have hk1 : k < 1 := by exact_mod_cast hklt
    omega
  · exact no_constant_spacing_match ROTOR.witnessRotor 1 1 (by norm_num) (by norm_num)

end

end ChemRelation