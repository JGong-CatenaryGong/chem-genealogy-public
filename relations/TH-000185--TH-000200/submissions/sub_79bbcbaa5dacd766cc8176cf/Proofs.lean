/-
  ChemRelation — Proofs.lean

  【中文】证明主体：把两套接口在共享二原子参数 (μ, r_e, ħ) 下对齐后，逐步证明
  * 正性桥前提 `bridgePremise_holds` 与 MORSE 主定理的迁移 `morseResult_transfer`；
  * 两套能级公式关于半整数量子数的二次形式
    （`morseEnergy_eq_quadratic`、`rotorEnergy_eq_halfInteger_quadratic`）；
  * 二阶有限差闭式与比值律（`morseSecondDiff_eq`、`rotorSecondDiff_eq`、
    `curvatureBridge_holds`）；
  * 一阶差（间距/步长）的仿射形式与相反单调性
    （`morseSpacing_eq_affine`、`rotorStep_eq_affine`、`morseSpacing_succ_lt`、
    `rotorStep_succ_gt`、`morseSecondDiff_neg`、`rotorSecondDiff_pos`）；
  * 被排除的常数比例匹配 `no_constant_spacing_match`；
  * 共享参数下 Morse 束缚能级集合的有限性 `morseBoundSet_finite`。

  【English】Proof body: after aligning the two interfaces on the shared diatomic
  parameters (μ, r_e, ħ) we prove
  * the positivity bridge premise `bridgePremise_holds` and the transport of the
    MORSE main theorem `morseResult_transfer`;
  * the quadratic forms of both ladders in their half-integer quantum numbers
    (`morseEnergy_eq_quadratic`, `rotorEnergy_eq_halfInteger_quadratic`);
  * the closed forms of the second finite differences and the ratio law
    (`morseSecondDiff_eq`, `rotorSecondDiff_eq`, `curvatureBridge_holds`);
  * the affine forms of the first differences and the opposite monotonicity
    (`morseSpacing_eq_affine`, `rotorStep_eq_affine`, `morseSpacing_succ_lt`,
    `rotorStep_succ_gt`, `morseSecondDiff_neg`, `rotorSecondDiff_pos`);
  * the excluded constant-proportionality matching `no_constant_spacing_match`;
  * finiteness of the Morse bound-level set at the shared parameters
    `morseBoundSet_finite`.
-/
import Definitions

namespace ChemRelation

noncomputable section

/-! ### B2: positivity premises discharged by the rigid-rotor structure -/

/-- Bridge premise B2 is discharged for every rigid rotor `R` and every
    `D_e > 0`, `a > 0`. -/
theorem bridgePremise_holds (R : ROTOR.RigidRotor) (De a : ℝ)
    (hDe : 0 < De) (ha : 0 < a) : bridgePremise R De a :=
  ⟨hDe, ha, R.reducedMass_pos, R.re_pos, R.hbar_pos⟩

/-- Transport of the conditional MORSE main theorem: with `μ := R.reducedMass`,
    `r_e := R.re`, `ħ := R.hbar`, the three positivity hypotheses `0 < μ`, `0 < r_e`,
    `0 < ħ` are discharged by the rigid-rotor interface, so `MORSE.Result` holds
    for every `v : ℕ`. -/
theorem morseResult_transfer (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) : MorseTransfer R De a v :=
  MORSE.Result_proof De a R.reducedMass R.re R.hbar v hDe R.reducedMass_pos ha R.hbar_pos R.re_pos

/-- The Planck-constant convention of the two interfaces agrees on the shared symbol map:
    `MORSE.planckConstant R.hbar = 2π R.hbar = R.constants.h`. -/
theorem planck_convention_compatible (R : ROTOR.RigidRotor) :
    MORSE.planckConstant R.hbar = R.constants.h := by
  unfold MORSE.planckConstant
  exact (ROTOR.RigidRotor.h_eq_two_pi_hbar R).symm

/-! ### Quadratic forms in the half-integer quantum number -/

/-- Morse levels at the shared parameters, in half-integer form:
    `ε_v = (ħ ω₀) (v + 1/2) − (ħ² a² / (2 μ)) (v + 1/2)²`.  The quadratic
    coefficient `− ħ² a² / (2 μ)` no longer contains `D_e`. -/
theorem morseEnergy_eq_quadratic (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) :
    morseEnergy R De a v
      = R.hbar * MORSE.omega0 De a R.reducedMass * ((v : ℝ) + 1 / 2)
        - (R.hbar ^ 2 * a ^ 2 / (2 * R.reducedMass)) * ((v : ℝ) + 1 / 2) ^ 2 := by
  unfold morseEnergy MORSE.epsMorse
  have hω : (MORSE.omega0 De a R.reducedMass) ^ 2 = 2 * De * a ^ 2 / R.reducedMass :=
    MORSE.omega0_sq hDe R.reducedMass_pos ha
  have hmu : R.reducedMass ≠ 0 := ne_of_gt R.reducedMass_pos
  have hDe0 : De ≠ 0 := ne_of_gt hDe
  have hsub : (R.hbar * MORSE.omega0 De a R.reducedMass * ((v : ℝ) + 1 / 2)) ^ 2 / (4 * De)
      = (R.hbar ^ 2 * a ^ 2 / (2 * R.reducedMass)) * ((v : ℝ) + 1 / 2) ^ 2 := by
    calc (R.hbar * MORSE.omega0 De a R.reducedMass * ((v : ℝ) + 1 / 2)) ^ 2 / (4 * De)
        = R.hbar ^ 2 * (MORSE.omega0 De a R.reducedMass) ^ 2
            * ((v : ℝ) + 1 / 2) ^ 2 / (4 * De) := by ring
      _ = R.hbar ^ 2 * (2 * De * a ^ 2 / R.reducedMass)
            * ((v : ℝ) + 1 / 2) ^ 2 / (4 * De) := by rw [hω]
      _ = (R.hbar ^ 2 * a ^ 2 / (2 * R.reducedMass)) * ((v : ℝ) + 1 / 2) ^ 2 := by
            field_simp [hmu, hDe0]
            ring
  rw [hsub]

/-- Rigid-rotor levels in half-integer form:
    `E_J = B (J + 1/2)² − B / 4`. -/
theorem rotorEnergy_eq_halfInteger_quadratic (R : ROTOR.RigidRotor) (J : ℕ) :
    R.energy J
      = R.rotationalConstant * (((J : ℝ) + 1 / 2) ^ 2) - R.rotationalConstant / 4 := by
  rw [R.energy_eq_rotationalConstant_mul J]
  ring

/-! ### Second finite differences and the curvature ratio law -/

/-- Morse second finite difference: `ε_{v+2} − 2 ε_{v+1} + ε_v = − ħ² a² / μ`. -/
theorem morseSecondDiff_eq (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) :
    morseSecondDiff R De a v = -(R.hbar ^ 2 * a ^ 2) / R.reducedMass := by
  unfold morseSecondDiff
  rw [morseEnergy_eq_quadratic R De a (v + 2) hDe ha,
    morseEnergy_eq_quadratic R De a (v + 1) hDe ha,
    morseEnergy_eq_quadratic R De a v hDe ha]
  push_cast
  have hmu : R.reducedMass ≠ 0 := ne_of_gt R.reducedMass_pos
  field_simp [hmu]
  ring

/-- Rigid-rotor second finite difference: `E_{J+2} − 2 E_{J+1} + E_J = ħ² / (μ r_e²)`. -/
theorem rotorSecondDiff_eq (R : ROTOR.RigidRotor) (J : ℕ) :
    rotorSecondDiff R J = R.hbar ^ 2 / (R.reducedMass * R.re ^ 2) := by
  unfold rotorSecondDiff
  rw [R.energy_eq_rotationalConstant_mul (J + 2),
    R.energy_eq_rotationalConstant_mul (J + 1),
    R.energy_eq_rotationalConstant_mul J]
  unfold ROTOR.RigidRotor.rotationalConstant ROTOR.RigidRotor.momentOfInertia
  push_cast
  have hmu : R.reducedMass ≠ 0 := ne_of_gt R.reducedMass_pos
  have hre : R.re ≠ 0 := ne_of_gt R.re_pos
  field_simp [hmu, hre]
  ring

/-- Bridge premise B3 is discharged: the two constant second differences are
    nonzero of opposite sign and their ratio is `− (a r_e)²`. -/
theorem curvatureBridge_holds (R : ROTOR.RigidRotor) (De a : ℝ) (v J : ℕ)
    (hDe : 0 < De) (ha : 0 < a) : curvatureBridge R De a v J := by
  refine ⟨morseSecondDiff_eq R De a v hDe ha, rotorSecondDiff_eq R J, ?_⟩
  rw [morseSecondDiff_eq R De a v hDe ha, rotorSecondDiff_eq R J]
  have hmu : R.reducedMass ≠ 0 := ne_of_gt R.reducedMass_pos
  have hre : R.re ≠ 0 := ne_of_gt R.re_pos
  field_simp [hmu, hre]

/-- Opposite discrete convexity: the Morse second difference is strictly negative,
    the rotor second difference strictly positive. -/
theorem morseSecondDiff_neg (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) : morseSecondDiff R De a v < 0 := by
  rw [morseSecondDiff_eq R De a v hDe ha, neg_div]
  have hpos : 0 < (R.hbar ^ 2 * a ^ 2) / R.reducedMass :=
    div_pos (mul_pos (pow_pos R.hbar_pos 2) (pow_pos ha 2)) R.reducedMass_pos
  linarith

theorem rotorSecondDiff_pos (R : ROTOR.RigidRotor) (J : ℕ) :
    0 < rotorSecondDiff R J := by
  rw [rotorSecondDiff_eq R J]
  exact div_pos (pow_pos R.hbar_pos 2) (mul_pos R.reducedMass_pos (pow_pos R.re_pos 2))

/-! ### First differences: affine spacing sequences and opposite monotonicity -/

/-- `morseSpacing` is the genuine adjacent difference of `morseEnergy`. -/
theorem morseSpacing_eq_step (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) :
    morseSpacing R De a v = morseEnergy R De a (v + 1) - morseEnergy R De a v := by
  unfold morseSpacing morseEnergy
  exact (MORSE.spacing_eq hDe v).symm

/-- Morse spacing in affine form in `v + 1`:
    `ε_{v+1} − ε_v = (ħ ω₀) − (ħ² a² / μ) (v + 1)`. -/
theorem morseSpacing_eq_affine (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) :
    morseSpacing R De a v
      = R.hbar * MORSE.omega0 De a R.reducedMass
        - (R.hbar ^ 2 * a ^ 2 / R.reducedMass) * ((v : ℝ) + 1) := by
  have hω : (MORSE.omega0 De a R.reducedMass) ^ 2 = 2 * De * a ^ 2 / R.reducedMass :=
    MORSE.omega0_sq hDe R.reducedMass_pos ha
  have hmu : R.reducedMass ≠ 0 := ne_of_gt R.reducedMass_pos
  have hDe0 : De ≠ 0 := ne_of_gt hDe
  have hkey : (R.hbar * MORSE.omega0 De a R.reducedMass) ^ 2 / (2 * De)
      = R.hbar ^ 2 * a ^ 2 / R.reducedMass := by
    have h1 : (R.hbar * MORSE.omega0 De a R.reducedMass) ^ 2 / (2 * De)
        = R.hbar ^ 2 * (MORSE.omega0 De a R.reducedMass) ^ 2 / (2 * De) := by ring
    rw [h1, hω]
    field_simp [hmu, hDe0]
  unfold morseSpacing MORSE.spacing MORSE.anharmonicity
  calc R.hbar * MORSE.omega0 De a R.reducedMass
        * (1 - 2 * (R.hbar * MORSE.omega0 De a R.reducedMass / (4 * De)) * ((v : ℝ) + 1))
      = R.hbar * MORSE.omega0 De a R.reducedMass
        - ((R.hbar * MORSE.omega0 De a R.reducedMass) ^ 2 / (2 * De)) * ((v : ℝ) + 1) := by ring
    _ = R.hbar * MORSE.omega0 De a R.reducedMass
        - (R.hbar ^ 2 * a ^ 2 / R.reducedMass) * ((v : ℝ) + 1) := by rw [hkey]

/-- Rigid-rotor step in affine form in `J + 1`:
    `E_{J+1} − E_J = (ħ² / (μ r_e²)) (J + 1)`. -/
theorem rotorStep_eq_affine (R : ROTOR.RigidRotor) (J : ℕ) :
    rotorStep R J = (R.hbar ^ 2 / (R.reducedMass * R.re ^ 2)) * ((J : ℝ) + 1) := by
  unfold rotorStep
  rw [R.energy_step J]
  unfold ROTOR.RigidRotor.rotationalConstant ROTOR.RigidRotor.momentOfInertia
  push_cast
  have hmu : R.reducedMass ≠ 0 := ne_of_gt R.reducedMass_pos
  have hre : R.re ≠ 0 := ne_of_gt R.re_pos
  field_simp [hmu, hre]

/-- Differentiating the affine form: `spacing (v+1) − spacing v = − ħ² a² / μ`. -/
theorem morseSpacing_succ_sub (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) :
    morseSpacing R De a (v + 1) - morseSpacing R De a v
      = -(R.hbar ^ 2 * a ^ 2) / R.reducedMass := by
  rw [morseSpacing_eq_affine R De a (v + 1) hDe ha, morseSpacing_eq_affine R De a v hDe ha]
  push_cast
  ring

/-- `step (J+1) − step J = ħ² / (μ r_e²)`. -/
theorem rotorStep_succ_sub (R : ROTOR.RigidRotor) (J : ℕ) :
    rotorStep R (J + 1) - rotorStep R J = R.hbar ^ 2 / (R.reducedMass * R.re ^ 2) := by
  rw [rotorStep_eq_affine R (J + 1), rotorStep_eq_affine R J]
  push_cast
  ring

/-- The Morse spacing is strictly decreasing in `v`. -/
theorem morseSpacing_succ_lt (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ)
    (hDe : 0 < De) (ha : 0 < a) :
    morseSpacing R De a (v + 1) < morseSpacing R De a v := by
  have h := morseSpacing_succ_sub R De a v hDe ha
  rw [neg_div] at h
  have hpos : 0 < (R.hbar ^ 2 * a ^ 2) / R.reducedMass :=
    div_pos (mul_pos (pow_pos R.hbar_pos 2) (pow_pos ha 2)) R.reducedMass_pos
  linarith

/-- The rigid-rotor step is strictly increasing in `J`. -/
theorem rotorStep_succ_gt (R : ROTOR.RigidRotor) (J : ℕ) :
    rotorStep R J < rotorStep R (J + 1) := by
  have h := rotorStep_succ_sub R J
  have hpos : 0 < R.hbar ^ 2 / (R.reducedMass * R.re ^ 2) :=
    div_pos (pow_pos R.hbar_pos 2) (mul_pos R.reducedMass_pos (pow_pos R.re_pos 2))
  linarith

/-- **Exclusion of the naive spacing matching (B4).** There is no constant `c` such
    that the Morse spacing sequence equals `c` times the rigid-rotor step sequence
    term-by-term.  (Comparing at `n = 0` and `n = 1` forces `ħ ω₀ = 0`, contradicting
    positivity of `ħ`, `a`, `D_e`, `μ`.) -/
theorem no_constant_spacing_match (R : ROTOR.RigidRotor) (De a : ℝ)
    (hDe : 0 < De) (ha : 0 < a) : ¬ ConstantSpacingMatch R De a := by
  rintro ⟨c, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  rw [morseSpacing_eq_affine R De a 0 hDe ha] at h0
  rw [morseSpacing_eq_affine R De a 1 hDe ha] at h1
  rw [rotorStep_eq_affine R 0] at h0
  rw [rotorStep_eq_affine R 1] at h1
  norm_num at h0 h1
  have hA0 : R.hbar * MORSE.omega0 De a R.reducedMass = 0 := by linarith
  have hωpos : 0 < MORSE.omega0 De a R.reducedMass := by
    unfold MORSE.omega0
    exact mul_pos ha (Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hDe) R.reducedMass_pos))
  have hApos : 0 < R.hbar * MORSE.omega0 De a R.reducedMass :=
    mul_pos R.hbar_pos hωpos
  linarith

/-- Finiteness of the Morse bound-level set at the shared parameters (from
    `MORSE.boundSet_finite`). -/
theorem morseBoundSet_finite (R : ROTOR.RigidRotor) (De a : ℝ) :
    ∃ N : ℕ, ∀ k : ℕ, k ∈ morseBoundSet R De a → k < N :=
  MORSE.boundSet_finite

end

end ChemRelation