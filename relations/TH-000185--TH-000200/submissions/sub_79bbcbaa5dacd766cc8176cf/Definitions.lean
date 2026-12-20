/-
  ChemRelation — Definitions.lean

  【中文】桥接定义与符号映射（TH-000185 MORSE ↔ TH-000200 ROTOR）。

  * 符号映射（约定 B1）：对同一个线性双原子分子，把 Morse 振子接口的约化质量 `μ`、
    平衡间距 `r_e` 与约化 Planck 常量 `ħ` 分别读作刚性转子结构 `RigidRotor` 的
    `R.reducedMass`、`R.re` 与 `R.hbar`（后者由 kernel 常量 `h` 定义为 `h/(2π)`）。
  * `morseEnergy`/`morseSpacing`/`morseSecondDiff` 是 `MORSE.epsMorse`/`MORSE.spacing`
    在该共享参数下的直接实例化；`rotorStep`/`rotorSecondDiff` 是转子能级的相邻差与
    二阶有限差；`morseBoundSet` 是共享参数下的 `MORSE.boundSet`。
  * 桥前提 B2（`bridgePremise`）：MORSE 主定理对 (μ, r_e, ħ) 要求的三个正性假设，
    在符号映射下由 `RigidRotor` 的结构字段与 `reducedMass_pos`/`hbar_pos` 证出
    （discharged，见 `bridgePremise_holds`）。
  * 桥前提 B3（`curvatureBridge`）：两套能级关于各自量子数的二阶有限差为常数，
    符号相反，并满足精确比值律 `(a r_e)^2 · Δ²_J E = − Δ²_v ε`
    （discharged，见 `curvatureBridge_holds`）。
  * `NoConstantSpacingMatch`：被排除的天真识别（B4）——不存在常数 `c` 使 Morse 间距序列
    与转子步长序列逐项成比例（由 `no_constant_spacing_match` 反驳）。

  【English】Bridge definitions and symbol mapping (TH-000185 MORSE ↔ TH-000200 ROTOR).

  * Symbol map (convention B1): for one and the same linear diatomic, the Morse-oscillator
    parameters `μ`, `r_e`, `ħ` are read as the rigid-rotor fields `R.reducedMass`, `R.re`
    and `R.hbar` (the latter derived in the kernel from `h` as `h/(2π)`).
  * `morseEnergy`/`morseSpacing`/`morseSecondDiff` instantiate `MORSE.epsMorse`/
    `MORSE.spacing` at that shared parameter set; `rotorStep`/`rotorSecondDiff` are the
    rotor's adjacent step and second finite difference; `morseBoundSet` is `MORSE.boundSet`
    at the shared parameters.
  * Bridge premise B2 (`bridgePremise`): the three positivity hypotheses that the MORSE main
    theorem asks of (μ, r_e, ħ) are proved from the `RigidRotor` fields and
    `reducedMass_pos`/`hbar_pos` (discharged, see `bridgePremise_holds`).
  * Bridge premise B3 (`curvatureBridge`): the second finite differences of the two ladders
    in their own quantum numbers are constants of opposite sign obeying the exact ratio law
    `(a r_e)^2 · Δ²_J E = − Δ²_v ε` (discharged, see `curvatureBridge_holds`).
  * `NoConstantSpacingMatch`: the excluded naive identification (B4) — no constant `c` makes
    the Morse spacing sequence proportional term-by-term to the rotor step sequence
    (refuted by `no_constant_spacing_match`).
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic

namespace ChemRelation

noncomputable section

/-! ### Symbol mapping (B1): shared diatomic parameters -/

/-- Shared reduced mass: the Morse parameter `μ` is the rigid rotor's `reducedMass`
    `m₁ m₂ / (m₁ + m₂)`. -/
def sharedMu (R : ROTOR.RigidRotor) : ℝ := R.reducedMass

/-- Shared equilibrium separation: the Morse coordinate origin `r_e` is the rigid
    rotor's fixed bond length `R.re`. -/
def sharedRe (R : ROTOR.RigidRotor) : ℝ := R.re

/-- Shared reduced Planck constant: the Morse parameter `ħ` is the rigid rotor's
    `hbar = h / (2π)`. -/
def sharedHbar (R : ROTOR.RigidRotor) : ℝ := R.hbar

/-! ### Instantiations of both interfaces at the shared parameters -/

/-- Morse bound levels `ε_v` evaluated at the diatomic parameters `(μ, r_e, ħ)` of `R`
    and Morse parameters `(D_e, a)`. -/
def morseEnergy (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ) : ℝ :=
  MORSE.epsMorse R.hbar (MORSE.omega0 De a R.reducedMass) De v

/-- Morse adjacent level spacing `ε_{v+1} − ε_v` at the diatomic parameters of `R`. -/
def morseSpacing (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ) : ℝ :=
  MORSE.spacing R.hbar (MORSE.omega0 De a R.reducedMass) De v

/-- Rigid-rotor adjacent energy step `E_{J+1} − E_J` at `R`. -/
def rotorStep (R : ROTOR.RigidRotor) (J : ℕ) : ℝ :=
  R.energy (J + 1) - R.energy J

/-- Morse second finite difference `ε_{v+2} − 2 ε_{v+1} + ε_v` in the vibrational
    quantum number. -/
def morseSecondDiff (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ) : ℝ :=
  morseEnergy R De a (v + 2) - 2 * morseEnergy R De a (v + 1) + morseEnergy R De a v

/-- Rigid-rotor second finite difference `E_{J+2} − 2 E_{J+1} + E_J` in the
    rotational quantum number. -/
def rotorSecondDiff (R : ROTOR.RigidRotor) (J : ℕ) : ℝ :=
  R.energy (J + 2) - 2 * R.energy (J + 1) + R.energy J

/-- Morse bound-level index set `{v : ℕ | v + 1/2 < λ}` at the diatomic parameters of `R`. -/
def morseBoundSet (R : ROTOR.RigidRotor) (De a : ℝ) : Set ℕ :=
  MORSE.boundSet (MORSE.lambdaParam R.reducedMass De a R.hbar)

/-- The dimensionless ratio `(a r_e)^2` between the Morse range parameter and the bond length. -/
def rangeBondRatioSq (R : ROTOR.RigidRotor) (a : ℝ) : ℝ := (a * R.re) ^ 2

/-! ### Composite statements compared at the shared parameters -/

/-- Transport of the conditional MORSE main theorem onto the diatomic parameters of `R`:
    every conclusion of `MORSE.Result` at `(D_e, a, R.reducedMass, R.re, R.hbar)`.
    (The hypotheses `0 < μ`, `0 < r_e`, `0 < ħ` are discharged by `bridgePremise`.) -/
def MorseTransfer (R : ROTOR.RigidRotor) (De a : ℝ) (v : ℕ) : Prop :=
  MORSE.curvatureStatement De a R.reducedMass ∧
  MORSE.formsAgreeStatement R.hbar (MORSE.omega0 De a R.reducedMass) De v ∧
  MORSE.spacingStatement R.hbar (MORSE.omega0 De a R.reducedMass) De v ∧
  MORSE.lambdaStatement R.reducedMass De a R.hbar (MORSE.omega0 De a R.reducedMass) ∧
  MORSE.finitenessStatement (MORSE.lambdaParam R.reducedMass De a R.hbar)

/-- Both ladders are quadratic polynomials in their half-integer quantum number. -/
def QuadraticLadders (R : ROTOR.RigidRotor) (De a : ℝ) (v J : ℕ) : Prop :=
  (morseEnergy R De a v
      = R.hbar * MORSE.omega0 De a R.reducedMass * ((v : ℝ) + 1 / 2)
        - (R.hbar ^ 2 * a ^ 2 / (2 * R.reducedMass)) * ((v : ℝ) + 1 / 2) ^ 2) ∧
  (R.energy J
      = R.rotationalConstant * (((J : ℝ) + 1 / 2) ^ 2) - R.rotationalConstant / 4)

/-- Both first-difference sequences (Morse spacing, rotor step) are affine in the
    quantum number, with closed-form slopes of opposite sign. -/
def AffineSpacings (R : ROTOR.RigidRotor) (De a : ℝ) (v J : ℕ) : Prop :=
  (morseSpacing R De a v
      = R.hbar * MORSE.omega0 De a R.reducedMass
        - (R.hbar ^ 2 * a ^ 2 / R.reducedMass) * ((v : ℝ) + 1)) ∧
  (rotorStep R J
      = (R.hbar ^ 2 / (R.reducedMass * R.re ^ 2)) * ((J : ℝ) + 1))

/-- Opposite discrete convexity: the Morse spacing strictly decreases, the rigid-rotor
    step strictly increases, and the second differences have opposite signs. -/
def OppositeDiscreteConvexity (R : ROTOR.RigidRotor) (De a : ℝ) (v J : ℕ) : Prop :=
  (morseSpacing R De a (v + 1) < morseSpacing R De a v) ∧
  (rotorStep R J < rotorStep R (J + 1)) ∧
  (morseSecondDiff R De a v < 0 ∧ 0 < rotorSecondDiff R J)

/-! ### Bridge premises -/

/-- **Bridge premise B2 (positivity / premise discharge).** The hypotheses
    `0 < μ`, `0 < r_e`, `0 < ħ` that `MORSE.Result` asks for are supplied by the
    rigid-rotor structure once `μ, r_e, ħ` are read through the shared-parameter map.
    Discharged by `bridgePremise_holds`. -/
def bridgePremise (R : ROTOR.RigidRotor) (De a : ℝ) : Prop :=
  0 < De ∧ 0 < a ∧ 0 < R.reducedMass ∧ 0 < R.re ∧ 0 < R.hbar

/-- **Bridge premise B3 (quadratic-ladder / curvature ratio law).** Both ladders are
    quadratic in their half-integer quantum number: their second finite differences
    are the constants `− ħ² a² / μ` (Morse, concave) and `ħ² / (μ r_e²)` (rotor, convex),
    related by the dimensionless factor `(a r_e)^2`. Discharged by
    `curvatureBridge_holds`. -/
def curvatureBridge (R : ROTOR.RigidRotor) (De a : ℝ) (v J : ℕ) : Prop :=
  morseSecondDiff R De a v = -(R.hbar ^ 2 * a ^ 2) / R.reducedMass ∧
  rotorSecondDiff R J = R.hbar ^ 2 / (R.reducedMass * R.re ^ 2) ∧
  (a * R.re) ^ 2 * rotorSecondDiff R J = -morseSecondDiff R De a v

/-- **Candidate bridge B4 (naive spacing matching, excluded).** A constant rescaling `c`
    that identifies the Morse vibrational spacing sequence with the rigid-rotor step
    sequence term-by-term. Refuted by `no_constant_spacing_match`. -/
def ConstantSpacingMatch (R : ROTOR.RigidRotor) (De a : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, morseSpacing R De a n = c * rotorStep R n

end

end ChemRelation