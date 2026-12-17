import Proofs

/-!
# ChemRelation — theory document

`conditionalComposition` between TH-000156 and TH-000185.

The left endpoint gives the state-level Heisenberg inequality
`ħ/2 ≤ σ_A σ_B` for a bounded self-adjoint pair satisfying the CCR. The right
endpoint gives the Morse adjacent spacing
`ε_{v+1} - ε_v = ħ ω (1 - 2 x_e (v+1))`. Its `D_e → ∞` limit is `ħ ω`.
Combining these scalar conclusions yields `ħ ω ≤ 2 ω σ_A σ_B` and an equality
criterion at Heisenberg saturation. The finite-`D_e` Morse spacing is strictly
below the harmonic limit for positive parameters.
-/

namespace ChemRelation

/-- Bundle of the relation results and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- All fields are supplied by checked theorems in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual summary of the relation and its boundary. -/
def theory_summary : String :=
  "在有限维实数值与共享 kernel 量纲约定内证明 `conditionalComposition`：左端 TH-000156 的 " ++
  "`CCR.heisenberg_of_ccr` 对满足态级 CCR 的有界自伴对给出 `ħ/2 ≤ σ_A σ_B`；右端 TH-000185 的 " ++
  "Morse 相邻能级间距 `spacing ħ ω D_e v = ħω(1 − 2x_e(v+1))` 在 `D_e → ∞` 时趋于 " ++
  "`harmonicSpacing ħ ω = ħω`。因此极限间距满足 `ħω ≤ 2ω σ_A σ_B`，且由于 `ω>0`，等号当且仅当 " ++
  "`σ_A σ_B = ħ/2`（Heisenberg 界饱和）；此外有限正 `D_e` 的非谐间距严格小于该极限值。量纲层用 " ++
  "`Dimension.action + MORSE.angularFrequencyDimension = MORSE.energyDimension` 核对 `ħω` 的能量量纲。二能级见证 " ++
  "`ħ=2, ω=1` 中左端 `σ_z σ_y = 1 = ħ/2`、极限尺度为 `2`，而 `D_e=1, v=0` 的 Morse 间距为 `0 < 2`。" ++
  "该关系只共享 `ħ`、角频率与 Rayleigh/Heisenberg 标量结构，不把左端有界算符或两能级见证认作真实 Morse " ++
  "位置-动量对，也不声称有限非谐 Morse 模型与 CCR 模型等价。" ++
  " / A `conditionalComposition` is proved in the real numerical layer and the shared kernel dimension " ++
  "convention: the left TH-000156 theorem `CCR.heisenberg_of_ccr` gives `ħ/2 ≤ σ_A σ_B` for a bounded " ++
  "self-adjoint pair satisfying the state-level CCR; the right TH-000185 adjacent Morse spacing " ++
  "`spacing ħ ω D_e v = ħω(1 − 2x_e(v+1))` tends to `harmonicSpacing ħ ω = ħω` as `D_e → ∞`. " ++
  "Hence the limiting gap satisfies `ħω ≤ 2ω σ_A σ_B`, and for `ω>0` equality holds iff " ++
  "`σ_A σ_B = ħ/2` (Heisenberg saturation); moreover every finite positive-`D_e` anharmonic spacing is " ++
  "strictly below that limit. At the dimensional layer, " ++
  "`Dimension.action + MORSE.angularFrequencyDimension = MORSE.energyDimension` checks the energy dimension " ++
  "of `ħω`. In the two-level witness with `ħ=2, ω=1`, the left product is `σ_z σ_y = 1 = ħ/2`, the limiting " ++
  "scale is `2`, while the Morse spacing at `D_e=1, v=0` is `0 < 2`. The relation shares only the scalar " ++
  "structure of `ħ`, angular frequency, and the Rayleigh/Heisenberg scale; it does not identify the left " ++
  "bounded operators or the two-level witness with a real Morse position-momentum pair, nor claim equivalence " ++
  "between finite anharmonic Morse and CCR models."

end ChemRelation
