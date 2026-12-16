import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（regimeLimit）：Morse 振子的能级 `ε_v = ℏω₀(v+½) − (ℏω₀(v+½))²/(4D_e)` 与间距 " ++
  "`ℏω₀(1 − 2x_e(v+1))` 精确分解为调和项 `ℏω₀(v+½)`、`ℏω₀` 加上非谐修正；当焓阱深度 " ++
  "`D_e → ∞`（固定 `ω₀`，即 `x_e = ℏω₀/(4D_e) → 0`）时，能级趋于调和能级 `ℏω₀(v+½)`、" ++
  "间距趋于常数 `ℏω₀`，并且固定 `a, μ` 时每个量子数 `v` 最终都进入束缚集 `boundSet`，" ++
  "即有限阶梯退化为无限等间距阶梯。这正是左端 Franck–Condon 的等频谐振（纯位移）模型所要求的调和势能面；" ++
  "对有限 `D_e`，`x_e > 0`，间距严格小于 `ℏω₀` 且 `spacing = ℏω₀ ↔ x_e = 0`，故 FCPOIS 的 Poisson 结果" ++
  "只在 Morse 的非谐性趋零的极限下适用，而 Poisson 权重本身的均值/方差 `= S` 仍由左端工件给出" ++
  "（`FCPOIS.DisplacedEqualFrequencyModel.tsum_mean`, `tsum_variance`）。 / Relation (regimeLimit): " ++
  "the Morse levels `ε_v = ℏω₀(v+½) − (ℏω₀(v+½))²/(4D_e)` and spacings `ℏω₀(1 − 2x_e(v+1))` split " ++
  "into the harmonic terms `ℏω₀(v+½)`, `ℏω₀` plus an anharmonic correction; as the well depth " ++
  "`D_e → ∞` (fixed `ω₀`, i.e. `x_e = ℏω₀/(4D_e) → 0`) the levels converge to the harmonic levels " ++
  "`ℏω₀(v+½)`, the spacings converge to the constant `ℏω₀`, and at fixed `a`, `μ` every quantum " ++
  "number `v` eventually lies in the bound set `boundSet`, so the finite ladder degenerates into " ++
  "the infinite equally spaced ladder. This is exactly the harmonic-surface (equal-frequency, " ++
  "purely displaced) setting presupposed by the left Franck–Condon model; for finite `D_e`, " ++
  "`x_e > 0`, the spacing is strictly below `ℏω₀` and `spacing = ℏω₀ ↔ x_e = 0`, so the FCPOIS " ++
  "Poisson results apply to Morse only in the vanishing-anharmonicity limit, while the Poisson " ++
  "mean/variance `= S` enter from the left artifact " ++
  "(`FCPOIS.DisplacedEqualFrequencyModel.tsum_mean`, `tsum_variance`)."

end ChemRelation
