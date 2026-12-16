import Proofs

/-!
# ChemRelation — theory document
-/

namespace ChemRelation

/-- The relation result together with its concrete witness. -/
def bundle : Prop := ResultStatement ∧ witnessStatement

theorem bundle_proof : bundle := ⟨Result, witness⟩

def theory_summary : String :=
  "关系结论（conditionalComposition / regimeLimit）：把右端 Morse 振子的相邻跃迁能隙 " ++
  "`ε_{v+1}−ε_v = MORSE.spacing ℏ ω D_e v` 取作左端 Strickler–Berg 谱带的波数分量，" ++
  "对前两个跃迁（v=0,1）构成两分量谱带 `morseBand`。其谱平均精确为 " ++
  "`avgInvCube = (ν₀⁻³ + ν₁⁻³)/2`；当非谐性 `x_e = 0` 时 `morseBand` 等于等间距的调和带 " ++
  "`harmonicBand`（两分量都是 `ℏω`），SB 谱平均等于调和值 `(ℏω)⁻³`；当 `0 < x_e < 1/4` 时 " ++
  "ν₁ < ν₀ < ℏω，从而 `(ℏω)⁻³ < avgInvCube`（严格增大），由 SB 自身的 `sbRate_antitone_avgCubed`" ++
  "推出同一参数下 SB 辐射速率严格小于调和带值。`D_e → ∞`（固定 `ω, ℏ`）时谱平均趋于 `(ℏω)⁻³`，" ++
  "恢复调和极限。配对常数跃迁矩谱形 `SB.constMomentShape` 时，直接复用 SB 的带恒等式 " ++
  "`SB.bandRate_eq_sum_lineRates_constFun`，带速率等于两条线速率之和。 / Relation " ++
  "(conditionalComposition / regimeLimit): taking the right Morse transition gaps " ++
  "`ε_{v+1}−ε_v = MORSE.spacing ℏ ω D_e v` as the band wavenumbers of the left Strickler–Berg " ++
  "band gives the two-component band `morseBand` (v=0,1). Its spectral average is exactly " ++
  "`avgInvCube = (ν₀⁻³ + ν₁⁻³)/2`; when the anharmonicity `x_e = 0` the band equals the " ++
  "equal-spacing harmonic band `harmonicBand` (both components `ℏω`) and the SB average equals the " ++
  "harmonic value `(ℏω)⁻³`; when `0 < x_e < 1/4` one has ν₁ < ν₀ < ℏω, hence " ++
  "`(ℏω)⁻³ < avgInvCube` (strictly larger) and SB's `sbRate_antitone_avgCubed` gives a strictly " ++
  "smaller SB radiative rate than the harmonic-band value. As `D_e → ∞` (fixed `ω, ℏ`) the " ++
  "average tends to `(ℏω)⁻³`, recovering the harmonic limit. With the constant-transition-moment " ++
  "shape `SB.constMomentShape`, SB's band identity `SB.bandRate_eq_sum_lineRates_constFun` applies " ++
  "verbatim: the band rate equals the sum of the two line rates."

end ChemRelation
