/-
  Relation bridge layer: TH-000100 (Strickler–Berg integrated absorption–emission
  relation, v3) and TH-000101 (Kramers–Kronig causal optical-response relations, v3).

  The left interface provides the band radiative-rate formula `SB.bandRate` with
  the refractive-index factor `n ^ 2`.  The right interface provides the complex
  susceptibility decomposition `χ(ω) = χ'(ω) + i χ''(ω)` and the theorem
  `KKR.dispersion_determined_by_absorption`: dispersion `χ'` is uniquely
  determined by absorption `χ''` when both susceptibilities satisfy the bare
  Kramers–Kronig relations.

  Candidate bridge B1: at a reference frequency `ω₀ > 0`, the square of the
  Strickler–Berg refractive index is identified with the real dielectric
  dispersion `n² = 1 + χ'(ω₀)` (nonmagnetic linear optical response).  This
  optical identification is not a theorem of either accepted card and is kept
  as the explicit structure `ChemRelation.OpticalBridge`.

  桥接层：TH-000100（Strickler–Berg 积分吸收-发射关系，v3）与
  TH-000101（Kramers–Kronig 因果光学响应关系，v3）。左侧提供含折射率因子
  `n²` 的带辐射速率公式 `SB.bandRate`；右侧提供复极化率分解与定理
  `KKR.dispersion_determined_by_absorption`（色散 `χ'` 由吸收 `χ''` 唯一确定）。
  候选桥 B1 在参考频率 `ω₀ > 0` 处识别 `n² = 1 + χ'(ω₀)`；该识别不是任一
  卡片的定理，作为显式假设结构 `ChemRelation.OpticalBridge` 保留。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- **Explicit bridge B1.**  An optical bridge attaches to a right-hand
susceptibility `χ`, chooses a positive reference frequency `ω₀`, and identifies
the square of the left-hand Strickler–Berg refractive index with
`1 + χ'(ω₀)`.

This identification is a modeled optical premise (nonmagnetic linear dielectric
susceptibility), not a theorem of either accepted formalization. -/
structure OpticalBridge (χ : KKR.Susceptibility) where
  /-- Reference frequency at which the refractive index is evaluated. -/
  omega0 : ℝ
  /-- The reference frequency is positive. -/
  omega0_pos : 0 < omega0
  /-- Left-hand Strickler–Berg refractive index. -/
  n : ℝ
  /-- Bridge B1: `n² = 1 + χ'(ω₀)`. -/
  n_sq_eq : n ^ 2 = 1 + χ.chi_re omega0

/-- Symbol mapping: evaluate the left-hand Strickler–Berg band rate using the
refractive index supplied by a bridge instance. -/
noncomputable def mappedBandRate {N : ℕ} {χ : KKR.Susceptibility}
    (b : OpticalBridge χ) (kappa gl gu : ℝ) (nu F eps : Fin N → ℝ) : ℝ :=
  SB.bandRate kappa b.n gl gu nu F eps

end ChemRelation
