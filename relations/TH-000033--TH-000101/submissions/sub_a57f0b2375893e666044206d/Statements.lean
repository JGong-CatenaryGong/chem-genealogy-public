/-
  ChemRelation — Statements.lean
  Primary relation statement between:
    Left  : TH-000033 v3 — Kasha–Vavilov Rule (`KashaVavilov`)
    Right : TH-000101 v3 — Kramers–Kronig Causal Optical-Response Relations (`KKR`)

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.

  The primary declaration `ChemRelation.Result` states, under the explicit bridge
  `bridgePremise rad ic N A Γ χ`, that
    (1) Left's Kasha rule is equivalent to Left's closed Vavilov rule,
    (2) Left's Kasha rule is equivalent to the identity between Left's total
        fluorescence yield `fluoYield rad ic N` and Right's static dispersion
        `χ'(0)` of the single-pole causal response,
    (3) `χ'(0) = 1 - (Γ - A)/Γ`, i.e. the right static dispersion is the
        loss-complement of the internal-conversion fraction, and
    (4) the response carries the accepted Right sector structure
        (`KKR.EvenDispersion`, `KKR.OddAbsorption`, `KKR.BoundedUpperHalfPlane`).
-/
import Proofs

set_option maxHeartbeats 0

noncomputable section
open scoped BigOperators

namespace ChemRelation

/-! ### Primary declaration / 主关系声明 -/

/-- **Primary relation** (`ChemRelation.Result`). Under the explicit bridge
premise bundle `bridgePremise rad ic N A Γ χ` — Left `RateData`, `0 < ic 0`,
`0 < rad 0`, positive linewidth `Γ`, BP1 `A = rad 0` / `Γ = decay rad ic 0`, and
BP2 single-pole response identification — the following four facts hold:
Left's Kasha rule is equivalent to Left's closed Vavilov rule; it is equivalent
to the identity of Left's level-`N` fluorescence yield with Right's static
dispersion `χ'(0)`; `χ'(0)` equals the loss complement `1 - (Γ-A)/Γ`; and the
response satisfies Right's even/odd sector structure and upper-half-plane
boundedness. -/
theorem Result {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ} {χ : KKR.Susceptibility}
    (hB : bridgePremise rad ic N A Γ χ) :
    (KashaVavilov.KashaRule rad ic N ↔ KashaVavilov.VavilovUpTo rad ic N) ∧
    (KashaVavilov.KashaRule rad ic N ↔
      KashaVavilov.fluoYield rad ic N = χ.chi_re 0) ∧
    (χ.chi_re 0 = 1 - (Γ - A) / Γ) ∧
    (KKR.EvenDispersion χ ∧ KKR.OddAbsorption χ) ∧
    KKR.BoundedUpperHalfPlane χ.chi :=
  result_core hB

/-- Corollary (`Result_vavilov`): inside the bridge, Left's total fluorescence
yield equals Right's static dispersion exactly when Vavilov's rule holds up to
level `N`. -/
theorem Result_vavilov {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ} {χ : KKR.Susceptibility}
    (hB : bridgePremise rad ic N A Γ χ) :
    KashaVavilov.fluoYield rad ic N = χ.chi_re 0 ↔ KashaVavilov.VavilovUpTo rad ic N :=
  result_vavilov hB

/-- Distinguishability (`Result_distinguishes`): whenever the Kasha rule fails
inside the bridge, the two theories are separated by a measurable quantity — the
level-dependence of the fluorescence yield. This is what makes the equivalence a
criterion equivalence rather than a purely formal coincidence. -/
theorem Result_distinguishes {rad ic : ℕ → ℝ} {N : ℕ} {A Γ : ℝ} {χ : KKR.Susceptibility}
    (hB : bridgePremise rad ic N A Γ χ) (hK : ¬ KashaVavilov.KashaRule rad ic N) :
    KashaVavilov.fluoYield rad ic N ≠ χ.chi_re 0 :=
  result_distinguishes hB hK

/-! ### Non-empty concrete witnesses / 非空具体见证 -/

/-- Kasha-regime witness (`witness_kasha`): `N = 1`, `rad 0 = 1`, `rad 1 = 0`,
`ic ≡ 1`, `A = 1`, `Γ = 2`. The bridge is inhabited, Kasha and Vavilov both hold,
the yield equals `χ'(0) = 1/2`. -/
theorem witness_kasha_nonempty :
    ∃ (rad ic : ℕ → ℝ) (A Γ : ℝ) (χ : KKR.Susceptibility),
      bridgePremise rad ic 1 A Γ χ ∧
      KashaVavilov.KashaRule rad ic 1 ∧
      KashaVavilov.VavilovUpTo rad ic 1 ∧
      KashaVavilov.fluoYield rad ic 1 = χ.chi_re 0 ∧
      χ.chi_re 0 = 1 / 2 :=
  witness_kasha

/-- Distinguishing witness (`witness_distinguishable`): `N = 1`, `rad ≡ 1`,
`ic ≡ 1`, `A = 1`, `Γ = 2`. The bridge is still inhabited but Kasha fails, and
`fluoYield 1 = 3/4 ≠ 1/2 = χ'(0)`. -/
theorem witness_distinguishable_nonempty :
    ∃ (rad ic : ℕ → ℝ) (A Γ : ℝ) (χ : KKR.Susceptibility),
      bridgePremise rad ic 1 A Γ χ ∧
      ¬ KashaVavilov.KashaRule rad ic 1 ∧
      KashaVavilov.fluoYield rad ic 1 = 3 / 4 ∧
      χ.chi_re 0 = 1 / 2 ∧
      KashaVavilov.fluoYield rad ic 1 ≠ χ.chi_re 0 :=
  witness_distinguishable

/-! ### Compatibility-boundary / exclusion point / 兼容性边界与排除点 -/

end ChemRelation
