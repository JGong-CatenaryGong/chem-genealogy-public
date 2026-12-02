/-
  TH-000033 -- Kasha-Vavilov Rule (KV)
  Statements.lean -- Lean 4.36.0 / mathlib v4.36.0 / kernel-1.0.0

  The four card rows as explicit Prop aliases.  They mirror the card's
  statement_zh / statement_en verbatim in quantifier structure; no premise is
  hidden inside these aliases.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section

namespace KashaVavilov

/-- Card row (1): Kasha holds, Vavilov fails, with loss at the lowest level. -/
def KashaNotVavilovStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 2 ∧ KashaRule rad ic 1 ∧
    ¬ VavilovAt rad ic 1 ∧ 0 < ic 0

/-- Card row (2): Vavilov holds, Kasha fails, with loss at the lowest level. -/
def VavilovNotKashaStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 2 ∧ VavilovAt rad ic 1 ∧
    ¬ KashaRule rad ic 1 ∧ 0 < ic 0

/-- Card row (3): with a loss channel at the lowest level the closed rules agree. -/
def EquivUnderLossStatement : Prop :=
  ∀ rad ic : ℕ → ℝ, ∀ N : ℕ, RateData rad ic N → 0 < ic 0 →
    (KashaRule rad ic N ↔ VavilovUpTo rad ic N)

/-- Card row (4): at the lossless boundary the closed forms separate. -/
def LosslessSeparationStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 1 ∧ ic 0 = 0 ∧
    VavilovUpTo rad ic 1 ∧ ¬ KashaRule rad ic 1

/-- The card's four-part adjudication (no extra conjunct). -/
def AdjudicationStatement : Prop :=
  KashaNotVavilovStatement ∧ VavilovNotKashaStatement ∧
    EquivUnderLossStatement ∧ LosslessSeparationStatement

/-- Nontriviality check: the exact Kasha rule is realized at a positive
    excitation level by an admissible ladder with a loss channel. -/
def NontrivialityStatement : Prop :=
  ∃ rad ic : ℕ → ℝ, RateData rad ic 1 ∧ KashaRule rad ic 1 ∧ 0 < ic 0

end KashaVavilov
