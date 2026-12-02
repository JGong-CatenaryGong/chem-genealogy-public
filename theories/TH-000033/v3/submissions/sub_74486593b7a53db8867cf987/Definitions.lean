/-
  ChemRelation — Definitions.lean
  Formal relation between:
    Left  : TH-000033 v3 — Kasha-Vavilov Rule (`KashaVavilov`, sub_898aeef261bd6266d3eab5ae)
    Right : TH-000032 v3 — Kasha Rule (`Kasha`, sub_2ea1981f55bf59d5148861d8)

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.

  This module defines:
  1. Bidirectional symbol mappings between Left's finite excited-state ladder
     (`rad ic : ℕ → ℝ` with `KashaVavilov.RateData rad ic N` on `0..N`) and
     Right's finite level system (`L : Kasha.LevelSystem (N + 1)` on `Fin (N + 1)`):
     `toLevelSystem`, `extendRad`, `extendIc`.
  2. Explicit bridge premises (`RateTableAlignment`, `LowestLevelEmits`,
     `LowestLevelLossy`), the Kasha-only sub-bridge `KashaBridge`, and the full
     bridge bundle `bridgePremise`. Every extra hypothesis is kept explicit as a
     structure field or theorem argument; nothing is hidden inside a definition.
  3. Named concrete rate tables for the boundary and exclusion-point witnesses
     (`losslessRad`, `losslessIc`, `darkRad`, `unitIc`, `kashaNotVavilovRad`).
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-! ### Symbol mappings / 符号映射 -/

/-- Forward symbol mapping (Left → Right): restrict a finite ladder `(rad, ic)`
satisfying `KashaVavilov.RateData rad ic N` on levels `0..N` to Right's
`Kasha.LevelSystem (N + 1)` indexed by `Fin (N + 1)`. Level `k ∈ {0, ..., N}`
maps to `⟨k, _⟩ : Fin (N + 1)` (Right card's level `k + 1`). -/
def toLevelSystem {rad ic : ℕ → ℝ} {N : ℕ} (h : KashaVavilov.RateData rad ic N) :
    Kasha.LevelSystem (N + 1) where
  rad := fun n => rad n.1
  ic := fun n => ic n.1
  rad_nonneg := fun n => h.rad_nonneg n.1
  ic_nonneg := fun n => h.ic_nonneg n.1
  total_pos := fun n => h.decay_pos n.1 (Nat.le_of_lt_succ n.2)

/-- Backward symbol mapping (Right → Left, radiative rates): extend `L.rad` on
`Fin (N + 1)` to `ℕ → ℝ` by zero above `N`. -/
def extendRad {N : ℕ} (L : Kasha.LevelSystem (N + 1)) : ℕ → ℝ :=
  fun n => if h : n < N + 1 then L.rad ⟨n, h⟩ else 0

/-- Backward symbol mapping (Right → Left, internal-conversion rates): extend
`L.ic` on `Fin (N + 1)` to `ℕ → ℝ` by `1` above `N` (preserving nonnegativity
everywhere and positive total decay if extended further). -/
def extendIc {N : ℕ} (L : Kasha.LevelSystem (N + 1)) : ℕ → ℝ :=
  fun n => if h : n < N + 1 then L.ic ⟨n, h⟩ else 1

/-! ### Explicit bridge premises / 显式桥前提 -/

/-- Bridge premise BP1 (Index and rate-table alignment): Left's finite ladder
levels `0..N` correspond identically to Right's `Fin (N + 1)` with matching
radiative and internal-conversion rate constants on every level `0 ≤ k ≤ N`. -/
def RateTableAlignment (rad ic : ℕ → ℝ) (N : ℕ) (L : Kasha.LevelSystem (N + 1)) : Prop :=
  (∀ n : Fin (N + 1), L.rad n = rad n.1) ∧ (∀ n : Fin (N + 1), L.ic n = ic n.1)

/-- Bridge premise BP2 (Lowest excited state is radiative): Left's fixed lowest
excited state `0` has strictly positive radiative rate (`0 < rad 0`), which
identifies it as Right's unique lowest emitting level `L.IsLowestEmitting 0`. -/
def LowestLevelEmits (rad : ℕ → ℝ) : Prop :=
  0 < rad 0

/-- Bridge premise BP3 (Lowest-level nonradiative loss, Left A2): Left's lowest
excited state `0` has a strictly positive nonradiative loss channel (`0 < ic 0`),
required for `VavilovUpTo → KashaRule`. -/
def LowestLevelLossy (ic : ℕ → ℝ) : Prop :=
  0 < ic 0

/-- Sub-bridge bundle (BP1 + BP2 + `RateData`, without `LowestLevelLossy`):
sufficient for the exact equivalence between Left's cascade `KashaRule` and
Right's `KashaBehavior 0` / `L.upperYield 0 = 0`, as well as the one-way
implication `L.KashaBehavior 0 → KashaVavilov.VavilovUpTo rad ic N` (which holds
even at the lossless boundary `ic 0 = 0`). -/
structure KashaBridge (rad ic : ℕ → ℝ) (N : ℕ) (L : Kasha.LevelSystem (N + 1)) : Prop where
  rateData : KashaVavilov.RateData rad ic N
  aligned : RateTableAlignment rad ic N L
  lowest_emits : LowestLevelEmits rad

/-- Full bridge premise bundle (`bridgePremise`): combines `KashaVavilov.RateData`
(Left A1 / Right A1–A3), index and rate-table alignment BP1 (`RateTableAlignment`),
radiative lowest excited state BP2 (`LowestLevelEmits`), and lowest-level
nonradiative loss BP3 (`LowestLevelLossy`, Left A2). -/
structure bridgePremise (rad ic : ℕ → ℝ) (N : ℕ) (L : Kasha.LevelSystem (N + 1)) : Prop where
  rateData : KashaVavilov.RateData rad ic N
  aligned : RateTableAlignment rad ic N L
  lowest_emits : LowestLevelEmits rad
  lowest_lossy : LowestLevelLossy ic

/-- Projection from the full bridge premise bundle to the Kasha-only sub-bridge. -/
theorem bridgePremise.toKashaBridge {rad ic : ℕ → ℝ} {N : ℕ} {L : Kasha.LevelSystem (N + 1)}
    (hB : bridgePremise rad ic N L) : KashaBridge rad ic N L :=
  ⟨hB.rateData, hB.aligned, hB.lowest_emits⟩

/-! ### Concrete rate tables for boundary and exclusion witnesses -/

/-- Radiative rates for the lossless boundary separation witness (`rad ≡ 1`). -/
def losslessRad : ℕ → ℝ := fun _ => 1

/-- Internal-conversion rates for the lossless boundary witness (`ic 0 = 0`, `ic n = 1` for `n > 0`). -/
def losslessIc : ℕ → ℝ := fun n => if n = 0 then 0 else 1

/-- Radiative rates for the completely dark ladder (`rad ≡ 0`). -/
def darkRad : ℕ → ℝ := fun _ => 0

/-- Uniform unit internal-conversion rates (`ic ≡ 1`). -/
def unitIc : ℕ → ℝ := fun _ => 1

/-- Radiative rates for the one-step independence witness where Kasha holds at `N = 1`
while `VavilovAt` fails at `N = 1` (`rad 1 = 0`, `rad n = 1` otherwise). -/
def kashaNotVavilovRad : ℕ → ℝ := fun n => if n = 1 then 0 else 1

end ChemRelation
