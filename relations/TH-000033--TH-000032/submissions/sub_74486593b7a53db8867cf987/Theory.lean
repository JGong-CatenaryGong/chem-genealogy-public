/-
  ChemRelation — Theory.lean (root entry module)
  Formal relation between:
    Left  : TH-000033 v3 — Kasha-Vavilov Rule (Kasha–Vavilov 规则)
            accepted submission `sub_898aeef261bd6266d3eab5ae`
            repo commit `bf5b0d5ad0f8d6167e269ecb8e6f9faf7326f2c9`
    Right : TH-000032 v3 — Kasha Rule (Kasha 规则)
            accepted submission `sub_2ea1981f55bf59d5148861d8`
            repo commit `bfbfa18da006b1ccce11bc8633d7bddb7631c465`

  Relation kind : `equivalence` (conditional equivalence within explicit candidate space)
  Result status : `proved`

  Summary of established relation / 已证明关系摘要:
  1. Full 4-way conditional equivalence (`ChemRelation.Result`):
     On any finite `(N + 1)`-level system satisfying `bridgePremise rad ic N L` —
     namely Left's `KashaVavilov.RateData rad ic N`, index/rate-table alignment
     BP1 (`RateTableAlignment`), radiative lowest excited state BP2 (`0 < rad 0`,
     identifying `0` as Right's unique lowest emitting level `L.IsLowestEmitting 0`),
     and lowest-level nonradiative loss BP3 (`0 < ic 0`, Left A2) — Left's closed
     Vavilov rule (`KashaVavilov.VavilovUpTo`), Left's cascade Kasha rule
     (`KashaVavilov.KashaRule`), Right's Kasha behavior (`L.KashaBehavior 0`), and
     the vanishing of Right's unweighted intrinsic upper yield (`L.upperYield 0 = 0`)
     are all mutually equivalent, while `KashaVavilov.upperYield rad ic N ≤ L.upperYield 0`.
  2. Weakened / unpacked layers:
     * Under BP1 + BP2 alone (`Result_kasha_only`, without `0 < ic 0`), Left's
       cascade `KashaRule` remains equivalent to Right's `KashaBehavior 0` and
       `L.upperYield 0 = 0`, and Right's `KashaBehavior 0` still implies Left's
       `VavilovUpTo`.
     * Under BP1 alone (`Result_zero_set_only`, without `0 < rad 0` or `0 < ic 0`),
       the zero sets of both `upperYield` observables coincide identically, and
       `KashaVavilov.upperYield rad ic N ≤ min(1, L.upperYield 0)`.
     * For arbitrary lowest emitting level `s` (`Result_general_lowest_emitting`),
       Left's `KashaRule` (and `VavilovUpTo` under `0 < ic 0`) holds iff
       `s = 0 ∧ L.KashaBehavior s`.
  3. Sharp boundary / non-identity results (what is NOT claimed):
     * The two `upperYield` quantities are NOT numerically identical when multiple
       upper levels radiate (`witness_quantitative_strict_gap`: on
       `Kasha.Examples.uniformSystem 3`, `3/4 < 1`).
     * Dropping BP3 (`ic 0 = 0`) breaks `VavilovUpTo → KashaBehavior 0`
       (`exclusion_lossless_boundary`).
     * Dropping BP2 (`rad 0 = 0`) separates the two theories both when a higher
       level is lowest-emitting (`exclusion_dark_lowest_state`, using
       `Kasha.Examples.shiftedSystem`) and when no level emits
       (`exclusion_all_dark_no_lowest_emitting`).
     * Replacing closed `VavilovUpTo` by one-step `VavilovAt` breaks both
       implications even inside `bridgePremise`
       (`exclusion_kashaBehavior_not_implies_vavilovAt` and
       `witness_anti_kasha_and_vavilovAt`, identifying Right's
       `Kasha.Examples.antiKashaSystem` with Left's row-2 witness).

  Module layout (Relation Discipline v2 §3):
  * `Proofs/LeftInterface.lean`  — verbatim source-annotated interface copy of TH-000033 v3
  * `Proofs/RightInterface.lean` — verbatim source-annotated interface copy of TH-000032 v3
  * `Definitions.lean`           — bidirectional symbol maps & explicit bridge premises
  * `Proofs.lean`                — all bridge, screening, equivalence, and boundary proofs
  * `Statements.lean`            — `ChemRelation.Result`, corollaries, exclusions, witnesses
  * `Theory.lean`                — root entry module re-exporting `Statements`

  Kernel compatibility: both endpoints use `kernel-1.0.0` (`same`), with
  toolchain `leanprover/lean4:v4.36.0` (mathlib `v4.36.0`). Only minimal
  Mathlib modules are imported; no forbidden proof construct is used.
-/
import Statements
