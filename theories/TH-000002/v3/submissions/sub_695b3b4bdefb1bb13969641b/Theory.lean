/-
  ChemRelation — entry module for the relation probe between
  TH-000002 Conical Intersection (锥形交叉, namespace `CI`) and
  TH-000103 Phase-Matched Second-Harmonic Generation
  (二次谐波产生的相位匹配, namespace `SHG`).

  Verdict: `not_established` for a chemical/mathematical relation inside the
  declared candidate space.  The two accepted interfaces share no declaration,
  object or unit system: the CI side is the algebra of a real symmetric 2×2
  Hamiltonian with energies in hartree/coherent SI, the SHG side is the
  scalar undepleted-pump intensity law with intensities, a length and a
  wavenumber mismatch.  The only nontrivial candidate algebraic bridges are
  refuted by two proved no-go theorems:

  * `ChemRelation.no_proportional_bridge` — no polynomial bridge
    `L ↦ ((a-d)/2, b)` with nonzero scale can make the CI gap squared
    proportional to the SHG intensity, for `Δk ≠ 0`, `η ≠ 0`, `I₁ ≠ 0`;
  * `ChemRelation.no_zero_locus_bridge` — no polynomial bridge can align the
    CI degeneracy locus (a single point in the splitting plane) with the SHG
    zero-conversion lattice (`Δk L / 2 = m π`).

  The residual similarity (both central quantities are nonnegative and have a
  distinguished zero locus; both formulas contain a factor `4`) is a
  syntactic/mathematical coincidence with no source-supported physical bridge,
  so it does not certify a relation.  This is a `not_established` verdict, not
  a claim that the theories are unrelated: arbitrary non-algebraic bridges are
  excluded from the candidate space as unfalsifiable (any nonnegative target
  can be fitted by a suitable arbitrary bridge).

  Module layout / 模块布局:
  * `Proofs/LeftInterface.lean` — source-annotated interface copy of the
    accepted TH-000002 v3 artifact (submission
    sub_c0fddfebb75a0cfd6ee10afa, repo commit
    24bdc23c5843e25471f55c22db382205fe2d9aa5), namespace `CI`;
  * `Proofs/RightInterface.lean` — source-annotated interface copy of the
    accepted TH-000103 v3 artifact (submission
    sub_e1aa5cc317e3da144baede88, repo commit
    f649cbad5ba661e2afd3f9006e44dc297ce2f7bf), namespace `SHG`;
  * `Definitions.lean` — `CandidateBridge`, `ProportionalIdentification`,
    `BridgePremise`, `ZeroLocusIdentification`;
  * `Proofs.lean` — zero-locus lemmas, the two no-go theorems and the
    concrete nonempty witnesses;
  * `Statements.lean` — `ChemRelation.ResultStatement` and the primary
    declaration `ChemRelation.Result`, plus the compatibility-boundary
    corollaries;
  * `Theory.lean` — this root module.

  Kernel compatibility: both endpoints are on kernel-1.0.0
  (leanprover/lean4:v4.36.0, mathlib v4.36.0).  The left interface imports
  `ChemLean.Kernel.Spectral`; the right interface imports no kernel module but
  is compiled against the same release, so `kernel_compatibility = same`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Statements

noncomputable section

namespace ChemRelation

/-- Entry-point re-export of the primary declaration. -/
theorem TheoryResult : ResultStatement := Result

end ChemRelation
