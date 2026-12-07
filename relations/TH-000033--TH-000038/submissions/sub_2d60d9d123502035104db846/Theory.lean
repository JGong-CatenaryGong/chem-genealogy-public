/-
  Theory.lean -- entry module of the ChemRelation package
  TH-000033 (Kasha-Vavilov) <-> TH-000038 (Stern-Volmer)
  kernel-1.0.0 / leanprover/lean4:v4.36.0.

  Aggregates the relation package: verbatim interfaces of both theories, the
  bridge carrier, the core relation theorem and the witness ladder.

  本模块汇总关系包，并定义主声明 `ChemRelation.Result`。
-/
import Definitions
import Statements
import Proofs
import Proofs.LeftInterface
import Proofs.RightInterface

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

/-- **Primary relation result.** Core statement of the relation between the
    two theories (proved in `Proofs.lean` as `core_relation`): with nonnegative
    intrinsic rates, `k0 = r0 + i0 > 0`, quencher data `kq > 0`, `q > 0` and a
    nontrivial upper level `r1 + i1 > 0`, the Stern-Volmer gain equals the
    top-level internal-conversion leak, `K_SV q = i1 q / k0`, exactly when the
    quencher rate constant equals the top-level internal-conversion rate,
    `kq = i1`. -/
theorem Result :
    ∀ (r0 i0 r1 i1 kq q : ℝ),
      0 < r0 → 0 ≤ i0 → 0 ≤ r1 → 0 ≤ i1 → 0 < kq → 0 < q → 0 < r1 + i1 →
      (kq / (r0 + i0) * q = i1 / (r0 + i0) * q ↔ kq = i1) :=
  fun r0 i0 r1 i1 kq q hr0 hi0 hr1 hi1 hkq hq hup =>
    core_relation r0 i0 r1 i1 kq q hr0 hi0 hr1 hi1 hkq hq hup

end ChemRelation
