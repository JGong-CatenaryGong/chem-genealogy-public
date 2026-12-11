import Statements

/-!
# Russell–Saunders term structure: entry module

`LS.theory_summary` is the packaged form of the LS-coupling degeneracy identity.
-/

namespace LS

/-- Entry point: the Russell–Saunders degeneracy identity holds for all doubled orbital
and spin angular momenta `tL`, `tS`. -/
theorem theory_summary (tL tS : ℕ) : Result tL tS := Result_proof tL tS

end LS
