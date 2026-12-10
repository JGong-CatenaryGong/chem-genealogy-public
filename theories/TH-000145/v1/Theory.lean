/-
  Patterson autocorrelation and phase-information loss.

  Theory entry point.  The formalisation covers the two halves of the theory card:

  * `Patterson.patterson_neg` : inversion symmetry `P(-u) = P(u)` of the
    real-space autocorrelation `P(u) = ∫ ρ(r) ρ(r+u) dr` of a real electron
    density, together with translation invariance of `P`
    (`Patterson.patterson_translate`) and the self-pair content of the zero peak
    (`Patterson.patterson_zero_eq`, `Patterson.patterson_zero_nonneg`).

  * `Patterson.AtomicModel.pattersonFourier_eq_absSq` : the Fourier coefficients
    of the Patterson map of a point-atom model are exactly the squared
    structure-factor amplitudes `F(G) · conj F(G) = |F(G)|²`, so no phase of `F`
    survives in the Patterson data.  The companion results
    `Patterson.AtomicModel.structureFactor_shift` and
    `Patterson.AtomicModel.norm_structureFactor_shift` show that translating the
    model multiplies `F` by a unit-modulus phase while leaving both `|F|` and the
    Patterson map unchanged, and
    `Patterson.AtomicModel.exists_distinct_models_same_patterson` exhibits two
    distinct models with the same Patterson map.
-/
import Definitions
import Statements
import Proofs

namespace Patterson

end Patterson
