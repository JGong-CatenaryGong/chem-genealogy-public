import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Bridge EINSTEIN ⟷ TRK: definitions

The left theory (TH-000025) states the degeneracy-weighted Einstein detailed balance
`g1 * B12 = g2 * B21`, with the card's absorption coefficient `(g2 / g1) * B21`.

The right theory (TH-000088) defines the oscillator strength
`f_{kn} = 2 mₑ (E_k - E_n) |x_{kn}|² / ℏ²` from a real hermitian position matrix and
proves the Thomas–Reiche–Kuhn sum rule from the canonical double commutator.

**Bridge premise B1 (sign convention).** Einstein B coefficients are transition rates
and are positive, whereas the TRK oscillator strength is signed: for a downward
transition `E_k < E_n` the strength is negative. Reading the two theories together
therefore requires the explicit convention that each B coefficient is a common positive
factor `c` times the *absolute* oscillator strength of the corresponding transition:

* absorption `B12`  ← upward transition `n = 0 → k = 1`, i.e. `c * |f_{1,0}|`;
* stimulated emission `B21` ← downward transition `n = 1 → k = 0`, i.e. `c * |f_{0,1}|`.

Only under this convention can the left theory's algebraic statement be evaluated on
the right theory's objects; it is recorded as a bridge premise, not as an identity.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- Bridge premise B1, as a function: the Einstein coefficient obtained from a TRK
oscillator strength through a common positive factor `c`, using its absolute value.

桥前提 B1 的函数形式：由 TRK 振子强度的绝对值经共同正因子 `c` 得到 Einstein 系数。 -/
noncomputable def bFromStrength (c f : ℝ) : ℝ :=
  c * |f|

/-- Absorption Einstein coefficient of the two-level system, read off the upward
oscillator strength `f_{1,0}`.

两能级体系的吸收 Einstein 系数，由向上跃迁振子强度 `f_{1,0}` 读出。 -/
noncomputable def absorptionStrength (c me hbarSq : ℝ) (E : Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) : ℝ :=
  bFromStrength c (TRK.oscillatorStrength me hbarSq E x 1 0)

/-- Stimulated-emission Einstein coefficient, read off the downward oscillator
strength `f_{0,1}`.

受激发射 Einstein 系数，由向下跃迁振子强度 `f_{0,1}` 读出。 -/
noncomputable def emissionStrength (c me hbarSq : ℝ) (E : Fin 2 → ℝ)
    (x : Fin 2 → Fin 2 → ℝ) : ℝ :=
  bFromStrength c (TRK.oscillatorStrength me hbarSq E x 0 1)

/-- Bridge premise B2, as a predicate: the position matrix is real hermitian in the
sense of `TRK.HermitianElements`.

桥前提 B2 的谓词形式：位置矩阵按 `TRK.HermitianElements` 的意义为实厄米。 -/
def HermitianPosition (x : Fin 2 → Fin 2 → ℝ) : Prop :=
  TRK.HermitianElements x

/-- Bridge premise B3: the upward oscillator strength does not vanish.

桥前提 B3：向上跃迁的振子强度不为零。 -/
def NonvanishingStrength (me hbarSq : ℝ) (E : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) : Prop :=
  TRK.oscillatorStrength me hbarSq E x 1 0 ≠ 0

/-- Bridge premise B4: the two degeneracies are nonzero, as in the left theory's
main theorem `Einstein.absorptionCoefficient_eq_iff` (which carries `g1 ≠ 0`) and in
its bundled interface.

桥前提 B4：两个简并度非零，与左理论主定理 `Einstein.absorptionCoefficient_eq_iff`
（携带 `g1 ≠ 0`）及其打包接口一致。 -/
def NonzeroDegeneracies (g1 g2 : ℝ) : Prop :=
  g1 ≠ 0 ∧ g2 ≠ 0

end ChemRelation
