/-
  ChemRelation — TH-000049 (Variational Theorem) ⟷ TH-000051 (Nondegenerate Perturbation Theory)

  Definitions module: the bridge symbols.

  The two theories meet on the *complement* of the reference state `ψ_n⁰`.
  Left (VAR) proves that an energy expectation is bounded below by the ground
  level because every level gap times an occupation weight is nonnegative.
  Right (NDPT) computes the second-order correction
  `E_n⁽²⁾ = Σ_{m≠n} ‖⟨m|V|n⟩‖² / (E_n⁰ − E_m⁰)` and the first-order state
  `ψ_n⁽¹⁾ = Σ_{m≠n} ⟨m|V|n⟩/(E_n⁰ − E_m⁰) ψ_m⁰`.

  The bridge is the Hylleraas functional on that complement,
  `H[t] = Σ_{m≠n} ((E_m − E_n) t_m² + 2 t_m Re⟨m|V|n⟩)`,
  whose minimum is exactly `E_n⁽²⁾`, attained exactly at the real coefficients of
  right's first-order state.  It is the variational functional of the theory
  card TH-000049 restricted to the orthogonal complement, so the two theories
  compose: the left variational principle explains why right's second-order
  ground-state correction cannot be positive.

  All free text is bilingual (zh/en) as required by the discipline.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ChemRelation

open scoped ComplexInnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real part of the coupling matrix element `⟨ψ_m⁰|Ĥ'|ψ_n⁰⟩`.

  耦合矩阵元 `⟨ψ_m⁰|Ĥ'|ψ_n⁰⟩` 的实部。 -/
noncomputable def crossReal (V : H →ₗ[ℂ] H) (b : ι → H) (m n : ι) : ℝ :=
  (NDPT.matrixElement V b m n).re

/-- The Hylleraas variational functional on the complement of `ψ_n⁰`:
`H[t] = Σ_{m≠n} ((E_m − E_n) t_m² + 2 t_m Re⟨m|V|n⟩)`.

  参考态 `ψ_n⁰` 正交补上的 Hylleraas 变分泛函：
`H[t] = Σ_{m≠n} ((E_m − E_n) t_m² + 2 t_m Re⟨m|V|n⟩)`。 -/
noncomputable def hylleraas (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι)
    (t : ι → ℝ) : ℝ :=
  ∑ m ∈ Finset.univ.erase n, ((E m - E n) * t m ^ 2 + 2 * t m * crossReal V b m n)

/-- Real part of the coefficient of `ψ_m⁰` in right's first-order state.

  right 一级波函数中 `ψ_m⁰` 系数的实部。 -/
noncomputable def firstOrderCoeffReal (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H)
    (n m : ι) : ℝ :=
  (NDPT.matrixElement V b m n / ((NDPT.levelGap E n m : ℝ) : ℂ)).re

/-- The minimiser of the Hylleraas functional, `t*_m = −Re⟨m|V|n⟩/(E_m − E_n)`.

  Hylleraas 泛函的极小点，`t*_m = −Re⟨m|V|n⟩/(E_m − E_n)`。 -/
noncomputable def hylMinimiser (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H)
    (n : ι) : ι → ℝ :=
  fun m => -crossReal V b m n / (E m - E n)

/-- The complement of the reference state (intermediate normalisation
`⟨ψ_n⁰|t⟩ = 0`): the coordinate of the reference state vanishes.

  参考态的正交补（中间归一化 `⟨ψ_n⁰|t⟩ = 0`）：参考态坐标为零。 -/
def InComplement (n : ι) (t : ι → ℝ) : Prop :=
  t n = 0

end ChemRelation
