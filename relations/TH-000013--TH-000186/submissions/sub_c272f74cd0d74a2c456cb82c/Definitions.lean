/-
  Relation TH-000013 (Weighted Histogram Analysis Method)
            <-> TH-000186 (Metropolis Canonical Sampling and Detailed Balance)

  Definitions module: bridge premises and symbol mappings for the relation.

  The candidate relation is an algebraic normalization/gauge coincidence.
  Both interfaces evaluate the Boltzmann exponential `exp (-(β * C))` on a
  finite carrier and pull a common scalar out of a finite sum:

  * left: the WHAM gauge `f ↦ f + C` rescales the density by `exp (-(β * C))`
    (`WHAM.rescaledPmf`), and the unit-mass condition pins `C = 0`;
  * right: shifting the Metropolis energy `E ↦ E + C` scales the Boltzmann
    weights and the partition function by `exp (-(β * C))`, while the
    normalized distribution `pi` and the transition kernel are unchanged.

  No physical bridge premise is introduced.  The only cross-interface inputs
  are symbol/parameter conventions (`whamExp`, `bridgePremise`,
  `shiftEnergy`, `scaleFactor`) and the elementary finite-sum scaling law
  shared by both sides.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open WHAM Metropolis

noncomputable section

/-- **Bridge premise BP1 — exponential-law alignment.**
The left interface's `WHAM.ExpLaw` is instantiated by the real exponential
`Real.exp`, already supplied by the accepted left artifact as
`WHAM.realExpLaw`; `Real.exp` is also the exponential used by the right
interface in `Metropolis.Chain.weight` and `Metropolis.Chain.accept`.
This is a definitional alignment, discharged by `WHAM.realExpLaw`. -/
def whamExp : WHAM.ExpLaw := WHAM.realExpLaw

/-- The aligned exponential law computes `Real.exp`. -/
theorem whamExp_exp : whamExp.exp = Real.exp := rfl

/-- **Bridge premise BP2 — inverse-temperature alignment (convention).**
`bridgeBeta β M` records that the left gauge parameter `β` and the right
chain's inverse temperature `M.beta` are the same real number (same energy
unit and inverse-energy scale). -/
def bridgeBeta {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (β : ℝ) (M : Metropolis.Chain Ω) : Prop :=
  M.beta = β

/-- **Bridge premise for this relation.**
Bundles the two alignment conventions: the shared inverse-temperature
parameter (`M.beta = β`) and the shared exponential law
(`WHAM.realExpLaw.exp = Real.exp`, which holds by `rfl`).  It carries no
physical content beyond symbol alignment. -/
def bridgePremise {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (β : ℝ) (M : Metropolis.Chain Ω) : Prop :=
  bridgeBeta β M ∧ WHAM.realExpLaw.exp = Real.exp

/-- **Symbol mapping — right-side counterpart of `WHAM.gaugeShift`.**
Shift the energy function of a Metropolis chain by an additive constant
`C : ℝ`, leaving the inverse temperature and the symmetric proposal kernel
unchanged.  This is the right analogue of shifting the WHAM offsets
`f ↦ f + C` (`WHAM.gaugeShift f C`). -/
def shiftEnergy {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (M : Metropolis.Chain Ω) (C : ℝ) : Metropolis.Chain Ω where
  energy := fun x => M.energy x + C
  beta := M.beta
  beta_pos := M.beta_pos
  nonempty := M.nonempty
  q := M.q
  q_symm := M.q_symm
  q_diag := M.q_diag
  q_nonneg := M.q_nonneg
  q_sum_eq_one := M.q_sum_eq_one

/-- **Symbol mapping — the common exponential scale factor.**
`scaleFactor β C = exp (-(β * C))`.  It is the factor by which the left
density is rescaled (`WHAM.rescaledPmf`) and by which the right Boltzmann
weights and partition function scale under `shiftEnergy`. -/
def scaleFactor (β C : ℝ) : ℝ := Real.exp (-(β * C))

/-- Left symbol mapping: `WHAM.rescaledPmf` and the scaled density
`x ↦ scaleFactor β C * p x` coincide definitionally for `WHAM.realExpLaw`. -/
theorem rescaledPmf_eq_scaleFactor (β C : ℝ) (p : ℝ → ℝ) :
    WHAM.rescaledPmf WHAM.realExpLaw β C p = fun x => scaleFactor β C * p x := rfl

/-- Right symbol mapping: the scaled weight `w ↦ scaleFactor β C * w`. -/
def scaledWeight (β C : ℝ) (w : ℝ) : ℝ := scaleFactor β C * w

end

end ChemRelation