/-
  Relation TH-000013 (Weighted Histogram Analysis Method)
            <-> TH-000186 (Metropolis Canonical Sampling and Detailed Balance)

  Statements module: the main relation declaration `ChemRelation.Result`,
  the compatibility boundary / exclusion-point lemma, and a non-empty
  concrete witness.

  The relation is a mathematical coincidence at the level of the
  finite-carrier normalization/gauge algebra of the Boltzmann factor
  `exp (-(β * C))`: the same scalar rescales the unnormalized weights/mass
  on both sides, but normalization acts oppositely — on the left it pins
  `C = 0`, on the right `pi` is invariant for every `C` because the
  partition function scales along with the weights.
-/
import Proofs

namespace ChemRelation

open WHAM Metropolis
open scoped BigOperators

noncomputable section

/-- **Main relation result: normalization/gauge coincidence between
TH-000013 (WHAM) and TH-000186 (Metropolis).**

Hypotheses:
* `β C : ℝ` — shared inverse temperature and additive gauge/shift parameter;
* `grid`, `ws`, `S : WHAM.WhamSolution WHAM.realExpLaw β grid ws` — a
  normalized finite-grid WHAM solution at the real exponential law;
* `M : Metropolis.Chain Ω` — a finite-state Metropolis chain on a finite type
  `Ω`, with `bridgePremise β M` (the alignment `M.beta = β` and the
  definitional exponential alignment `WHAM.realExpLaw.exp = Real.exp`).

Conclusions:
1. left gauge mass: `WHAM.rescaledPmf` multiplies the grid mass by
   `scaleFactor β C = exp (-(β * C))`;
2. left normalization pins the gauge: unit mass holds iff `C = 0`;
3. right weight scaling: shifting the energy by `C` multiplies every
   Boltzmann weight by `scaleFactor β C`;
4. right partition scaling: the partition function scales by the same factor;
5. right normalized distribution is invariant: `π` is unchanged;
6. right acceptance and transition kernel are invariant (they depend only on
   energy differences);
7. gauge dichotomy: `π` is invariant for every shift `C'`, while unit mass of
   the rescaled WHAM density holds only at `C' = 0`. -/
theorem Result
    (β C : ℝ) (grid : List ℝ) (ws : List WHAM.Window)
    (S : WHAM.WhamSolution WHAM.realExpLaw β grid ws)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (M : Metropolis.Chain Ω)
    (hβ : bridgePremise β M) :
    (WHAM.gridIntegral grid (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf)
        = scaleFactor β C) ∧
      (WHAM.gridIntegral grid (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf) = 1 ↔ C = 0) ∧
      (∀ x : Ω, (shiftEnergy M C).weight x = scaleFactor β C * M.weight x) ∧
      ((shiftEnergy M C).partition = scaleFactor β C * M.partition) ∧
      ((shiftEnergy M C).pi = M.pi) ∧
      (∀ x y : Ω, (shiftEnergy M C).accept x y = M.accept x y) ∧
      (∀ x y : Ω, (shiftEnergy M C).P x y = M.P x y) ∧
      (∀ C' : ℝ, (shiftEnergy M C').pi = M.pi) ∧
      (∀ C' : ℝ, WHAM.gridIntegral grid
          (WHAM.rescaledPmf WHAM.realExpLaw β C' S.pmf) = 1 ↔ C' = 0) := by
  have hβM : M.beta = β := hβ.1
  have hβne : β ≠ 0 := by
    rw [← hβM]
    exact ne_of_gt M.beta_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact left_gauge_mass β C grid ws S
  · exact left_gauge_normalized_iff β C hβne grid ws S
  · intro x
    rw [shiftEnergy_weight, hβM]
  · rw [shiftEnergy_partition, hβM]
  · exact shiftEnergy_pi M C
  · intro x y
    exact shiftEnergy_accept M C x y
  · intro x y
    exact shiftEnergy_P M C x y
  · intro C'
    exact shiftEnergy_pi M C'
  · intro C'
    exact left_gauge_normalized_iff β C' hβne grid ws S

/-- **Compatibility boundary / exclusion point.**
The coincidence is confined to the normalization/gauge algebra and is not a
definitional or model equivalence: at `C = 1` the rescaled normalized left
witness density fails to have unit mass (`exp (-1) ≠ 1`), while the right
normalized Boltzmann distribution of `boolChain` is unchanged; moreover the
right energy function itself really changes (`E_true = 1 ↦ 2`), so
`shiftEnergy` is not the identity on the right interface data. -/
theorem boundary_exclusion_point :
    WHAM.gridIntegral WHAM.witnessGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 1 WHAM.witnessSolution.pmf) ≠ 1 ∧
      (shiftEnergy Metropolis.boolChain 1).pi = Metropolis.boolChain.pi ∧
      (shiftEnergy Metropolis.boolChain 1).energy true ≠
        Metropolis.boolChain.energy true :=
  ⟨WHAM.witness_gauge_one_mass_ne_one, shiftEnergy_pi _ _, boolChain_shift_energy_ne⟩

/-- **Non-empty concrete witness.**
The concrete left solution `WHAM.witnessSolution` (grid `[-1, 1]`, two
harmonic windows, `β = 1`) and the concrete two-state chain
`Metropolis.boolChain` (`β = 1`) realize both sides of the relation at
`C = 1`:
* the left rescaled witness mass is `exp (-1) ≠ 1`;
* the right shifted `boolChain` keeps `pi` with partition scaled by
  `exp (-1)`;
* its stationary distribution is non-uniform (`pi false ≠ pi true`);
* its energy is genuinely shifted (`1 ↦ 2`). -/
theorem witness_concrete :
    WHAM.gridIntegral WHAM.witnessGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 1 WHAM.witnessSolution.pmf) =
      Real.exp (-1) ∧
      WHAM.gridIntegral WHAM.witnessGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 1 WHAM.witnessSolution.pmf) ≠ 1 ∧
      (shiftEnergy Metropolis.boolChain 1).pi = Metropolis.boolChain.pi ∧
      (shiftEnergy Metropolis.boolChain 1).partition =
        Real.exp (-1) * Metropolis.boolChain.partition ∧
      Metropolis.boolChain.pi false ≠ Metropolis.boolChain.pi true ∧
      (shiftEnergy Metropolis.boolChain 1).energy true ≠
        Metropolis.boolChain.energy true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact witness_left_mass_one
  · exact WHAM.witness_gauge_one_mass_ne_one
  · exact shiftEnergy_pi Metropolis.boolChain 1
  · exact boolChain_shift_partition
  · exact boolChain_pi_ne
  · exact boolChain_shift_energy_ne

end

end ChemRelation