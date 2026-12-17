/-
  Relation TH-000013 (Weighted Histogram Analysis Method)
            <-> TH-000186 (Metropolis Canonical Sampling and Detailed Balance)

  Proofs module: the right-side energy-shift covariance, the left-side
  gauge identities read through `WHAM.realExpLaw`, the shared finite-sum
  scaling law, and the concrete witness computations.
-/
import Definitions

namespace ChemRelation

open WHAM Metropolis

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## Right-side energy-shift covariance (analogue of the WHAM gauge) -/

/-- The inverse temperature of `shiftEnergy M C` is unchanged. -/
theorem shiftEnergy_beta (M : Metropolis.Chain Ω) (C : ℝ) :
    (shiftEnergy M C).beta = M.beta := rfl

/-- The energy function of `shiftEnergy M C` is shifted by `C`. -/
theorem shiftEnergy_energy (M : Metropolis.Chain Ω) (C : ℝ) (x : Ω) :
    (shiftEnergy M C).energy x = M.energy x + C := rfl

/-- Shifting the energy by `C` multiplies every Boltzmann weight by
`scaleFactor M.beta C = exp (-(M.beta * C))`. -/
theorem shiftEnergy_weight (M : Metropolis.Chain Ω) (C : ℝ) (x : Ω) :
    (shiftEnergy M C).weight x = scaleFactor M.beta C * M.weight x := by
  simp only [Metropolis.Chain.weight, scaleFactor, shiftEnergy]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Shifting the energy by `C` multiplies the partition function by the same
factor `scaleFactor M.beta C = exp (-(M.beta * C))`. -/
theorem shiftEnergy_partition (M : Metropolis.Chain Ω) (C : ℝ) :
    (shiftEnergy M C).partition = scaleFactor M.beta C * M.partition := by
  unfold Metropolis.Chain.partition
  calc
    ∑ x : Ω, (shiftEnergy M C).weight x
        = ∑ x : Ω, scaleFactor M.beta C * M.weight x :=
          Finset.sum_congr rfl (fun x _ => shiftEnergy_weight M C x)
    _ = scaleFactor M.beta C * ∑ x : Ω, M.weight x := by
          have h := Finset.mul_sum (Finset.univ : Finset Ω)
            (fun x => M.weight x) (scaleFactor M.beta C)
          simpa using h.symm

/-- The normalized Boltzmann distribution `pi` is invariant under an additive
shift of the energy: the factor `exp (-(M.beta * C))` cancels between the
weights and the partition function. -/
theorem shiftEnergy_pi (M : Metropolis.Chain Ω) (C : ℝ) :
    (shiftEnergy M C).pi = M.pi := by
  funext x
  have hs : scaleFactor M.beta C ≠ 0 := by
    unfold scaleFactor
    exact (Real.exp_pos _).ne'
  calc
    (shiftEnergy M C).pi x
        = (shiftEnergy M C).weight x / (shiftEnergy M C).partition :=
          Metropolis.Chain.pi_eq_weight_div (shiftEnergy M C) x
    _ = (scaleFactor M.beta C * M.weight x) /
          (scaleFactor M.beta C * M.partition) := by
          rw [shiftEnergy_weight, shiftEnergy_partition]
    _ = M.weight x / M.partition := mul_div_mul_left _ _ hs
    _ = M.pi x := (Metropolis.Chain.pi_eq_weight_div M x).symm

/-- Pointwise form of `shiftEnergy_pi`. -/
theorem shiftEnergy_pi_apply (M : Metropolis.Chain Ω) (C : ℝ) (x : Ω) :
    (shiftEnergy M C).pi x = M.pi x := by
  rw [shiftEnergy_pi]

/-- The Metropolis acceptance probability depends only on the energy
difference, so the acceptance probability is invariant under the energy
shift `E ↦ E + C`. -/
theorem shiftEnergy_accept (M : Metropolis.Chain Ω) (C : ℝ) (x y : Ω) :
    (shiftEnergy M C).accept x y = M.accept x y := by
  unfold Metropolis.Chain.accept
  simp only [shiftEnergy]
  have h : -(M.beta * ((M.energy y + C) - (M.energy x + C)))
      = -(M.beta * (M.energy y - M.energy x)) := by ring
  rw [h]

/-- The transition kernel `P` is invariant under the energy shift. -/
theorem shiftEnergy_P (M : Metropolis.Chain Ω) (C : ℝ) (x y : Ω) :
    (shiftEnergy M C).P x y = M.P x y := by
  unfold Metropolis.Chain.P
  have hq : (shiftEnergy M C).q = M.q := rfl
  rw [hq]
  simp only [shiftEnergy_accept]

/-- The one-step action `step` on probability vectors is invariant under the
energy shift. -/
theorem shiftEnergy_step (M : Metropolis.Chain Ω) (C : ℝ) :
    (shiftEnergy M C).step = M.step := by
  funext μ y
  unfold Metropolis.Chain.step
  exact Finset.sum_congr rfl (fun x _ => by rw [shiftEnergy_P])

/-- Every equilibrium expectation value is invariant under the energy
shift, because it only depends on `pi`. -/
theorem shiftEnergy_equilibriumAverage (M : Metropolis.Chain Ω) (C : ℝ)
    (A : Ω → ℝ) :
    (shiftEnergy M C).equilibriumAverage A = M.equilibriumAverage A := by
  rw [Metropolis.Chain.equilibriumAverage_eq_sum (M := shiftEnergy M C),
    Metropolis.Chain.equilibriumAverage_eq_sum (M := M)]
  simp only [shiftEnergy_pi_apply]

/-- **Bundled energy-shift covariance of the Metropolis chain:**
weights and partition function scale by `exp (-(M.beta * C))`, while `pi`,
`accept`, `P`, `step` and `equilibriumAverage` are unchanged. -/
theorem shiftEnergy_covariant (M : Metropolis.Chain Ω) (C : ℝ) :
    (∀ x, (shiftEnergy M C).weight x = scaleFactor M.beta C * M.weight x) ∧
      ((shiftEnergy M C).partition = scaleFactor M.beta C * M.partition) ∧
      ((shiftEnergy M C).pi = M.pi) ∧
      (∀ x y, (shiftEnergy M C).accept x y = M.accept x y) ∧
      (∀ x y, (shiftEnergy M C).P x y = M.P x y) ∧
      ((shiftEnergy M C).step = M.step) :=
  ⟨shiftEnergy_weight M C, shiftEnergy_partition M C, shiftEnergy_pi M C,
    shiftEnergy_accept M C, shiftEnergy_P M C, shiftEnergy_step M C⟩

/-! ## Left-side gauge identities through `WHAM.realExpLaw` -/

/-- Left gauge mass scaling at the real exponential law: rescaling the
normalized WHAM density by `exp (-(β * C))` scales its grid mass to
`scaleFactor β C = exp (-(β * C))`. -/
theorem left_gauge_mass (β C : ℝ) (grid : List ℝ) (ws : List WHAM.Window)
    (S : WHAM.WhamSolution WHAM.realExpLaw β grid ws) :
    WHAM.gridIntegral grid (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf)
      = scaleFactor β C := by
  simpa [scaleFactor, WHAM.realExpLaw] using
    WHAM.gauge_rescaled_mass WHAM.realExpLaw β C grid ws S

/-- Left normalization pins the additive gauge: for `β ≠ 0`, the rescaled
normalized WHAM density has unit grid mass if and only if `C = 0`. -/
theorem left_gauge_normalized_iff (β C : ℝ) (hβ : β ≠ 0) (grid : List ℝ)
    (ws : List WHAM.Window) (S : WHAM.WhamSolution WHAM.realExpLaw β grid ws) :
    WHAM.gridIntegral grid (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf) = 1 ↔ C = 0 :=
  WHAM.gauge_rescaled_normalized_iff WHAM.realExpLaw β C hβ grid ws S

/-- Uniform form of the left gauge statement: for every `C'`, unit grid mass
holds if and only if `C' = 0`. -/
theorem left_forall_normalized_iff (β : ℝ) (hβ : β ≠ 0) (grid : List ℝ)
    (ws : List WHAM.Window) (S : WHAM.WhamSolution WHAM.realExpLaw β grid ws) :
    ∀ C' : ℝ,
      WHAM.gridIntegral grid (WHAM.rescaledPmf WHAM.realExpLaw β C' S.pmf) = 1 ↔
        C' = 0 :=
  fun C' => left_gauge_normalized_iff β C' hβ grid ws S

/-- Uniform form of the right energy-shift invariance: for every `C'`, the
normalized Boltzmann distribution `pi` is unchanged. -/
theorem right_forall_pi (M : Metropolis.Chain Ω) :
    ∀ C' : ℝ, (shiftEnergy M C').pi = M.pi :=
  fun C' => shiftEnergy_pi M C'

/-! ## The shared finite-sum scaling law -/

omit [DecidableEq Ω] in
/-- **Shared core identity.** Both the left equal-weight grid sum
`WHAM.gridIntegral grid` and the right finite sum `∑ x, ·` over `Ω` pull a
common scalar `c` out of the sum.  This is the elementary identity
`∑ (c * g) = c * ∑ g` that underlies both gauge computations. -/
theorem sum_scale_core (c : ℝ) (grid : List ℝ) (g : ℝ → ℝ) (h : Ω → ℝ) :
    WHAM.gridIntegral grid (fun x => c * g x) = c * WHAM.gridIntegral grid g ∧
      (∑ x : Ω, c * h x) = c * ∑ x : Ω, h x := by
  refine ⟨WHAM.gridIntegral_const_mul grid c g, ?_⟩
  have hsum := Finset.mul_sum (Finset.univ : Finset Ω) h c
  simpa using hsum.symm

/-! ## Concrete witness computations -/

/-- The left witness solution loses unit mass at `C = 1`: its rescaled grid
mass is `exp (-1) ≠ 1`. -/
theorem witness_left_mass_one :
    WHAM.gridIntegral WHAM.witnessGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 1 WHAM.witnessSolution.pmf) =
      Real.exp (-1) := by
  simpa [scaleFactor] using
    left_gauge_mass 1 1 WHAM.witnessGrid WHAM.witnessWindows WHAM.witnessSolution

/-- The two-state `boolChain` has a non-uniform stationary distribution. -/
theorem boolChain_pi_ne :
    Metropolis.boolChain.pi false ≠ Metropolis.boolChain.pi true :=
  Metropolis.boolChain.pi_ne_of_energy_ne (x := false) (y := true)
    (by simp [Metropolis.boolChain])

/-- The energy value of `boolChain` is genuinely changed by the shift
`C = 1` (`1 ↦ 2`), so `shiftEnergy` is not a definitional identity on the
energy function. -/
theorem boolChain_shift_energy_ne :
    (shiftEnergy Metropolis.boolChain 1).energy true ≠
      Metropolis.boolChain.energy true := by
  norm_num [shiftEnergy, Metropolis.boolChain]

/-- The partition function of the shifted `boolChain` scales by `exp (-1)`. -/
theorem boolChain_shift_partition :
    (shiftEnergy Metropolis.boolChain 1).partition =
      Real.exp (-1) * Metropolis.boolChain.partition := by
  simpa [scaleFactor, Metropolis.boolChain] using
    shiftEnergy_partition Metropolis.boolChain 1

end

end ChemRelation