/-
  Relation bridge definitions: TH-000013 (WHAM) × TH-000014 (BIND).

  The bridge reads a one-site binding equilibrium as a normalized two-state
  probability on the two-point grid `{-1, +1}`: grid point `-1` is the
  unbound state and grid point `+1` is the bound state.  The bound-state
  mass is the BIND fractional occupancy `θ = [L]/(K_d+[L])`.  The WHAM
  gauge action `p ↦ exp(-βC) p` is then the Boltzmann rescaling of the
  bound-state weight.

  This is a declared two-state representation, not a claim that WHAM
  estimates `K_d` or that the full WHAM model is equivalent to binding
  equilibrium.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

open WHAM BIND

/-- The BIND occupancy transported to the bridge. -/
def bindingTheta (Kd ligand : ℝ) : ℝ :=
  BIND.fractionalOccupancy Kd ligand

/-- Two-state bridge density: unbound at grid point `-1`, bound at `+1`. -/
def bindingPmf (Kd ligand : ℝ) : ℝ → ℝ :=
  fun x =>
    if x = -1 then 1 - bindingTheta Kd ligand
    else if x = 1 then bindingTheta Kd ligand
    else 0

/-- The declared two-state bridge premise: grid point `+1` carries the
  BIND bound-state probability and grid point `-1` the unbound probability.
  This is a modeling identification, not a theorem about the full WHAM
  model; it is proved from the definitions in `Proofs.bridgePremise_holds`
  so that it is an explicit, checkable assumption rather than a hidden
  convention. -/
structure BridgePremise where
  bound_eq : ∀ {Kd ligand : ℝ}, 0 < Kd → 0 ≤ ligand →
    bindingPmf Kd ligand 1 = BIND.fractionalOccupancy Kd ligand
  unbound_eq : ∀ {Kd ligand : ℝ}, 0 < Kd → 0 ≤ ligand →
    bindingPmf Kd ligand (-1) = 1 - BIND.fractionalOccupancy Kd ligand

/-- The two-point bridge grid, reused from the WHAM witness. -/
def bindingGrid : List ℝ := WHAM.witnessGrid

/-- The bias-only WHAM denominator evaluated on the two witness windows.
  The histogram fields are irrelevant to the denominator. -/
def bindingDenom (β : ℝ) (f : Nat → ℝ) (x : ℝ) : ℝ :=
  WHAM.denominator WHAM.realExpLaw β f WHAM.witnessWindows x

/-- The two-state partition sum of the first witness bias. -/
def bindingI1 (Kd ligand β : ℝ) : ℝ :=
  (1 - bindingTheta Kd ligand) +
    bindingTheta Kd ligand * Real.exp (-(β * Real.log 3))

/-- The two-state partition sum of the second witness bias. -/
def bindingI2 (Kd ligand β : ℝ) : ℝ :=
  (1 - bindingTheta Kd ligand) * Real.exp (-(β * Real.log 3)) +
    bindingTheta Kd ligand

/-- Window offsets that solve the second WHAM equation for the two-state
  bridge density.  They are defined by inverting the declared exponential
  law on the two-state partition sums. -/
def bindingF (Kd ligand β : ℝ) : Nat → ℝ :=
  fun n =>
    if n = 1 then -(1 / β) * Real.log (bindingI1 Kd ligand β)
    else if n = 2 then -(1 / β) * Real.log (bindingI2 Kd ligand β)
    else 0

/-- The denominator is strictly positive for the two-point bridge data. -/
theorem bindingDenom_pos (β : ℝ) (f : Nat → ℝ) (x : ℝ) :
    0 < bindingDenom β f x :=
  WHAM.denominator_pos WHAM.realExpLaw β f WHAM.witnessWindows
    (by simp [WHAM.witnessWindows]) x

/-- The denominator is nonzero for the two-point bridge data. -/
theorem bindingDenom_ne_zero (β : ℝ) (f : Nat → ℝ) (x : ℝ) :
    bindingDenom β f x ≠ 0 :=
  (bindingDenom_pos β f x).ne'

/-- The transported occupancy is nonnegative. -/
theorem bindingTheta_nonneg {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) : 0 ≤ bindingTheta Kd ligand :=
  BIND.fractionalOccupancy_nonneg hKd hligand

/-- The transported occupancy is strictly below one. -/
theorem bindingTheta_lt_one {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) : bindingTheta Kd ligand < 1 :=
  BIND.fractionalOccupancy_lt_one hKd hligand

/-- The bridge density is nonnegative on the two-point grid. -/
theorem bindingPmf_nonneg {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) {x : ℝ} (hx : x = -1 ∨ x = 1) :
    0 ≤ bindingPmf Kd ligand x := by
  rcases hx with rfl | rfl
  · simp [bindingPmf]
    linarith [bindingTheta_lt_one hKd hligand]
  · simp [bindingPmf]
    norm_num
    exact bindingTheta_nonneg hKd hligand

/-- The bridge density has unit total mass on the two-point grid. -/
theorem bindingPmf_mass_one {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) :
    WHAM.gridIntegral bindingGrid (bindingPmf Kd ligand) = 1 := by
  simp [bindingGrid, WHAM.witnessGrid, WHAM.gridIntegral, bindingPmf]
  norm_num

/-- A nonnegative bridge histogram for one window.  It splits the product
  `p * denominator` equally between the two windows, so the two window
  histograms sum to the WHAM numerator. -/
def bindingHist (Kd ligand β : ℝ) (x : ℝ) : ℝ :=
  if x = -1 ∨ x = 1 then
    bindingPmf Kd ligand x * bindingDenom β (bindingF Kd ligand β) x / 2
  else 0

/-- The bridge histogram is nonnegative. -/
theorem bindingHist_nonneg {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (β : ℝ) (x : ℝ) :
    0 ≤ bindingHist Kd ligand β x := by
  unfold bindingHist
  split_ifs with hx
  · exact div_nonneg
      (mul_nonneg (bindingPmf_nonneg hKd hligand hx)
        (bindingDenom_pos β (bindingF Kd ligand β) x).le)
      (by norm_num)
  · norm_num

/-- First bridge window: the first WHAM witness window with its histogram
  replaced by the bridge histogram. -/
def bindingWindow1 (Kd ligand β : ℝ) (hKd : 0 < Kd) (hligand : 0 ≤ ligand) :
    WHAM.Window :=
  { WHAM.witnessW1 with
    histogram := bindingHist Kd ligand β
    histogramNonneg := bindingHist_nonneg hKd hligand β }

/-- Second bridge window. -/
def bindingWindow2 (Kd ligand β : ℝ) (hKd : 0 < Kd) (hligand : 0 ≤ ligand) :
    WHAM.Window :=
  { WHAM.witnessW2 with
    histogram := bindingHist Kd ligand β
    histogramNonneg := bindingHist_nonneg hKd hligand β }

/-- The two bridge windows. -/
def bindingWindows (Kd ligand β : ℝ) (hKd : 0 < Kd) (hligand : 0 ≤ ligand) :
    List WHAM.Window :=
  [bindingWindow1 Kd ligand β hKd hligand,
   bindingWindow2 Kd ligand β hKd hligand]

end ChemRelation
