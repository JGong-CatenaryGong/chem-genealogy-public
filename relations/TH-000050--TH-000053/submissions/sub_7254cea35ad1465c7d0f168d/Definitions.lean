import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Relation definitions: the HF variational premise as an instance of the Rayleigh–Ritz bound

The relation explored here is a **premise dependency / conditional composition**:

* the right endpoint (TH-000053, Hartree–Fock) does not prove the variational
  principle; its artifact keeps it as the structure field
  `HFRayleigh.exact_le : ∀ s, admissible s → Eexact ≤ energy s`, and says so in its
  premise gaps;
* the left endpoint (TH-000050, linear variation method) *proves* a statement of
  exactly that shape for its own model class: for every coefficient vector whose
  overlap denominator does not vanish,
  `R.energy R.lowest ≤ variationalEnergy A F c`.

So the left theory discharges, inside its model class, the premise the right theory
assumes.  The definitions below name the shared propositional shape and build the
HF record whose `exact_le` field is filled with the left theorem.
-/

namespace ChemRelation

open LinearVariation HFSCF


open LinearVariation

/-- The left endpoint's exact ground energy. -/
noncomputable def lvGround {M : ℕ} {A : ExactHamiltonian M} (R : SpectralResolution A) : ℝ :=
  R.energy R.lowest

/-- The left endpoint's trial energy functional (the Rayleigh quotient). -/
noncomputable def lvEnergy {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N) :
    (Fin N → ℝ) → ℝ :=
  variationalEnergy A F

/-- The left endpoint's admissibility predicate: the overlap denominator does not vanish. -/
def lvAdmissible {M N : ℕ} (F : BasisFunctions M N) : (Fin N → ℝ) → Prop :=
  fun c => overlapDenominator F c ≠ 0

/-- Left-to-relation re-export: the variational lower bound proved by the left artifact. -/
theorem lv_ground_le_energy {M N : ℕ} {A : ExactHamiltonian M} (R : SpectralResolution A)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (hc : lvAdmissible F c) :
    lvGround R ≤ lvEnergy A F c :=
  R.ground_le_variationalEnergy F c hc

/-- Left-to-relation re-export: the left artifact also proves the bound at the level of the
shared kernel interface `VariationalInterface`. -/
theorem lv_interface_bound {M N : ℕ} {A : ExactHamiltonian M} (R : SpectralResolution A)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (hc : lvAdmissible F c) :
    (rayleighRitzInterface A F R).energy 0 ≤ (rayleighRitzInterface A F R).energyExpectation c :=
  rayleighRitzInterface_ground_le R F c hc



open HFSCF

/-- The right endpoint's HF record, re-exported. -/
abbrev HFEmitter (State : Type*) := HFSCF.HFRayleigh State

/-- The right endpoint's variational principle field, as a standalone proposition. -/
def hfVariationalPrinciple {State : Type*} (V : HFEmitter State) : Prop :=
  ∀ s : State, V.admissible s → V.Eexact ≤ V.energy s

/-- Right-to-relation re-export: the variational principle field of an HF record. -/
theorem hf_principle_holds {State : Type*} (V : HFEmitter State) : hfVariationalPrinciple V :=
  V.exact_le

/-- Right-to-relation re-export: the HF energy is an upper bound to the exact energy. -/
theorem hf_bound {State : Type*} (V : HFEmitter State) : V.Eexact ≤ V.EHF :=
  V.hf_energy_ge_exact

/-- Right-to-relation re-export: the correlation energy is nonpositive. -/
theorem hf_corr_nonpos {State : Type*} (V : HFEmitter State) : V.correlationEnergy ≤ 0 :=
  V.correlationEnergy_nonpos



/-- The propositional shape shared by the two endpoints: a state space with an
admissibility predicate, a trial energy functional and an exact ground energy,
together with "the exact energy lower-bounds the trial energy on admissible states".

This is literally the type of `HFRayleigh.exact_le`; it is also the conclusion of
`SpectralResolution.ground_le_variationalEnergy`. -/
def IsVariationalPremise {State : Type*} (admissible : State → Prop) (energy : State → ℝ)
    (Eexact : ℝ) : Prop :=
  ∀ s : State, admissible s → Eexact ≤ energy s

/-- The left endpoint's coefficients as an admissible state space. -/
def CoefficientAdmissible {M N : ℕ} (F : BasisFunctions M N) : (Fin N → ℝ) → Prop :=
  lvAdmissible F

/-- The HF record built from a Rayleigh–Ritz model.

* trial states: coefficient vectors `Fin N → ℝ`;
* trial energy: the Rayleigh quotient `variationalEnergy A F`;
* admissible states: those with nonvanishing overlap denominator;
* exact ground: the lowest level of the exact spectral resolution, `R.energy R.lowest`;
* `exact_le`: **filled in by the left theorem**, not assumed;
* the determinant class is the single state `hf` (the HF point of the model), so that
  `hf_optimal` reduces to reflexivity on that class.

The record is nonempty exactly when a coefficient vector with nonvanishing overlap
denominator is supplied (`hden`). -/
noncomputable def lvHF {M N : ℕ} (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (R : SpectralResolution A) (hf : Fin N → ℝ) (hden : overlapDenominator F hf ≠ 0) :
    HFRayleigh (Fin N → ℝ) where
  energy := variationalEnergy A F
  admissible := CoefficientAdmissible F
  Eexact := lvGround R
  exact_le := fun c hc => lv_ground_le_energy R F c hc
  IsDeterminant := fun c => c = hf
  det_admissible := by
    intro c hc
    rw [hc]
    exact hden
  hf := hf
  hf_isDet := rfl
  hf_optimal := by
    intro s hs
    rw [hs]

end ChemRelation
