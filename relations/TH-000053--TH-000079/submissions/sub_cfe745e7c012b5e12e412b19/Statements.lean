import Definitions

/-!
  Public statements for the conditional composition between TH-000053
  (Hartree–Fock SCF theory) and TH-000079 (Hückel chain/ring spectra).

  Main declaration `ChemRelation.Result`: under the explicit zero-mean-field
  bridge `ChainHFBridge` (B1), right-hand Hückel chain eigenpairs
  (`HMOSPEC.chain_hasEigenvector`) are eigenpairs of the left-hand Fock operator
  `fock = h + ∑_{j∈occ}(J_j - K_j)` with `J = K = 0`, so all occupied chain
  orbitals are nonzero Fock solutions and the constant SCF orbit is
  self-consistent.  The finite Hückel chain spectrum supplies a Rayleigh
  variational instance with exact ground energy equal to the HF energy and
  vanishing correlation energy.

  Boundary/exclusion lemmas record:
  * `boundary_generalHF_not_determined_by_Huckel`: general HF theory admits
    strictly negative correlation energy (left concrete strict instance), so
    Hückel spectra do not determine the full HF variational sector;
  * `boundary_nonzero_meanField_breaks_chain`: with nonzero Coulomb operator,
    the Fock operator differs from the Hückel chain operator, so the
    zero-mean-field bridge is indispensable.
-/

noncomputable section

namespace ChemRelation

/-- Under bridge B1 the left Fock equations hold directly for every occupied
Hückel chain orbital. -/
theorem ChainHFBridge.isFockSolution {α β : ℝ} {N : ℕ} (b : ChainHFBridge α β N) :
    b.model.IsFockSolution := by
  intro i hi
  have heig := HMOSPEC.chain_hasEigenvector α β i
  refine ⟨?_, HMOSPEC.chainEnergy α β i, ?_⟩
  · rw [b.orbital_eq]
    exact HMOSPEC.chain_nonzero i
  · rw [b.orbital_eq]
    calc
      b.model.fock (HMOSPEC.chainCoeff (N := N))
          (HMOSPEC.chainCoeff (N := N) i)
          = HMOSPEC.chainOperator α β N (HMOSPEC.chainCoeff (N := N) i) :=
            b.fock_apply_eq_chain (HMOSPEC.chainCoeff (N := N))
              (HMOSPEC.chainCoeff (N := N) i)
      _ = HMOSPEC.chainEnergy α β i • HMOSPEC.chainCoeff (N := N) i :=
            heig.apply_eq_smul

/-- **Main relation declaration.** Conditional composition of the Hückel
open-chain spectrum (TH-000079) with the Hartree–Fock SCF interface
(TH-000053) under the explicit zero-mean-field bridge B1
(`ChainHFBridge`).

  The conclusion combines:
  * the explicit Fock eigen-equation for every Hückel chain mode, with the same
    eigenvalues `chainEnergy α β j`;
  * the left `IsFockSolution` and `IsSelfConsistent` predicates for the model;
  * the left SCF iteration law: every stationary point of the constant SCF orbit
    is self-consistent;
  * the left Rayleigh upper bound and energy decomposition on the Hückel
    spectral variational instance, with correlation energy exactly zero. -/
theorem Result {α β : ℝ} {N : ℕ} (b : ChainHFBridge α β N) :
    (∀ j : Fin N,
      b.model.fock b.model.orbital (HMOSPEC.chainCoeff (N := N) j) =
        HMOSPEC.chainEnergy α β j • HMOSPEC.chainCoeff (N := N) j) ∧
    b.model.IsFockSolution ∧
    b.model.IsSelfConsistent b.model.orbital ∧
    (∀ n : ℕ, HFSCF.HFModel.IsStationaryAt
        (fun _ : ℕ => b.model.orbital) n →
      b.model.IsSelfConsistent ((fun _ : ℕ => b.model.orbital) n)) ∧
    (chainRayleigh α β b.hN).Eexact ≤ (chainRayleigh α β b.hN).EHF ∧
    (chainRayleigh α β b.hN).correlationEnergy = 0 ∧
    (chainRayleigh α β b.hN).EHF + (chainRayleigh α β b.hN).correlationEnergy =
      (chainRayleigh α β b.hN).Eexact := by
  have hfock : b.model.IsFockSolution := b.isFockSolution
  have hself : b.model.IsSelfConsistent b.model.orbital :=
    (HFSCF.HFModel.isFockSolution_iff_selfConsistent b.model).mp hfock
  have horbit : b.model.SCFOrbit (fun _ : ℕ => b.model.orbital) :=
    HFSCF.HFModel.scfOrbit_const_of_selfConsistent b.model hself
  have hstat : ∀ n : ℕ, HFSCF.HFModel.IsStationaryAt
      (fun _ : ℕ => b.model.orbital) n →
      b.model.IsSelfConsistent ((fun _ : ℕ => b.model.orbital) n) :=
    fun n hn => HFSCF.HFModel.selfConsistent_of_stationary b.model horbit hn
  refine ⟨?_, hfock, hself, hstat, ?_, ?_, ?_⟩
  · intro j
    have heig := (HMOSPEC.chain_hasEigenvector α β j).apply_eq_smul
    calc
      b.model.fock b.model.orbital (HMOSPEC.chainCoeff (N := N) j)
          = HMOSPEC.chainOperator α β N
              (HMOSPEC.chainCoeff (N := N) j) :=
            b.fock_apply_eq_chain b.model.orbital
              (HMOSPEC.chainCoeff (N := N) j)
      _ = HMOSPEC.chainEnergy α β j • HMOSPEC.chainCoeff (N := N) j := heig
  · exact (chainRayleigh α β b.hN).hf_energy_ge_exact
  · exact chainRayleigh_correlationEnergy α β b.hN
  · exact (chainRayleigh α β b.hN).energy_add_correlationEnergy

/-- The zero-mean-field Hückel model admits the left variational bridge
premise A8 as an implication: its Fock solution was proved independently from
the right-hand eigenpair theorem, so `optimal_implies_fock` holds regardless of
whether the arbitrary `detEnergy` field is minimized. -/
theorem ChainHFBridge.variationalFockBridge {α β : ℝ} {N : ℕ}
    (b : ChainHFBridge α β N) :
    HFSCF.VariationalFockBridge b.model :=
  ⟨fun _ => b.isFockSolution⟩

/-- Boundary point: the general Hartree–Fock side admits strictly negative
correlation energy (the concrete strict-bound instance of TH-000053), while the
single-determinant Hückel chain construction yields zero correlation energy.
Hence Hückel spectra do not determine the full HF variational/correlation
sector, and result equivalence is not claimed. -/
theorem boundary_generalHF_not_determined_by_Huckel :
    HFSCF.exampleRayleighStrict.correlationEnergy < 0 :=
  HFSCF.exampleRayleighStrict_correlationEnergy

/-- A concrete one-site HF model with the same Hückel one-electron part but a
nonzero Coulomb operator; used only to show that the zero-mean-field bridge B1
cannot be dropped. -/
noncomputable def perturbedModel : HFSCF.HFModel (Fin 1 → ℝ) (Fin 1) where
  h := HMOSPEC.chainOperator 0 0 1
  J := fun _ => LinearMap.id
  K := fun _ => 0
  occ := Finset.univ
  orbital := HMOSPEC.chainCoeff (N := 1)
  detEnergy := fun _ => 0

/-- Exclusion boundary: if the Coulomb operator is nonzero, the Fock operator
differs from the Hückel chain operator; right-hand chain eigenpairs alone do not
give left Fock equations without the zero-mean-field hypothesis. -/
theorem boundary_nonzero_meanField_breaks_chain :
    perturbedModel.fock perturbedModel.orbital ≠
      HMOSPEC.chainOperator 0 0 1 := by
  intro h
  have hx := congrArg
    (fun T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) => T (fun _ : Fin 1 => (1 : ℝ))) h
  have hleft : perturbedModel.fock perturbedModel.orbital
      (fun _ : Fin 1 => (1 : ℝ)) = fun _ : Fin 1 => (1 : ℝ) := by
    rw [HFSCF.HFModel.fock_apply]
    ext r
    simp [perturbedModel, HMOSPEC.chainOperator, HMOSPEC.chainH]
  have hright : HMOSPEC.chainOperator 0 0 1
      (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    ext r
    simp [HMOSPEC.chainOperator, HMOSPEC.chainH]
  rw [hleft, hright] at hx
  have h0 := congrFun hx (0 : Fin 1)
  norm_num at h0

/-- Nonempty concrete bridge witness at `α = 0`, `β = 1`, `N = 2`. -/
noncomputable def witnessBridge : ChainHFBridge 0 1 2 :=
  chainHFBridgeWitness 0 1 (by norm_num)

/-- Concrete witness checks: the bridge model satisfies the left Fock and
self-consistency predicates, the left variational bridge A8 is satisfiable on
the witness, the Hückel Rayleigh instance has zero correlation energy, and the
explicit Fock eigen-equation holds for the two chain modes at `N = 2`. -/
theorem witness_concrete :
    witnessBridge.model.IsFockSolution ∧
    witnessBridge.model.IsSelfConsistent witnessBridge.model.orbital ∧
    (chainRayleigh 0 1 witnessBridge.hN).correlationEnergy = 0 ∧
    witnessBridge.model.fock witnessBridge.model.orbital
        (HMOSPEC.chainCoeff (N := 2) (0 : Fin 2)) =
      HMOSPEC.chainEnergy 0 1 (0 : Fin 2) • HMOSPEC.chainCoeff (N := 2) 0 ∧
    witnessBridge.model.fock witnessBridge.model.orbital
        (HMOSPEC.chainCoeff (N := 2) (1 : Fin 2)) =
      HMOSPEC.chainEnergy 0 1 (1 : Fin 2) • HMOSPEC.chainCoeff (N := 2) 1 := by
  have hres := Result witnessBridge
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.2.2.1, hres.1 (0 : Fin 2), hres.1 (1 : Fin 2)⟩

/-- The concrete witness instantiates the main relation declaration. -/
theorem witness_Result :
    (∀ j : Fin 2,
      witnessBridge.model.fock witnessBridge.model.orbital
          (HMOSPEC.chainCoeff (N := 2) j) =
        HMOSPEC.chainEnergy 0 1 j • HMOSPEC.chainCoeff (N := 2) j) ∧
    witnessBridge.model.IsFockSolution ∧
    witnessBridge.model.IsSelfConsistent witnessBridge.model.orbital ∧
    (∀ n : ℕ, HFSCF.HFModel.IsStationaryAt
        (fun _ : ℕ => witnessBridge.model.orbital) n →
      witnessBridge.model.IsSelfConsistent
        ((fun _ : ℕ => witnessBridge.model.orbital) n)) ∧
    (chainRayleigh 0 1 witnessBridge.hN).Eexact ≤
      (chainRayleigh 0 1 witnessBridge.hN).EHF ∧
    (chainRayleigh 0 1 witnessBridge.hN).correlationEnergy = 0 ∧
    (chainRayleigh 0 1 witnessBridge.hN).EHF +
        (chainRayleigh 0 1 witnessBridge.hN).correlationEnergy =
      (chainRayleigh 0 1 witnessBridge.hN).Eexact :=
  Result witnessBridge

end ChemRelation
