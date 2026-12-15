import Proofs.LeftInterface
import Proofs.RightInterface

/-!
  Bridge layer between TH-000053 (Hartree–Fock Self-Consistent-Field Theory, v3)
  and TH-000079 (Hückel Chain and Ring Spectra, v3).

  The left interface supplies the abstract real-vector-space Hartree–Fock model
  `HFSCF.HFModel`, the Fock operator `fock = h + ∑_{j∈occ}(J_j - K_j)`, the
  predicates `IsFockSolution`, `IsSelfConsistent`, `SCFOrbit`, and the
  Rayleigh variational data `HFRayleigh`.

  The right interface supplies the open-chain Hückel Hamiltonian
  `HMOSPEC.chainOperator α β N` on `Fin N → ℝ`, its closed-form eigenpairs
  `chainEnergy α β j` / `chainCoeff j` (`HMOSPEC.chain_hasEigenvector`), and the
  normalized finite spectral ladder.

  The candidate relation is a conditional composition in the zero-mean-field
  (independent-electron) specialization: `ChainHFBridge` packages the explicit
  bridge identification of the Hückel one-electron chain operator with the HF
  one-electron part `h`, with vanishing Coulomb and exchange operators
  `J = K = 0`, all modes occupied, and `orbital = chainCoeff`.  This
  identification is not a theorem of either card; it is kept as an explicit
  hypothesis structure.  A canonical model and nonempty bridge witness are
  provided by `chainHFModel` and `chainHFBridgeWitness`.

  The bridge does not cover the complex ring sector or nonzero mean-field
  SCF/ correlation physics; those exclusions are recorded in `report.json`.
-/

noncomputable section

namespace ChemRelation

/-- Explicit bridge B1: zero-mean-field specialization of the Hartree–Fock
model to the open-chain Hückel one-electron Hamiltonian.

  A bridge instance supplies a `HFModel` on the real site-vector space
  `Fin N → ℝ` whose one-electron part is the Hückel chain operator, whose
  Coulomb and exchange operators vanish identically, whose occupied set is all
  `N` chain modes, and whose occupied orbital assignment is the Hückel
  coefficient family `chainCoeff`.

  This is a modeling hypothesis, not a theorem derivable from either accepted
  interface: neither card states that Hückel is a zero-mean-field HF model. -/
structure ChainHFBridge (α β : ℝ) (N : ℕ) where
  /-- The chain length is positive. / 链长 $N>0$。 -/
  hN : 0 < N
  /-- The Hartree–Fock model used on the Hückel site-vector space. / Hückel 位点向量空间上的 Hartree–Fock 模型。 -/
  model : HFSCF.HFModel (Fin N → ℝ) (Fin N)
  /-- Bridge B1a: the one-electron part is the Hückel chain operator. / 单电子部分等于 Hückel 开链算符。 -/
  h_eq : model.h = HMOSPEC.chainOperator α β N
  /-- Bridge B1b: the Coulomb operator vanishes. / 库仑算符恒为零。 -/
  J_eq : ∀ φ : Fin N → ℝ, model.J φ = 0
  /-- Bridge B1c: the exchange operator vanishes. / 交换算符恒为零。 -/
  K_eq : ∀ φ : Fin N → ℝ, model.K φ = 0
  /-- Bridge B1d: all chain modes are occupied. / 所有开链模均被占据。 -/
  occ_eq : model.occ = Finset.univ
  /-- Bridge B1e: the occupied orbitals are the Hückel chain coefficients. / 占据轨道取 Hückel 开链系数。 -/
  orbital_eq : model.orbital = HMOSPEC.chainCoeff (N := N)

/-- Canonical zero-mean-field HF model on the real chain site space.  The
`detEnergy` field is set to the constant zero because the variational optimality
of a single determinant is not used to derive the Fock equation here; the Fock
equation is supplied independently by the right-hand Hückel eigenpair theorem. -/
noncomputable def chainHFModel (α β : ℝ) (N : ℕ) :
    HFSCF.HFModel (Fin N → ℝ) (Fin N) where
  h := HMOSPEC.chainOperator α β N
  J := fun _ => 0
  K := fun _ => 0
  occ := Finset.univ
  orbital := HMOSPEC.chainCoeff (N := N)
  detEnergy := fun _ => 0

/-- Nonempty concrete bridge witness: the canonical zero-mean-field chain model
satisfies every field of `ChainHFBridge` definitionally. -/
noncomputable def chainHFBridgeWitness (α β : ℝ) {N : ℕ} (hN : 0 < N) :
    ChainHFBridge α β N where
  hN := hN
  model := chainHFModel α β N
  h_eq := rfl
  J_eq := fun _ => rfl
  K_eq := fun _ => rfl
  occ_eq := rfl
  orbital_eq := rfl

/-- Under bridge B1 the Fock operator of the Hückel model acts as the Hückel
chain operator on every vector. -/
theorem ChainHFBridge.fock_apply_eq_chain {α β : ℝ} {N : ℕ} (b : ChainHFBridge α β N)
    (orb : Fin N → Fin N → ℝ) (x : Fin N → ℝ) :
    b.model.fock orb x = HMOSPEC.chainOperator α β N x := by
  rw [HFSCF.HFModel.fock_apply]
  rw [b.h_eq]
  simp [b.J_eq, b.K_eq]

/-- A finite nonempty chain spectrum attains its minimum. -/
private theorem exists_min_chainEnergy (α β : ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ j : Fin N, ∀ k : Fin N,
      HMOSPEC.chainEnergy α β j ≤ HMOSPEC.chainEnergy α β k := by
  obtain ⟨j, _, hj⟩ := Set.exists_min_image (Set.univ : Set (Fin N))
    (fun j => HMOSPEC.chainEnergy α β j) Set.finite_univ
    ⟨⟨0, hN⟩, Set.mem_univ _⟩
  exact ⟨j, fun k => hj k (Set.mem_univ _)⟩

/-- Variational Rayleigh data constructed from the finite Hückel chain spectrum:
all modes are admissible and determinant states, the exact energy is the
spectral minimum, and the HF determinant is a minimizing mode.  Thus the
single-determinant Hückel ground state is exact inside this constructed class
and the correlation energy vanishes. -/
noncomputable def chainRayleigh (α β : ℝ) {N : ℕ} (hN : 0 < N) :
    HFSCF.HFRayleigh (Fin N) where
  energy := fun j => HMOSPEC.chainEnergy α β j
  admissible := fun _ => True
  Eexact := HMOSPEC.chainEnergy α β (Classical.choose (exists_min_chainEnergy α β hN))
  exact_le := fun s _ =>
    Classical.choose_spec (exists_min_chainEnergy α β hN) s
  IsDeterminant := fun _ => True
  det_admissible := fun _ _ => trivial
  hf := Classical.choose (exists_min_chainEnergy α β hN)
  hf_isDet := trivial
  hf_optimal := fun s _ =>
    Classical.choose_spec (exists_min_chainEnergy α β hN) s

/-- The Hückel single-determinant Rayleigh construction has zero correlation
energy. -/
theorem chainRayleigh_correlationEnergy (α β : ℝ) {N : ℕ} (hN : 0 < N) :
    (chainRayleigh α β hN).correlationEnergy = 0 := by
  unfold HFSCF.HFRayleigh.correlationEnergy HFSCF.HFRayleigh.EHF
  dsimp [chainRayleigh]
  ring

end ChemRelation
