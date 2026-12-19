import Definitions

/-!
# Proof core for the relation between TH-000209 and TH-000221

The proofs below are the working lemmas behind `ChemRelation.Result` and its
witnesses.  They combine the accepted left declarations (`FOCK.cre_exchange_sign`,
`FOCK.cre_occupied_vanish`, `FOCK.vacuum_normalized`, `FOCK.witness_cre_order_plus`,
`FOCK.witness_cre_order_minus`) with the accepted right declarations
(`EXF.exact_factorization_at`, `EXF.exact_factorization`,
`EXF.factorization_unique_up_to_phase`, `EXF.exists_normalized_factorization_iff`,
`EXF.phaseFactor_pi_mul`, `EXF.unit_eq_phaseFactor`) through the symbol map
`ChemRelation.ofFock`.
-/

noncomputable section

namespace ChemRelation

open WithLp

/-! ### The symbol map `ofFock` -/

theorem ofFock_apply {K : ℕ} (f : FOCK.Fock K) (n : FOCK.Occ K) :
    ofFock f n = (f n : ℂ) := rfl

theorem ofFock_zero {K : ℕ} : ofFock (0 : FOCK.Fock K) = 0 := by
  ext n
  simp [ofFock]

theorem ofFock_neg {K : ℕ} (f : FOCK.Fock K) : ofFock (-f) = - ofFock f := by
  ext n
  simp [ofFock]

theorem ofFock_injective {K : ℕ} : Function.Injective (@ofFock K) := by
  intro f g h
  funext n
  have hn := congrArg (fun x => x n) h
  simpa [ofFock] using hn

/-! ### The right marginal density in left coordinates -/

/-- The right theory's marginal density of a mapped left state is exactly the
coordinate `ℓ²` form used by the left normalization statement
`FOCK.vacuum_normalized`.  This discharges the `ℓ²` part of the bridge. -/
theorem marginalDensity_ofFock {K : ℕ} (f : FOCK.Fock K) :
    EXF.marginalDensity (ofFock f) = ∑ n : FOCK.Occ K, f n * f n := by
  unfold EXF.marginalDensity
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : FOCK.Occ K => ℂ)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [ofFock, sq]

/-- The left vacuum is a normalized electronic state: its nuclear marginal
density is `1`. -/
theorem marginalDensity_vacuum (K : ℕ) :
    EXF.marginalDensity (ofFock (FOCK.vacuumVec K)) = 1 := by
  rw [marginalDensity_ofFock, FOCK.vacuum_normalized]

/-- Every left occupation basis state has nuclear marginal density `1`. -/
theorem marginalDensity_fockBasis {K : ℕ} (n : FOCK.Occ K) :
    EXF.marginalDensity (ofFock (FOCK.fockBasis n)) = 1 := by
  rw [marginalDensity_ofFock]
  simp only [FOCK.fockBasis]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [hm]
  · intro h
    exact absurd (Finset.mem_univ n) h

/-! ### The bridge premise -/

theorem bridgePremise_iff {K : ℕ} (f : FOCK.Fock K) :
    bridgePremise f ↔ f ≠ 0 := by
  constructor
  · intro h hf
    exact h (by rw [hf, ofFock_zero])
  · intro hf h0
    exact hf (ofFock_injective (h0.trans ofFock_zero.symm))

theorem bridgePremise_fockBasis {K : ℕ} (n : FOCK.Occ K) :
    bridgePremise (FOCK.fockBasis n) := by
  intro h0
  have hm : EXF.marginalDensity (ofFock (FOCK.fockBasis n)) = 0 := by
    rw [h0]
    simp [EXF.marginalDensity]
  rw [marginalDensity_fockBasis] at hm
  exact one_ne_zero hm

theorem bridgePremise_vacuum (K : ℕ) : bridgePremise (FOCK.vacuumVec K) := by
  intro h0
  have hm : EXF.marginalDensity (ofFock (FOCK.vacuumVec K)) = 0 := by
    rw [h0]
    simp [EXF.marginalDensity]
  rw [marginalDensity_vacuum] at hm
  exact one_ne_zero hm

/-! ### The fermionic exchange sign is the right half-period phase -/

theorem cre_exchange_apply {K : ℕ} (i j : Fin K) (g : FOCK.Fock K) :
    FOCK.cre i (FOCK.cre j g) = - (FOCK.cre j (FOCK.cre i g)) := by
  have h := congrArg (fun L => L g) (FOCK.cre_exchange_sign i j)
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply] at h
  exact h

/-- Exchanging two creation operators on the mapped state is multiplication by
the right theory's phase factor at the half period `θ = π ħ`, which equals `-1`
by `EXF.phaseFactor_pi_mul`. -/
theorem exchange_sign_phase {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0) (i j : Fin K)
    (g : FOCK.Fock K) :
    ofFock (FOCK.cre i (FOCK.cre j g)) =
      EXF.phaseFactor hb (Real.pi * hb) • ofFock (FOCK.cre j (FOCK.cre i g)) := by
  rw [cre_exchange_apply, ofFock_neg, EXF.phaseFactor_pi_mul hb hhb, neg_one_smul]

/-- The exchange sign is invisible to the right theory's marginal density. -/
theorem marginalDensity_exchange {K : ℕ} (i j : Fin K) (g : FOCK.Fock K) :
    EXF.marginalDensity (ofFock (FOCK.cre i (FOCK.cre j g))) =
      EXF.marginalDensity (ofFock (FOCK.cre j (FOCK.cre i g))) := by
  rw [cre_exchange_apply, ofFock_neg]
  simp [EXF.marginalDensity]

/-! ### Pauli exclusion produces nodal configurations -/

theorem cre_occupied_nodal {K : ℕ} (i : Fin K) (n : FOCK.Occ K) (h : n i = true) :
    ofFock (FOCK.cre i (FOCK.fockBasis n)) = 0 := by
  rw [FOCK.cre_occupied_vanish i n h, ofFock_zero]

/-- A state annihilated by the left algebra is a nodal configuration of the
right theory: it has no factorization with a normalized conditional
amplitude. -/
theorem cre_occupied_no_normalized_factorization {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0)
    (i : Fin K) (n : FOCK.Occ K) (h : n i = true) :
    ¬ ∃ (χ : ℂ) (Φ : FockC K), χ ≠ 0 ∧
        ofFock (FOCK.cre i (FOCK.fockBasis n)) = χ • Φ ∧ ‖Φ‖ = 1 := by
  rw [cre_occupied_nodal i n h]
  intro hfac
  have hne : ¬ EXF.marginalDensity (0 : FockC K) ≠ 0 := by
    simp [EXF.marginalDensity]
  exact hne ((EXF.exists_normalized_factorization_iff hb hhb (0 : FockC K)).mp hfac)

/-! ### Exact factorization and gauge uniqueness on left states -/

theorem gauge_unique_of_bridge {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0)
    (f : FOCK.Fock K) (hBridge : bridgePremise f) (S : ℝ)
    (χ' : ℂ) (Φ' : FockC K) (_hχ' : χ' ≠ 0)
    (hprod : ofFock f = χ' • Φ') (hnorm : ‖Φ'‖ = 1) :
    ∃ θ : ℝ, χ' = EXF.phaseFactor hb θ * EXF.nuclearAmplitude hb S (ofFock f) ∧
      Φ' = EXF.phaseFactor hb (-θ) •
        EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f) := by
  have hfac := EXF.exact_factorization_at hb hhb (ofFock f) hBridge S
  exact EXF.factorization_unique_up_to_phase hb hhb hfac.1 hprod hfac.2.1 hnorm hBridge

/-- The whole left occupation basis, read as an indexed family of electronic
states, satisfies the right theory's family-level exact factorization. -/
theorem family_core {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0) (S : FOCK.Occ K → ℝ) :
    (∀ n, basisFamily K n =
        EXF.chi hb S (basisFamily K) n • EXF.phi hb S (basisFamily K) n) ∧
    (∀ n, ‖EXF.phi hb S (basisFamily K) n‖ = 1) ∧
    (∀ n, ‖EXF.chi hb S (basisFamily K) n‖ ^ 2 = EXF.marginalDensity (basisFamily K n)) :=
  EXF.exact_factorization hb hhb (basisFamily K) (fun n => bridgePremise_fockBasis n) S

/-! ### Compatibility boundary lemmas -/

/-- The fermionic sign action `Φ ↦ -Φ` with unchanged `χ` is **not** a gauge
transformation of the right theory: a gauge transformation with `u = -1` would
also send `χ` to `-χ`. -/
theorem sign_not_gauge {K : ℕ} (hb : ℝ) (f : FOCK.Fock K)
    (hBridge : bridgePremise f) (S : ℝ) :
    ¬ ∃ u : ℂ, ‖u‖ = 1 ∧
        EXF.nuclearAmplitude hb S (ofFock f) =
          u⁻¹ * EXF.nuclearAmplitude hb S (ofFock f) ∧
        - EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f) =
          u • EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f) := by
  rintro ⟨u, hu, hχ, hΦ⟩
  set χ := EXF.nuclearAmplitude hb S (ofFock f)
  set Φ := EXF.conditionalAmplitude χ (ofFock f)
  have hχ0 : χ ≠ 0 := EXF.nuclearAmplitude_ne_zero hb S (ofFock f) hBridge
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu
    exact zero_ne_one hu
  have hmul : u * χ = χ := by
    calc
      u * χ = u * (u⁻¹ * χ) := by rw [← hχ]
      _ = (u * u⁻¹) * χ := by rw [← mul_assoc]
      _ = χ := by rw [mul_inv_cancel₀ hu0, one_mul]
  have hu1 : u = 1 := mul_right_cancel₀ hχ0 (by rw [hmul, one_mul])
  have hΦ0 : Φ = 0 := by
    have hsum : Φ + Φ = 0 := by
      calc
        Φ + Φ = -Φ + Φ := by rw [hΦ, hu1, one_smul]
        _ = 0 := by simp
    have h2 : (2 : ℂ) • Φ = 0 := by
      calc
        (2 : ℂ) • Φ = Φ + Φ := by rw [two_smul]
        _ = 0 := hsum
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm : ‖Φ‖ = 1 := EXF.conditionalAmplitude_norm hb S (ofFock f) hBridge
  rw [hΦ0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The right theory's gauge group strictly contains the fermionic sign group
`{1, -1}`: there is a unit phase different from both signs. -/
theorem gauge_group_strictly_larger (hb : ℝ) (hhb : hb ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ≠ 1 ∧ u ≠ -1 ∧ ∃ θ : ℝ, u = EXF.phaseFactor hb θ := by
  refine ⟨Complex.I, Complex.norm_I, ?_, ?_,
    EXF.unit_eq_phaseFactor hb hhb Complex.I Complex.norm_I⟩
  · intro h
    have h2 := congrArg (fun z : ℂ => z ^ 2) h
    norm_num [Complex.I_sq] at h2
  · intro h
    have h2 := congrArg (fun z : ℂ => z ^ 2) h
    norm_num [Complex.I_sq] at h2

/-! ### Main bundle core -/

theorem result_core {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0)
    (f : FOCK.Fock K) (hBridge : bridgePremise f) (S : ℝ) :
    (let Ψ := ofFock f
     let χ := EXF.nuclearAmplitude hb S Ψ
     let Φ := EXF.conditionalAmplitude χ Ψ
     Ψ = χ • Φ ∧ ‖Φ‖ = 1 ∧ ‖χ‖ ^ 2 = EXF.marginalDensity Ψ) ∧
    EXF.marginalDensity (ofFock f) = ∑ n : FOCK.Occ K, f n * f n ∧
    (∀ (χ' : ℂ) (Φ' : FockC K), χ' ≠ 0 → ofFock f = χ' • Φ' → ‖Φ'‖ = 1 →
        ∃ θ : ℝ, χ' = EXF.phaseFactor hb θ * EXF.nuclearAmplitude hb S (ofFock f) ∧
          Φ' = EXF.phaseFactor hb (-θ) •
            EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f)) ∧
    (∀ (i j : Fin K) (g : FOCK.Fock K),
        ofFock (FOCK.cre i (FOCK.cre j g)) =
          EXF.phaseFactor hb (Real.pi * hb) • ofFock (FOCK.cre j (FOCK.cre i g)) ∧
        EXF.marginalDensity (ofFock (FOCK.cre i (FOCK.cre j g))) =
          EXF.marginalDensity (ofFock (FOCK.cre j (FOCK.cre i g)))) ∧
    (∀ (i : Fin K) (n : FOCK.Occ K), n i = true →
        ofFock (FOCK.cre i (FOCK.fockBasis n)) = 0 ∧
        ¬ ∃ (χ' : ℂ) (Φ' : FockC K), χ' ≠ 0 ∧
            ofFock (FOCK.cre i (FOCK.fockBasis n)) = χ' • Φ' ∧ ‖Φ'‖ = 1) := by
  refine ⟨EXF.exact_factorization_at hb hhb (ofFock f) hBridge S,
    marginalDensity_ofFock f, ?_, ?_, ?_⟩
  · intro χ' Φ' hχ' hprod hnorm
    exact gauge_unique_of_bridge hb hhb f hBridge S χ' Φ' hχ' hprod hnorm
  · intro i j g
    exact ⟨exchange_sign_phase hb hhb i j g, marginalDensity_exchange i j g⟩
  · intro i n hn
    exact ⟨cre_occupied_nodal i n hn,
      cre_occupied_no_normalized_factorization hb hhb i n hn⟩

/-! ### Concrete two-mode witness -/

theorem witness_bridge : bridgePremise (FOCK.fockBasis FOCK.occFull2) :=
  bridgePremise_fockBasis FOCK.occFull2

theorem witnessResult_core :
    (let Ψ := ofFock (FOCK.fockBasis FOCK.occFull2)
     let χ := EXF.nuclearAmplitude (EXF.hbar EXF.witnessConstants) 0 Ψ
     let Φ := EXF.conditionalAmplitude χ Ψ
     Ψ = χ • Φ ∧ ‖Φ‖ = 1 ∧ ‖χ‖ ^ 2 = EXF.marginalDensity Ψ) ∧
    EXF.marginalDensity (ofFock (FOCK.fockBasis FOCK.occFull2)) = 1 ∧
    ofFock (FOCK.cre 0 (FOCK.cre 1 (FOCK.vacuumVec 2))) =
      ofFock (FOCK.fockBasis FOCK.occFull2) ∧
    ofFock (FOCK.cre 1 (FOCK.cre 0 (FOCK.vacuumVec 2))) =
      EXF.phaseFactor (EXF.hbar EXF.witnessConstants)
        (Real.pi * EXF.hbar EXF.witnessConstants) •
        ofFock (FOCK.fockBasis FOCK.occFull2) := by
  refine ⟨EXF.exact_factorization_at (EXF.hbar EXF.witnessConstants)
      (EXF.hbar_ne_zero EXF.witnessConstants)
      (ofFock (FOCK.fockBasis FOCK.occFull2)) witness_bridge 0,
    marginalDensity_fockBasis FOCK.occFull2, ?_, ?_⟩
  · rw [FOCK.witness_cre_order_plus]
  · rw [FOCK.witness_cre_order_minus, ofFock_neg,
      EXF.phaseFactor_pi_mul (EXF.hbar EXF.witnessConstants)
        (EXF.hbar_ne_zero EXF.witnessConstants), neg_one_smul]

end ChemRelation
