/-
  Concrete non-vacuity witnesses for TH-000190: Bloch Periodic-Potential
  Eigenfunctions and Band Reciprocity.

  TH-000190 具体非平凡见证：标准立方点阵、倒易矢量 `2π e₀`、平面波 Bloch
  函数、周期势 `V`（取值遍历非负整数）、乘法 Hamilton 算符以及完整
  `BlochBandStructure` 实例；并验证能带倒易关系与非空解析实例。
-/
import Statements

open ChemLean.Kernel

namespace BLOCH

lemma exp_two_pi_int_mul_I (n : ℤ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) = 1 := by
  rw [mul_comm]
  rw [Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (2 * Real.pi * (n : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_int_mul_two_pi n
  have hsin : Real.sin (2 * Real.pi * (n : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (n : ℝ) = (n : ℝ) * (2 * Real.pi) by ring]
    simpa using Real.sin_add_int_mul_two_pi 0 n
  rw [hcos, hsin]
  simp

def cubicBasis : Fin 3 → Vec3 :=
  fun i j => if i = j then 1 else 0

lemma cubicVolume : cellVolume cubicBasis = 1 := by
  simp [cellVolume, cubicBasis]

noncomputable def cubicLattice : BravaisLattice :=
  ⟨cubicBasis, by rw [cubicVolume]; norm_num⟩

lemma cubic_latticeVector (n : Fin 3 → ℤ) :
    cubicLattice.latticeVector n = fun i => (n i : ℝ) := by
  funext i
  fin_cases i <;> simp [BravaisLattice.latticeVector, cubicLattice, cubicBasis]

noncomputable def firstReciprocal : Vec3 :=
  fun i => if i = 0 then 2 * Real.pi else 0

lemma firstReciprocal_dot (n : Fin 3 → ℤ) :
    dot firstReciprocal (fun i => (n i : ℝ)) = 2 * Real.pi * (n 0 : ℝ) := by
  simp [dot, firstReciprocal]

lemma firstReciprocal_isReciprocal : IsReciprocal cubicLattice firstReciprocal := by
  intro R hR
  obtain ⟨n, rfl⟩ := hR
  rw [cubic_latticeVector n]
  unfold blochPhase
  rw [firstReciprocal_dot n]
  exact exp_two_pi_int_mul_I (n 0)


lemma BravaisLattice.isLatticeVector_sub (L : BravaisLattice) {R S : Vec3}
    (hR : L.IsLatticeVector R) (hS : L.IsLatticeVector S) :
    L.IsLatticeVector (R - S) := by
  have h := L.isLatticeVector_add hR (L.isLatticeVector_neg hS)
  simpa [sub_eq_add_neg] using h

lemma cubic_isLatticeVector_iff (R : Vec3) :
    cubicLattice.IsLatticeVector R ↔ ∃ k : Fin 3 → ℤ, R = fun i => (k i : ℝ) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, cubic_latticeVector k⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [cubic_latticeVector k]

noncomputable def orbitPoint (n : ℕ) : Vec3 :=
  fun i => if i = 0 then 1 / ((n : ℝ) + 2) else 0

def OnOrbit (n : ℕ) (r : Vec3) : Prop :=
  ∃ R : Vec3, cubicLattice.IsLatticeVector R ∧ r = orbitPoint n + R

lemma onOrbit_add_lattice (n : ℕ) {S : Vec3}
    (hS : cubicLattice.IsLatticeVector S) (r : Vec3) :
    OnOrbit n (r + S) ↔ OnOrbit n r := by
  constructor
  · rintro ⟨R, hR, hr⟩
    refine ⟨R - S, cubicLattice.isLatticeVector_sub hR hS, ?_⟩
    calc
      r = (r + S) - S := by abel
      _ = (orbitPoint n + R) - S := by rw [hr]
      _ = orbitPoint n + (R - S) := by abel
  · rintro ⟨R, hR, hr⟩
    refine ⟨R + S, cubicLattice.isLatticeVector_add hR hS, ?_⟩
    calc
      r + S = (orbitPoint n + R) + S := by rw [hr]
      _ = orbitPoint n + (R + S) := by abel

lemma orbitPoint_coord_zero (n : ℕ) :
    (orbitPoint n) 0 = 1 / ((n : ℝ) + 2) := by
  simp [orbitPoint]

lemma orbitPoint_pos (n : ℕ) : 0 < (orbitPoint n) 0 := by
  rw [orbitPoint_coord_zero]
  positivity

lemma orbitPoint_le_half (n : ℕ) : (orbitPoint n) 0 ≤ 1 / 2 := by
  rw [orbitPoint_coord_zero]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith)

lemma onOrbit_unique (n m : ℕ) (r : Vec3) (hn : OnOrbit n r) (hm : OnOrbit m r) :
    n = m := by
  obtain ⟨R, hR, hr⟩ := hn
  obtain ⟨S, hS, hs⟩ := hm
  obtain ⟨k, hk⟩ := (cubic_isLatticeVector_iff R).mp hR
  obtain ⟨l, hl⟩ := (cubic_isLatticeVector_iff S).mp hS
  have hcoord : (orbitPoint n) 0 + R 0 = (orbitPoint m) 0 + S 0 := by
    have hEq : orbitPoint n + R = orbitPoint m + S := by
      rw [← hr, ← hs]
    exact congrFun hEq 0
  rw [orbitPoint_coord_zero, orbitPoint_coord_zero, hk, hl] at hcoord
  simp only at hcoord
  by_contra hnm
  have ha_pos_n := orbitPoint_pos n
  have ha_pos_m := orbitPoint_pos m
  have ha_le_n := orbitPoint_le_half n
  have ha_le_m := orbitPoint_le_half m
  rw [orbitPoint_coord_zero] at ha_pos_n ha_pos_m
  rw [orbitPoint_coord_zero] at ha_le_n ha_le_m
  set an : ℝ := 1 / ((n : ℝ) + 2)
  set am : ℝ := 1 / ((m : ℝ) + 2)
  have hz_eq : an - am = ((l 0 - k 0 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hbound1 : -1 < an - am := by linarith
  have hbound2 : an - am < 1 := by linarith
  have hz_lt : |(l 0 - k 0 : ℤ)| < 1 := by
    have hcast : ((|(l 0 - k 0 : ℤ)| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_one]
      rw [← hz_eq]
      exact abs_lt.mpr ⟨by simpa using hbound1, by simpa using hbound2⟩
    exact_mod_cast hcast
  have hz_ne : (l 0 - k 0 : ℤ) ≠ 0 := by
    intro h0
    apply hnm
    have hdiff : an - am = 0 := by
      rw [hz_eq, h0]
      simp
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hsum : (n : ℝ) + 2 = (m : ℝ) + 2 := by
      dsimp [an, am] at hdiff
      field_simp [hn2, hm2] at hdiff
      linarith
    exact_mod_cast (by linarith : (n : ℝ) = (m : ℝ))
  have hz0 : (l 0 - k 0 : ℤ) = 0 := by
    have habs := abs_lt.mp hz_lt
    have hlt : (l 0 - k 0 : ℤ) < 1 := by exact_mod_cast habs.2
    have hgt : -1 < (l 0 - k 0 : ℤ) := by exact_mod_cast habs.1
    omega
  exact hz_ne hz0

noncomputable def periodicPotentialValue (r : Vec3) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, OnOrbit n r then ((Classical.choose h : ℕ) : ℝ) else 0

lemma periodicPotentialValue_eq_of_onOrbit {n : ℕ} {r : Vec3} (h : OnOrbit n r) :
    periodicPotentialValue r = (n : ℝ) := by
  have hx : ∃ m : ℕ, OnOrbit m r := ⟨n, h⟩
  unfold periodicPotentialValue
  rw [dif_pos hx]
  have hspec : OnOrbit (Classical.choose hx) r := Classical.choose_spec hx
  have huniq : Classical.choose hx = n := onOrbit_unique _ _ r hspec h
  rw [huniq]

lemma periodicPotentialValue_periodic :
    ∀ S, cubicLattice.IsLatticeVector S → ∀ r,
      periodicPotentialValue (r + S) = periodicPotentialValue r := by
  intro S hS r
  by_cases h : ∃ n : ℕ, OnOrbit n r
  · have h' : ∃ n : ℕ, OnOrbit n (r + S) := by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, (onOrbit_add_lattice n hS r).mpr hn⟩
    unfold periodicPotentialValue
    rw [dif_pos h', dif_pos h]
    have hspec : OnOrbit (Classical.choose h) r := Classical.choose_spec h
    have hspec' : OnOrbit (Classical.choose h') (r + S) := Classical.choose_spec h'
    have hspec'r : OnOrbit (Classical.choose h') r :=
      (onOrbit_add_lattice _ hS r).mp hspec'
    have huniq : Classical.choose h' = Classical.choose h :=
      onOrbit_unique _ _ r hspec'r hspec
    rw [huniq]
  · have h' : ¬ ∃ n : ℕ, OnOrbit n (r + S) := by
      intro hx
      apply h
      obtain ⟨n, hn⟩ := hx
      exact ⟨n, (onOrbit_add_lattice n hS r).mp hn⟩
    unfold periodicPotentialValue
    rw [dif_neg h', dif_neg h]

lemma periodicPotentialValue_mem_nat (r : Vec3) :
    ∃ n : ℕ, periodicPotentialValue r = (n : ℝ) := by
  by_cases h : ∃ n : ℕ, OnOrbit n r
  · refine ⟨Classical.choose h, ?_⟩
    unfold periodicPotentialValue
    rw [dif_pos h]
  · refine ⟨0, ?_⟩
    unfold periodicPotentialValue
    rw [dif_neg h]
    simp


noncomputable def orbitState (n : ℕ) (k : Vec3) (r : Vec3) : ℂ := by
  classical
  exact if h : ∃ R : Vec3, cubicLattice.IsLatticeVector R ∧ r = orbitPoint n + R then
    blochPhase k (Classical.choose h)
  else 0

lemma orbitState_eq_of_exists {n : ℕ} {k : Vec3} {r : Vec3}
    (h : ∃ R : Vec3, cubicLattice.IsLatticeVector R ∧ r = orbitPoint n + R) :
    orbitState n k r = blochPhase k (Classical.choose h) := by
  classical
  unfold orbitState
  rw [dif_pos h]

lemma orbitState_eq_zero_of_not {n : ℕ} {k : Vec3} {r : Vec3}
    (h : ¬ OnOrbit n r) : orbitState n k r = 0 := by
  classical
  unfold orbitState
  rw [dif_neg]
  intro hx
  exact h hx

lemma orbitState_onOrbit {n : ℕ} {k : Vec3} {r : Vec3}
    (h : orbitState n k r ≠ 0) : OnOrbit n r := by
  by_contra hnot
  exact h (orbitState_eq_zero_of_not hnot)

lemma orbitState_eq_phase_of_witness {n : ℕ} {k : Vec3} {r R : Vec3}
    (hR : cubicLattice.IsLatticeVector R) (hr : r = orbitPoint n + R) :
    orbitState n k r = blochPhase k R := by
  classical
  have h : ∃ S : Vec3, cubicLattice.IsLatticeVector S ∧ r = orbitPoint n + S :=
    ⟨R, hR, hr⟩
  have hchoose : Classical.choose h = R := by
    have hs := Classical.choose_spec h
    have heq : orbitPoint n + Classical.choose h = orbitPoint n + R := by
      calc
        orbitPoint n + Classical.choose h = r := hs.2.symm
        _ = orbitPoint n + R := hr
    exact add_left_cancel heq
  have hv : orbitState n k r = blochPhase k (Classical.choose h) := by
    classical
    unfold orbitState
    rw [dif_pos h]
  rw [hv, hchoose]

lemma orbitState_bloch (n : ℕ) (k : Vec3) :
    BlochCondition cubicLattice k (orbitState n k) := by
  intro S hS r
  by_cases h : OnOrbit n r
  · obtain ⟨R0, hR0, hr0⟩ := h
    have hval_r : orbitState n k r = blochPhase k R0 :=
      orbitState_eq_phase_of_witness hR0 hr0
    have hRS : cubicLattice.IsLatticeVector (R0 + S) :=
      cubicLattice.isLatticeVector_add hR0 hS
    have hval_shift : orbitState n k (r + S) = blochPhase k (R0 + S) := by
      refine orbitState_eq_phase_of_witness hRS ?_
      calc
        r + S = (orbitPoint n + R0) + S := by rw [hr0]
        _ = orbitPoint n + (R0 + S) := by abel
    rw [hval_shift, hval_r, blochPhase_add_right]
    ring
  · have h' : ¬ OnOrbit n (r + S) := by
      intro hx
      exact h ((onOrbit_add_lattice n hS r).mp hx)
    rw [orbitState_eq_zero_of_not h', orbitState_eq_zero_of_not h]
    simp

lemma orbitState_ne_zero (n : ℕ) (k : Vec3) : orbitState n k ≠ 0 := by
  intro hzero
  have hval : orbitState n k (orbitPoint n) = 0 := congrFun hzero (orbitPoint n)
  have hR0 : cubicLattice.IsLatticeVector (0 : Vec3) := cubicLattice.isLatticeVector_zero
  have h0 : orbitPoint n = orbitPoint n + (0 : Vec3) := by
    funext i
    simp
  have hv : orbitState n k (orbitPoint n) = blochPhase k (0 : Vec3) :=
    orbitState_eq_phase_of_witness hR0 h0
  rw [hv] at hval
  exact blochPhase_ne_zero k (0 : Vec3) hval

lemma periodicPotentialValue_mul_orbitState (n : ℕ) (k : Vec3) :
    (fun r => (periodicPotentialValue r : ℂ) * orbitState n k r) =
      fun r => (n : ℂ) * orbitState n k r := by
  funext r
  by_cases hzero : orbitState n k r = 0
  · simp [hzero]
  · have hon : OnOrbit n r := orbitState_onOrbit hzero
    rw [periodicPotentialValue_eq_of_onOrbit hon]
    push_cast
    ring

noncomputable def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

noncomputable def witnessHamiltonianOp : Wavefunction → Wavefunction :=
  fun ψ r => (periodicPotentialValue r : ℂ) * ψ r

noncomputable def witnessPeriodicHamiltonian : PeriodicHamiltonian where
  lattice := cubicLattice
  constants := witnessConstants
  mass := 1
  mass_pos := by norm_num
  potential := periodicPotentialValue
  potential_periodic := by
    intro S hS r
    exact periodicPotentialValue_periodic S hS r
  H := witnessHamiltonianOp
  H_translation_covariant := by
    intro S hS ψ
    funext r
    simp [witnessHamiltonianOp, translate, periodicPotentialValue_periodic S hS r]

noncomputable def witnessBandStructure : BlochBandStructure where
  model := witnessPeriodicHamiltonian
  energy := fun n _ => (n : ℝ)
  bandState := fun n k => orbitState n k
  bandState_ne_zero := orbitState_ne_zero
  bandState_bloch := orbitState_bloch
  bandState_eigen := by
    intro n k
    exact periodicPotentialValue_mul_orbitState n k
  energy_strictMono := by
    intro k a b hab
    change (a : ℝ) < (b : ℝ)
    exact_mod_cast hab
  energy_exhausts := by
    intro k E hE
    obtain ⟨ψ, hψ, hbloch⟩ := hE
    have hne : ∃ r, ψ r ≠ 0 := by
      by_contra h
      push_neg at h
      apply hψ.1
      funext r
      exact h r
    obtain ⟨r0, hr0⟩ := hne
    have hEq := congrFun hψ.2 r0
    change (periodicPotentialValue r0 : ℂ) * ψ r0 = (E : ℂ) * ψ r0 at hEq
    have hc : (periodicPotentialValue r0 : ℂ) = (E : ℂ) :=
      mul_right_cancel₀ hr0 hEq
    have hVE : periodicPotentialValue r0 = E := by
      exact_mod_cast hc
    obtain ⟨n, hn⟩ := periodicPotentialValue_mem_nat r0
    exact ⟨n, hn.symm.trans hVE⟩


noncomputable def planeWave (k : Vec3) : Wavefunction := fun r => blochPhase k r

theorem planeWave_bloch (L : BravaisLattice) (k : Vec3) :
    BlochCondition L k (planeWave k) := by
  intro R hR r
  unfold planeWave
  rw [blochPhase_add_right]
  ring

theorem witness_planeWave_decomposition (k : Vec3) :
    ∃ u : Wavefunction, CellPeriodic cubicLattice u ∧
      ∀ r, planeWave k r = blochPhase k r * u r :=
  (bloch_decomposition_iff cubicLattice k (planeWave k)).mp
    (planeWave_bloch cubicLattice k)

theorem witness_translation_commute (R S : Vec3) :
    translate R (translate S (planeWave 0)) =
      translate S (translate R (planeWave 0)) :=
  translate_commute R S (planeWave 0)

theorem witness_bandEnergy_reciprocal (k : Vec3) (n : ℕ) :
    witnessBandStructure.energy n (k + firstReciprocal) =
      witnessBandStructure.energy n k :=
  bandEnergy_reciprocal witnessBandStructure firstReciprocal
    firstReciprocal_isReciprocal k n

theorem witness_energy_values (k : Vec3) :
    witnessBandStructure.energy 0 k = 0 ∧
    witnessBandStructure.energy 1 k = 1 ∧
    witnessBandStructure.energy 2 k = 2 := by
  simp [witnessBandStructure]

theorem witness_sectorSpectrum (k : Vec3) (n : ℕ) :
    SectorSpectrum witnessBandStructure.model k (witnessBandStructure.energy n k) :=
  bandState_isSectorSpectrum witnessBandStructure n k

theorem witness_hbar_pos : 0 < witnessPeriodicHamiltonian.hbar :=
  PeriodicHamiltonian.hbar_pos witnessPeriodicHamiltonian

theorem witness_kineticCoefficient_pos :
    0 < witnessPeriodicHamiltonian.kineticCoefficient :=
  PeriodicHamiltonian.kineticCoefficient_pos witnessPeriodicHamiltonian

theorem witness_dimension_consistency :
    Dimension.wavenumber + Dimension.length = Dimension.dimensionless :=
  wavevector_length_dimensionless

end BLOCH
