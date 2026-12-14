/-
  Main statements and proofs for TH-000190: Bloch Periodic-Potential
  Eigenfunctions and Band Reciprocity.

  TH-000190 主陈述与证明：Bloch 相位的加法/模一性质、平移算符代数与可逆性、
  Bloch 边界条件与平面波×原胞周期函数分解的等价性、倒易矢量平移下 Bloch
  边界条件与周期的等价性、Bloch 扇区谱的倒易不变性、扩展区能带倒易关系
  `E_n(k+G)=E_n(k)`，以及汇总主定理。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open ChemLean.Kernel

namespace BLOCH

lemma dot_add_left (u v w : Vec3) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]
  ring

lemma dot_add_right (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]
  ring

lemma blochPhase_add_left (k k' x : Vec3) :
    blochPhase (k + k') x = blochPhase k x * blochPhase k' x := by
  unfold blochPhase
  rw [dot_add_left]
  have h : ((dot k x + dot k' x : ℝ) : ℂ) = ((dot k x : ℝ) : ℂ) + ((dot k' x : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, mul_add, Complex.exp_add]

lemma blochPhase_add_right (k x y : Vec3) :
    blochPhase k (x + y) = blochPhase k x * blochPhase k y := by
  unfold blochPhase
  rw [dot_add_right]
  have h : ((dot k x + dot k y : ℝ) : ℂ) = ((dot k x : ℝ) : ℂ) + ((dot k y : ℝ) : ℂ) := by
    push_cast; ring
  rw [h, mul_add, Complex.exp_add]

lemma blochPhase_norm_one (k x : Vec3) : ‖blochPhase k x‖ = 1 := by
  unfold blochPhase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (dot k x)

lemma blochPhase_ne_zero (k x : Vec3) : blochPhase k x ≠ 0 := by
  unfold blochPhase
  exact Complex.exp_ne_zero _

namespace BravaisLattice

lemma latticeVector_zero (L : BravaisLattice) :
    L.latticeVector (fun _ => 0) = 0 := by
  funext i
  simp [latticeVector]

lemma latticeVector_add (L : BravaisLattice) (n m : Fin 3 → ℤ) :
    L.latticeVector (n + m) = L.latticeVector n + L.latticeVector m := by
  funext i
  simp [latticeVector]
  ring

lemma latticeVector_neg (L : BravaisLattice) (n : Fin 3 → ℤ) :
    L.latticeVector (-n) = -L.latticeVector n := by
  funext i
  simp [latticeVector]
  ring

lemma isLatticeVector_zero (L : BravaisLattice) : L.IsLatticeVector 0 :=
  ⟨fun _ => 0, (L.latticeVector_zero).symm⟩

lemma isLatticeVector_add (L : BravaisLattice) {R S : Vec3}
    (hR : L.IsLatticeVector R) (hS : L.IsLatticeVector S) :
    L.IsLatticeVector (R + S) := by
  obtain ⟨n, rfl⟩ := hR
  obtain ⟨m, rfl⟩ := hS
  exact ⟨n + m, (L.latticeVector_add n m).symm⟩

lemma isLatticeVector_neg (L : BravaisLattice) {R : Vec3}
    (hR : L.IsLatticeVector R) : L.IsLatticeVector (-R) := by
  obtain ⟨n, rfl⟩ := hR
  exact ⟨-n, (L.latticeVector_neg n).symm⟩

end BravaisLattice

lemma translate_add (R S : Vec3) (ψ : Wavefunction) :
    translate R (translate S ψ) = translate (R + S) ψ := by
  funext r
  simp [translate, add_assoc]

lemma translate_commute (R S : Vec3) (ψ : Wavefunction) :
    translate R (translate S ψ) = translate S (translate R ψ) := by
  rw [translate_add, translate_add]
  congr 1
  funext i
  simp [add_comm]

lemma translate_zero (ψ : Wavefunction) : translate 0 ψ = ψ := by
  funext r
  simp [translate]

lemma translate_neg_left (R : Vec3) (ψ : Wavefunction) :
    translate (-R) (translate R ψ) = ψ := by
  rw [translate_add]
  have h : -R + R = (0 : Vec3) := by
    funext i
    simp
  rw [h, translate_zero]

lemma translate_neg_right (R : Vec3) (ψ : Wavefunction) :
    translate R (translate (-R) ψ) = ψ := by
  rw [translate_add]
  have h : R + -R = (0 : Vec3) := by
    funext i
    simp
  rw [h, translate_zero]

lemma translate_bijective (R : Vec3) : Function.Bijective (translate R) := by
  constructor
  · intro ψ φ h
    have := congrArg (translate (-R)) h
    rw [translate_neg_left, translate_neg_left] at this
    exact this
  · intro ψ
    exact ⟨translate (-R) ψ, by rw [translate_neg_right]⟩

lemma translate_ne_zero {R : Vec3} {ψ : Wavefunction} (h : ψ ≠ 0) :
    translate R ψ ≠ 0 := by
  intro hz
  apply h
  have h1 := congrArg (translate (-R)) hz
  rw [translate_neg_left] at h1
  rw [h1]
  funext r
  simp [translate]

lemma cellPeriodic_mul (L : BravaisLattice) {u v : Wavefunction}
    (hu : CellPeriodic L u) (hv : CellPeriodic L v) :
    CellPeriodic L (fun r => u r * v r) := by
  intro R hR r
  simp [hu R hR r, hv R hR r]

lemma cellPeriodic_const (L : BravaisLattice) (c : ℂ) :
    CellPeriodic L (fun _ => c) := by
  intro R hR r
  rfl

theorem bloch_decomposition_iff (L : BravaisLattice) (k : Vec3) (ψ : Wavefunction) :
    BlochCondition L k ψ ↔
      ∃ u : Wavefunction, CellPeriodic L u ∧ ∀ r, ψ r = blochPhase k r * u r := by
  constructor
  · intro h
    refine ⟨fun r => (blochPhase k r)⁻¹ * ψ r, ?_, ?_⟩
    · intro R hR r
      show (blochPhase k (r + R))⁻¹ * ψ (r + R) = (blochPhase k r)⁻¹ * ψ r
      rw [blochPhase_add_right, h R hR r]
      have hr : blochPhase k r ≠ 0 := blochPhase_ne_zero k r
      have hR' : blochPhase k R ≠ 0 := blochPhase_ne_zero k R
      field_simp [hr, hR']
    · intro r
      have hr : blochPhase k r ≠ 0 := blochPhase_ne_zero k r
      field_simp [hr]
  · rintro ⟨u, hu, hψ⟩ R hR r
    rw [hψ (r + R), hψ r, blochPhase_add_right, hu R hR r]
    ring

theorem bloch_factor_unique (k : Vec3) (ψ u v : Wavefunction)
    (hψu : ∀ r, ψ r = blochPhase k r * u r)
    (hψv : ∀ r, ψ r = blochPhase k r * v r) : u = v := by
  funext r
  have h := hψu r
  rw [hψv r] at h
  exact (mul_left_cancel₀ (blochPhase_ne_zero k r) h).symm

theorem blochCondition_iff_translation_eigen (L : BravaisLattice) (k : Vec3)
    (ψ : Wavefunction) :
    BlochCondition L k ψ ↔
      ∀ R, L.IsLatticeVector R → translate R ψ = fun r => blochPhase k R * ψ r := by
  constructor
  · intro h R hR
    funext r
    exact h R hR r
  · intro h R hR r
    exact congrFun (h R hR) r

lemma blochPhase_reciprocal_on_lattice (L : BravaisLattice) (G : Vec3)
    (hG : IsReciprocal L G) (k : Vec3) (R : Vec3) (hR : L.IsLatticeVector R) :
    blochPhase (k + G) R = blochPhase k R := by
  rw [blochPhase_add_left, hG R hR, mul_one]

theorem blochCondition_reciprocal (L : BravaisLattice) (G : Vec3)
    (hG : IsReciprocal L G) (k : Vec3) (ψ : Wavefunction) :
    BlochCondition L k ψ ↔ BlochCondition L (k + G) ψ := by
  constructor
  · intro h R hR r
    rw [blochPhase_reciprocal_on_lattice L G hG k R hR]
    exact h R hR r
  · intro h R hR r
    have h' := h R hR r
    rw [blochPhase_reciprocal_on_lattice L G hG k R hR] at h'
    exact h'

lemma cellPeriodic_inv_phase (L : BravaisLattice) (G : Vec3) (hG : IsReciprocal L G) :
    CellPeriodic L (fun r => (blochPhase G r)⁻¹) := by
  intro R hR r
  show (blochPhase G (r + R))⁻¹ = (blochPhase G r)⁻¹
  rw [blochPhase_add_right, hG R hR, mul_one]

theorem bloch_decomposition_reciprocal (L : BravaisLattice) (G : Vec3)
    (hG : IsReciprocal L G) (k : Vec3) (u : Wavefunction) (hu : CellPeriodic L u) :
    CellPeriodic L (fun r => (blochPhase G r)⁻¹ * u r) ∧
      ∀ r, blochPhase k r * u r =
        blochPhase (k + G) r * ((blochPhase G r)⁻¹ * u r) := by
  constructor
  · exact cellPeriodic_mul L (cellPeriodic_inv_phase L G hG) hu
  · intro r
    rw [blochPhase_add_left]
    have hk := blochPhase_ne_zero k r
    have hG' := blochPhase_ne_zero G r
    field_simp [hk, hG']

namespace PeriodicHamiltonian

theorem hbar_pos (M : PeriodicHamiltonian) : 0 < M.hbar := by
  unfold hbar
  exact div_pos M.constants.h_pos
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)

theorem kineticCoefficient_pos (M : PeriodicHamiltonian) : 0 < M.kineticCoefficient := by
  unfold kineticCoefficient
  exact div_pos (pow_pos M.hbar_pos 2)
    (mul_pos (by norm_num : (0 : ℝ) < 2) M.mass_pos)

end PeriodicHamiltonian

theorem translate_eigenfunction (M : PeriodicHamiltonian) (R : Vec3)
    (hR : M.lattice.IsLatticeVector R) (E : ℝ) (ψ : Wavefunction)
    (hψ : IsEnergyEigenfunction M.H E ψ) :
    IsEnergyEigenfunction M.H E (translate R ψ) := by
  constructor
  · exact translate_ne_zero hψ.1
  · calc
      M.H (translate R ψ) = translate R (M.H ψ) := M.H_translation_covariant R hR ψ
      _ = fun r => (E : ℂ) * translate R ψ r := by
        funext r
        simp [translate, hψ.2]

theorem sectorSpectrum_reciprocal (M : PeriodicHamiltonian) (G : Vec3)
    (hG : IsReciprocal M.lattice G) (k : Vec3) (E : ℝ) :
    SectorSpectrum M k E ↔ SectorSpectrum M (k + G) E := by
  constructor
  · rintro ⟨ψ, hψ, hbloch⟩
    exact ⟨ψ, hψ, (blochCondition_reciprocal M.lattice G hG k ψ).mp hbloch⟩
  · rintro ⟨ψ, hψ, hbloch⟩
    exact ⟨ψ, hψ, (blochCondition_reciprocal M.lattice G hG k ψ).mpr hbloch⟩

theorem bandState_isSectorSpectrum (B : BlochBandStructure) (n : ℕ) (k : Vec3) :
    SectorSpectrum B.model k (B.energy n k) := by
  refine ⟨B.bandState n k, ⟨B.bandState_ne_zero n k, B.bandState_eigen n k⟩,
    B.bandState_bloch n k⟩

lemma strictMono_eq_of_range_eq {f g : ℕ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : f = g := by
  classical
  have hφexists : ∀ n, ∃ m, g m = f n := by
    intro n
    have hn : f n ∈ Set.range g := by
      rw [← hrange]
      exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hn
    exact ⟨m, hm⟩
  have hψexists : ∀ n, ∃ m, f m = g n := by
    intro n
    have hn : g n ∈ Set.range f := by
      rw [hrange]
      exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hn
    exact ⟨m, hm⟩
  let φ : ℕ → ℕ := fun n => Classical.choose (hφexists n)
  let ψ : ℕ → ℕ := fun n => Classical.choose (hψexists n)
  have hφ : ∀ n, g (φ n) = f n := fun n => Classical.choose_spec (hφexists n)
  have hψ : ∀ n, f (ψ n) = g n := fun n => Classical.choose_spec (hψexists n)
  have hφ_strict : StrictMono φ := by
    intro a b hab
    by_contra hnot
    have hba : φ b ≤ φ a := Nat.le_of_not_gt hnot
    have hle : g (φ b) ≤ g (φ a) := hg.monotone hba
    rw [hφ b, hφ a] at hle
    exact (not_le_of_gt (hf hab)) hle
  have hψ_strict : StrictMono ψ := by
    intro a b hab
    by_contra hnot
    have hba : ψ b ≤ ψ a := Nat.le_of_not_gt hnot
    have hle : f (ψ b) ≤ f (ψ a) := hf.monotone hba
    rw [hψ b, hψ a] at hle
    exact (not_le_of_gt (hg hab)) hle
  have hφ_ge : ∀ n, n ≤ φ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hstep : φ n < φ (n + 1) := hφ_strict (Nat.lt_succ_self n)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hstep)
  have hψ_ge : ∀ n, n ≤ ψ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        have hstep : ψ n < ψ (n + 1) := hψ_strict (Nat.lt_succ_self n)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hstep)
  have hcomp : ∀ n, φ (ψ n) = n := by
    intro n
    have hEq : g (φ (ψ n)) = g n := by
      rw [hφ (ψ n), hψ n]
    exact hg.injective hEq
  funext n
  have hψn : ψ n = n := by
    have h1 : n ≤ ψ n := hψ_ge n
    have h2 : ψ n ≤ φ (ψ n) := hφ_ge (ψ n)
    rw [hcomp n] at h2
    exact le_antisymm h2 h1
  rw [← hψ n, hψn]

theorem range_energy_eq_spectrum (B : BlochBandStructure) (k : Vec3) :
    Set.range (fun n => B.energy n k) =
      {E : ℝ | SectorSpectrum B.model k E} := by
  ext E
  constructor
  · rintro ⟨n, rfl⟩
    exact bandState_isSectorSpectrum B n k
  · intro hE
    obtain ⟨n, hn⟩ := B.energy_exhausts k E hE
    exact ⟨n, hn⟩

theorem bandEnergy_reciprocal (B : BlochBandStructure) (G : Vec3)
    (hG : IsReciprocal B.model.lattice G) (k : Vec3) (n : ℕ) :
    B.energy n (k + G) = B.energy n k := by
  have hrange : Set.range (fun m => B.energy m k) =
      Set.range (fun m => B.energy m (k + G)) := by
    rw [range_energy_eq_spectrum B k, range_energy_eq_spectrum B (k + G)]
    ext E
    exact sectorSpectrum_reciprocal B.model G hG k E
  have heq := strictMono_eq_of_range_eq (B.energy_strictMono k)
    (B.energy_strictMono (k + G)) hrange
  exact (congrFun heq n).symm

theorem wavevector_length_dimensionless :
    Dimension.wavenumber + Dimension.length = Dimension.dimensionless := by
  decide

theorem bloch_theorem_summary (L : BravaisLattice) (G : Vec3)
    (hG : IsReciprocal L G) (k : Vec3) (ψ : Wavefunction)
    (B : BlochBandStructure) (hB : B.model.lattice = L) :
    (∀ R S : Vec3, ∀ φ : Wavefunction,
      translate R (translate S φ) = translate S (translate R φ)) ∧
    (∀ R : Vec3, Function.Bijective (translate R)) ∧
    (∀ k x : Vec3, ‖blochPhase k x‖ = 1) ∧
    (BlochCondition L k ψ ↔
      ∃ u : Wavefunction, CellPeriodic L u ∧ ∀ r, ψ r = blochPhase k r * u r) ∧
    (BlochCondition L k ψ ↔ BlochCondition L (k + G) ψ) ∧
    (∀ E : ℝ, SectorSpectrum B.model k E ↔ SectorSpectrum B.model (k + G) E) ∧
    (∀ n : ℕ, B.energy n (k + G) = B.energy n k) := by
  have hG' : IsReciprocal B.model.lattice G := by simpa [hB] using hG
  refine ⟨fun R S φ => translate_commute R S φ,
    fun R => translate_bijective R,
    fun k x => blochPhase_norm_one k x,
    bloch_decomposition_iff L k ψ,
    blochCondition_reciprocal L G hG k ψ,
    fun E => sectorSpectrum_reciprocal B.model G hG' k E,
    fun n => bandEnergy_reciprocal B G hG' k n⟩

end BLOCH
