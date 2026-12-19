/-
  Main declaration for the relation between TH-000071 (EDEN: Electron Density
  and the Electrostatic (Feynman) Theorem) and TH-000209 (FOCK: Fermionic
  Second Quantization and Fock Algebra).

  The proved relation is a **conditional composition**
  (`conditionalComposition`) inside the explicit candidate space

  * a finite number `K` of ordered fermionic modes and an occupation pattern
    `n : FOCK.Occ K` with `m + 1` occupied modes;
  * a sigma-finite one-particle measure `μ` on a measurable space `X` and an
    explicit orbital realization `B : OrbitalBridge K X μ` of the modes;
  * the bridge map sending `|n⟩` to the normalized Slater determinant of the
    occupied orbitals (`ChemRelation.slaterWave`).

  Under this bridge, the main declaration `ChemRelation.Result` proves:

  1. the left electron density of the normalized Slater determinant is the sum
     of the squared moduli of the occupied orbitals;
  2. its integral is exactly the right-hand occupation count `occCount n`;
  3. the right total-number operator has the same eigenvalue `occCount n` on
     the occupation state `|n⟩`;
  4. the accepted left-hand density mass theorem gives the same value
     `m + 1 = occCount n`;
  5. the normalized Slater determinant has unit `L²` norm;
  6. the right per-mode occupation operators have the expected `0/1`
     eigenvalues.

  This is not a claim that the two full theories are equivalent, nor that a
  general Fock superposition is a Slater determinant.  It is a proved
  composition of the left Slater-determinant density theorem with the right
  finite-mode occupation-number algebra on the common Slater-determinant
  sector.  The exchange-sign/CAR structure is used through the right-hand
  number operators and its `0/1` eigenvalues; a direct alignment of the
  Jordan–Wigner sign with the determinant phase is not part of this result.

  本文件给出 TH-000071（EDEN）与 TH-000209（FOCK）关系的主声明。证明的关系是
  显式候选空间内的**条件组合**：有限有序模式、占据模式 `n`（占据数为 `m+1`）、
  σ-有限单粒子测度 `μ`、显式轨道实现桥 `B : OrbitalBridge K X μ`，以及把
  `|n⟩` 送到占据轨道归一化 Slater 行列式的桥。主声明证明（1）左侧电子密度
  等于被占轨道模平方之和；（2）其全积分等于右侧占据数；（3）右侧总粒子数
  算符在同一占据态上的本征值同为占据数；（4）左侧已接受的密度质量定理给出
  同一数值 `m+1`；（5）归一化 Slater 行列式具有单位 `L²` 范数；（6）右侧
  逐模式占据算符具有预期的 `0/1` 本征值。本结果不是两个完整理论的等价，也
  不声称一般 Fock 叠加是 Slater 行列式；它是左侧 Slater 行列式密度定理与
  右侧有限模式占据数代数在共同 Slater 行列式扇区上的已证组合。交换符号/
  CAR 结构通过右侧粒子数算符及其 `0/1` 本征值进入证明；本结果不直接对齐
  Jordan–Wigner 符号与行列式相位。
-/
import Proofs

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ChemRelation

/-- **Primary theorem.**  Conditional composition of the Slater-determinant
    density theorem (TH-000071) with the finite-mode occupation-number algebra
    (TH-000209) under an explicit orbital-realization bridge.

    主定理：在显式轨道实现桥下，TH-000071 的 Slater 行列式密度定理与
    TH-000209 的有限模式占据数代数的条件组合。 -/
theorem Result :
    (∀ {K : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
      (B : OrbitalBridge K X μ) {m : ℕ} (n : FOCK.Occ K)
      (h : occCount n = m + 1),
      (∀ x : X, EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
          (slaterWave B.orbital n h) x =
          ∑ j : Fin (m + 1),
            Complex.normSq (selectedOrbital B.orbital n h j x)) ∧
      (∫ x, EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
          (slaterWave B.orbital n h) x ∂μ = (occCount n : ℝ)) ∧
      (FOCK.totalNum (FOCK.fockBasis n) =
        (occCount n : ℝ) • FOCK.fockBasis n) ∧
      (∫ x, EDEN.electronDensity (m + 1) (Measure.pi (fun _ : Fin m => μ))
          (slaterWave B.orbital n h) x ∂μ = ((m + 1 : ℕ) : ℝ)) ∧
      (∫ z : X × (Fin m → X), ‖slaterWave B.orbital n h z‖ ^ 2
          ∂(μ.prod (Measure.pi (fun _ : Fin m => μ))) = 1) ∧
      (∀ i : Fin K, FOCK.numOp i (FOCK.fockBasis n) =
          (if n i = true then (1 : ℝ) else 0) • FOCK.fockBasis n)) := by
  intro K X _ μ _ B m n h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact density_eq_sum_occupied B n h x
  · exact integral_density_eq_occCount B n h
  · exact totalNum_eq_occCountBasis n
  · exact electronDensity_mass_slater B n h
  · exact slaterWave_norm_eq_one B n h
  · intro i
    exact FOCK.numOp_basis i n

namespace Witness

/-- The concrete two-site, two-mode orbital realization: mode `0` is the
    indicator of `false` and mode `1` is the indicator of `true` on `Bool`
    equipped with counting measure.

    具体的二点二模式轨道实现：模式 `0` 是 `false` 的指示函数，模式 `1` 是
    `true` 的指示函数，底空间 `Bool` 取计数测度。 -/
def witnessOrbital (i : Fin 2) (x : Bool) : ℂ :=
  if (i = 0 ∧ x = false) ∨ (i = 1 ∧ x = true) then 1 else 0

/-- The concrete bridge `OrbitalBridge 2 Bool Measure.count`. -/
def witnessBridge : OrbitalBridge 2 Bool Measure.count where
  orbital := witnessOrbital
  measurable := by
    intro i
    exact measurable_of_finite _
  integrable_overlap := by
    intro i j
    exact Integrable.of_finite
  orthonormal := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [witnessOrbital]

/-- The fully occupied two-mode pattern has occupation count two. -/
lemma witness_h : occCount FOCK.occFull2 = 1 + 1 := by
  decide

/-- A nonempty concrete witness combining the left density mass with the right
    occupation algebra: on the two-site, two-mode fully occupied state the left
    electron density integrates to `2`, the normalized Slater state has unit
    norm, the right total-number eigenvalue is `2`, the right creation order
    carries the expected exchange signs, and Pauli exclusion is expressed by
    `cre 0 (fockBasis occOne0) = 0`.

    非空具体见证：在二点二模式全占态上，左侧电子密度积分为 `2`，归一化
    Slater 态具有单位范数，右侧总粒子数本征值为 `2`，右侧产生算符次序给出
    预期交换符号，且 `cre 0 (fockBasis occOne0) = 0` 表达 Pauli 不相容原理。 -/
theorem witness_Result :
    occCount FOCK.occFull2 = 2 ∧
    (∫ x : Bool, EDEN.electronDensity 2
        (Measure.pi (fun _ : Fin 1 => Measure.count))
        (slaterWave witnessBridge.orbital FOCK.occFull2 witness_h) x
        ∂Measure.count) = 2 ∧
    (∫ z : Bool × (Fin 1 → Bool),
        ‖slaterWave witnessBridge.orbital FOCK.occFull2 witness_h z‖ ^ 2
        ∂(Measure.count.prod (Measure.pi (fun _ : Fin 1 => Measure.count)))) = 1 ∧
    FOCK.totalNum (FOCK.fockBasis FOCK.occFull2) =
      (2 : ℝ) • FOCK.fockBasis FOCK.occFull2 ∧
    FOCK.cre 0 (FOCK.cre 1 (FOCK.vacuumVec 2)) =
      FOCK.fockBasis FOCK.occFull2 ∧
    FOCK.cre 1 (FOCK.cre 0 (FOCK.vacuumVec 2)) =
      - FOCK.fockBasis FOCK.occFull2 ∧
    FOCK.cre 0 (FOCK.fockBasis FOCK.occOne0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, FOCK.witness_cre_order_plus,
    FOCK.witness_cre_order_minus, FOCK.witness_exclusion⟩
  · norm_num [witness_h]
  · simpa [witness_h] using
      (integral_density_eq_occCount witnessBridge FOCK.occFull2 witness_h)
  · exact slaterWave_norm_eq_one witnessBridge FOCK.occFull2 witness_h
  · simpa [witness_h] using
      (totalNum_eq_occCountBasis (K := 2) FOCK.occFull2)

end Witness

end ChemRelation
