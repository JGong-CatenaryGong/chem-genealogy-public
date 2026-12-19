/-
  Bridge definitions for the relation between TH-000071 (EDEN: Electron
  Density and the Electrostatic (Feynman) Theorem) and TH-000209 (FOCK:
  Fermionic Second Quantization and Fock Algebra).

  The candidate space fixes a finite number `K` of ordered fermionic modes,
  an occupation pattern `n : FOCK.Occ K`, a sigma-finite one-particle measure
  `μ` on a measurable space `X`, and an orthonormal family of complex spatial
  orbitals `φ : Fin K → X → ℂ`.  The bridge sends the right-hand occupation
  state `|n⟩` to the left-hand normalized Slater determinant built from the
  occupied orbitals.  This is a conditional bridge: `OrbitalBridge` is an
  explicit hypothesis, not a theorem derived from either accepted theory.

  本文件定义 TH-000071（EDEN：电子密度与静电(Feynman)定理）与 TH-000209
  （FOCK：费米子第二量子化与 Fock 代数）关系的桥。候选空间固定有限有序模式
  数 `K`、占据模式 `n : FOCK.Occ K`、可测空间 `X` 上的 σ-有限单粒子测度
  `μ`，以及正交归一的复空间轨道族 `φ : Fin K → X → ℂ`。桥把右侧占据态
  `|n⟩` 送到由占据轨道构造的左侧归一化 Slater 行列式。该桥是条件桥：
  `OrbitalBridge` 是显式假设，不是从任一方已接受理论推出的定理。
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ChemRelation

/-- **BP1 (orbital realization bridge).**  A finite-mode one-particle
    realization: each of the `K` ordered fermionic modes is represented by a
    measurable complex spatial orbital on `(X, μ)`, the orbitals are
    orthonormal, and all two-orbital overlap products are integrable.

    BP1（轨道实现桥）：`K` 个有序费米子模式各由一个可测复空间轨道表示，
    轨道正交归一，且所有双轨道重叠积可积。 -/
structure OrbitalBridge (K : ℕ) (X : Type*) [MeasurableSpace X] (μ : Measure X) where
  /-- The spatial orbital representing each ordered fermionic mode. -/
  orbital : Fin K → X → ℂ
  /-- Each orbital is measurable. -/
  measurable : ∀ i, Measurable (orbital i)
  /-- Every overlap product `conj φᵢ * φⱼ` is integrable. -/
  integrable_overlap : ∀ i j, Integrable (fun x => conj (orbital i x) * orbital j x) μ
  /-- The orbital family is orthonormal. -/
  orthonormal : ∀ i j,
    (∫ x, conj (orbital i x) * orbital j x ∂μ) = if i = j then (1 : ℂ) else 0

/-- The finite set of occupied modes of an occupation pattern. -/
def occFinset {K : ℕ} (n : FOCK.Occ K) : Finset (Fin K) :=
  Finset.univ.filter (fun i => n i = true)

/-- The number of occupied modes. -/
def occCount {K : ℕ} (n : FOCK.Occ K) : ℕ :=
  (occFinset n).card

@[simp] lemma mem_occFinset {K : ℕ} (n : FOCK.Occ K) (i : Fin K) :
    i ∈ occFinset n ↔ n i = true := by
  simp [occFinset]

/-- The occupied-mode count is the sum of the `0/1` occupation indicators. -/
lemma occCount_eq_sum {K : ℕ} (n : FOCK.Occ K) :
    (occCount n : ℝ) = ∑ i : Fin K, if n i = true then (1 : ℝ) else 0 := by
  have h := Finset.natCast_card_filter (R := ℝ) (fun i : Fin K => n i = true)
    (Finset.univ : Finset (Fin K))
  simpa [occCount, occFinset] using h

/-- A canonical enumeration of the occupied modes by `Fin N`. -/
noncomputable def occEquiv {K : ℕ} (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) :
    Fin N ≃ {i : Fin K // n i = true} :=
  ((Fintype.equivFin {i : Fin K // n i = true}).trans
    (finCongr (by
      rw [Fintype.card_subtype]
      simpa [occCount, occFinset] using h))).symm

/-- The mode at position `j` in the occupied-mode enumeration. -/
noncomputable def modeOf {K : ℕ} (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) (j : Fin N) : Fin K :=
  (occEquiv n h j).1

/-- Every enumerated mode is occupied. -/
lemma modeOf_occupied {K : ℕ} (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) (j : Fin N) :
    n (modeOf n h j) = true :=
  (occEquiv n h j).2

/-- The enumeration is injective. -/
lemma modeOf_injective {K : ℕ} (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) : Function.Injective (modeOf n h) := by
  intro i j hij
  apply (occEquiv n h).injective
  apply Subtype.ext
  exact hij

/-- The selected orbital family: occupied modes reindexed by `Fin N`. -/
def selectedOrbital {K : ℕ} {X : Type*} (φ : Fin K → X → ℂ) (n : FOCK.Occ K)
    {N : ℕ} (h : occCount n = N) (j : Fin N) : X → ℂ :=
  φ (modeOf n h j)

/-- The scaling factor `1 / sqrt(N!)` for the normalized Slater determinant. -/
def slaterScale (N : ℕ) : ℂ :=
  (Complex.ofReal (Real.sqrt ((Nat.factorial N : ℝ))))⁻¹

/-- The normalized Slater determinant corresponding to an occupation pattern
    with `m + 1` occupied modes. -/
noncomputable def slaterWave {K : ℕ} {X : Type*} [MeasurableSpace X]
    {m : ℕ} (φ : Fin K → X → ℂ) (n : FOCK.Occ K)
    (h : occCount n = m + 1) :
    X × (Fin m → X) → ℂ :=
  fun z =>
    slaterScale (m + 1) *
      (EDEN.orbitalMatrix (fun j : Fin (m + 1) =>
        φ (modeOf n h j)) z.1 z.2).det

/-- The selected orbitals are orthonormal. -/
lemma selectedOrbital_orthonormal {K : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (B : OrbitalBridge K X μ) (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) (i j : Fin N) :
    (∫ x, conj (selectedOrbital B.orbital n h i x) *
      selectedOrbital B.orbital n h j x ∂μ) =
      if i = j then (1 : ℂ) else 0 := by
  have hinj := modeOf_injective n h
  by_cases hij : i = j
  · subst hij
    simp [selectedOrbital, B.orthonormal]
  · have hne : modeOf n h i ≠ modeOf n h j :=
      fun hh => hij (hinj hh)
    simp [selectedOrbital, B.orthonormal, hij, hne]

/-- The selected orbitals have integrable overlap products. -/
lemma selectedOrbital_integrable {K : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (B : OrbitalBridge K X μ) (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) (i j : Fin N) :
    Integrable (fun x => conj (selectedOrbital B.orbital n h i x) *
      selectedOrbital B.orbital n h j x) μ :=
  B.integrable_overlap (modeOf n h i) (modeOf n h j)

/-- The selected orbitals are measurable. -/
lemma selectedOrbital_measurable {K : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (B : OrbitalBridge K X μ) (n : FOCK.Occ K) {N : ℕ}
    (h : occCount n = N) (i : Fin N) :
    Measurable (selectedOrbital B.orbital n h i) :=
  B.measurable (modeOf n h i)

end ChemRelation
