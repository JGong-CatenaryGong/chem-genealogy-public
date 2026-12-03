/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 具体实例与非平凡性检查 / Concrete instances and
  non-triviality checks.

  中文：本模块给出三个具体检验。
  * 烯丙基（三碳链）是二部图 A–B–A，其零重叠久期行列式分解为
    $(\alpha-E)\bigl((\alpha-E)^2-2\beta^2\bigr)$，能级为
    $\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$；显式系数向量
    $(1,\sqrt2,1)$ 在 $B$ 上反号后成为 $(1,-\sqrt2,1)$，能量从
    $\alpha+\sqrt2\beta$ 变为 $\alpha-\sqrt2\beta$，而 $\alpha$ 能级自配对。
  * 环丙烯基（三元环）不是二部图：不存在把三个原子分成两组且每条键都跨组的
    分划，因此配对定理不适用。
  * 在环丙烯基的裸 Hückel 模型中，$E=2$（取 $\alpha=0,\beta=1$）是久期根，
    但配对能级 $E=-2$ 不是，这直接说明二部性假设不可去掉。

  English: This module provides three concrete checks.
  * Allyl (a three-carbon chain) is bipartite A–B–A.  Its zero-overlap secular
    determinant factors as $(\alpha-E)\bigl((\alpha-E)^2-2\beta^2\bigr)$, with
    levels $\alpha+\sqrt2\beta$, $\alpha$, $\alpha-\sqrt2\beta$.  The explicit
    coefficient vector $(1,\sqrt2,1)$ becomes $(1,-\sqrt2,1)$ after the sign
    reversal on $B$, moving the energy from $\alpha+\sqrt2\beta$ to
    $\alpha-\sqrt2\beta$, while the $\alpha$ level is self-paired.
  * Cyclopropenyl (a three-membered ring) is not bipartite: no partition of the
    three atoms into two sides puts every bond across the cut, so the pairing
    theorem does not apply.
  * In the bare Hückel model of cyclopropenyl, $E=2$ (with $\alpha=0,\beta=1$)
    is a secular root but the paired level $E=-2$ is not, which directly shows
    that the bipartite hypothesis cannot be dropped.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Mathlib.Analysis.Real.Sqrt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace ALTPT

open Matrix
open scoped BigOperators

noncomputable section

/-! ### Allyl: the smallest chain with a paired nonzero level -/

/-- **Secular determinant of allyl.**  For the three-carbon chain with the
uniform Hückel parameters,
$$\det\bigl(H-E\mathbf{1}\bigr)=(\alpha-E)\bigl((\alpha-E)^2-2\beta^2\bigr).$$ -/
theorem allyl_secDet (α β E : ℝ) :
    secDet (huckelMatrix allylFramework α β) E
      = (α - E) * ((α - E) ^ 2 - 2 * β ^ 2) := by
  rw [secDet, Matrix.det_fin_three]
  simp [allylFramework, allylBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

/-- **Allyl π energies.**  The π orbital energies of the allyl chain are exactly
$\alpha+\sqrt2\beta$, $\alpha$ and $\alpha-\sqrt2\beta$. -/
theorem allyl_isPiEnergy_iff (α β E : ℝ) :
    IsPiEnergy allylFramework α β E ↔
      E = α + Real.sqrt 2 * β ∨ E = α ∨ E = α - Real.sqrt 2 * β := by
  unfold IsPiEnergy IsSecularRoot
  rw [allyl_secDet]
  have hfac : (α - E) * ((α - E) ^ 2 - 2 * β ^ 2)
      = (α - E) * ((α - E - Real.sqrt 2 * β) * (α - E + Real.sqrt 2 * β)) := by
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : (α - E) ^ 2 - (Real.sqrt 2 * β) ^ 2
        = (α - E - Real.sqrt 2 * β) * (α - E + Real.sqrt 2 * β) := by ring
    rw [← h, mul_pow, hs]
  constructor
  · intro h
    rw [hfac] at h
    rcases mul_eq_zero.mp h with h0 | hbc
    · right; left; linarith
    · rcases mul_eq_zero.mp hbc with h1 | h2
      · right; right; linarith
      · left; linarith
  · rintro (rfl | rfl | rfl) <;> rw [hfac] <;> ring

/-- Explicit LCAO coefficient vector of the allyl orbital at
$E=\alpha+\sqrt2\beta$: $(c_0,c_1,c_2)=(1,\sqrt2,1)$. -/
def allylWitnessVector : Fin 3 → ℝ := ![1, Real.sqrt 2, 1]

@[simp] theorem allylWitnessVector_zero : allylWitnessVector 0 = 1 := rfl

@[simp] theorem allylWitnessVector_one : allylWitnessVector 1 = Real.sqrt 2 := rfl

@[simp] theorem allylWitnessVector_two : allylWitnessVector 2 = 1 := rfl

/-- **Allyl witness equation.**  The vector $(1,\sqrt2,1)$ satisfies the LCAO
orbital equation at $E=\alpha+\sqrt2\beta$. -/
theorem allyl_witness_equation (α β : ℝ) :
    huckelMatrix allylFramework α β *ᵥ allylWitnessVector
      = (α + Real.sqrt 2 * β) • allylWitnessVector := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, allylBond]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, allylBond]
    ring_nf
    rw [hs]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, allylBond]
    ring

/-- The allyl witness vector is nonzero. -/
theorem allyl_witness_nontrivial : allylWitnessVector ≠ (0 : Fin 3 → ℝ) := by
  intro h
  have h0 := congrFun h 0
  simp [allylWitnessVector] at h0

/-- The paired coefficient vector of the allyl witness has central entry
$-\sqrt2$: the sign reversal acts nontrivially. -/
theorem allyl_pairedVector_one :
    (signMatrix allylFramework *ᵥ allylWitnessVector) 1 = -Real.sqrt 2 := by
  rw [signMatrix_mulVec_apply]
  simp [allylFramework, allylSide, allylWitnessVector]

/-- **Allyl pairing witness.**  The paired vector is a genuine LCAO orbital at
the reflected energy $E'=\alpha-\sqrt2\beta$. -/
theorem allyl_orbital_pairing_witness (α β : ℝ) :
    huckelMatrix allylFramework α β *ᵥ (signMatrix allylFramework *ᵥ allylWitnessVector)
      = (α - Real.sqrt 2 * β) • (signMatrix allylFramework *ᵥ allylWitnessVector) :=
  orbital_pairing allylFramework α β (Real.sqrt 2) allylWitnessVector
    (allyl_witness_equation α β)

/-- The sign matrix of allyl is not the identity matrix: it equals $-1$ in the
central diagonal entry. -/
theorem allyl_signMatrix_diag_one :
    signMatrix allylFramework 1 1 = -1 := by
  simp [signMatrix, signOn, allylFramework, allylSide]

/-- The sign-reversal map of allyl is not the identity on coefficient vectors. -/
theorem allyl_signMatrix_ne_one :
    signMatrix allylFramework ≠ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have h11 : signMatrix allylFramework 1 1 = 1 := congrFun (congrFun h 1) 1
  rw [allyl_signMatrix_diag_one] at h11
  norm_num at h11

/-- The partner of the allyl witness vector is different from the witness
vector, so the pairing produces a genuinely distinct orbital. -/
theorem allyl_signMatrix_mulVec_ne_witness :
    signMatrix allylFramework *ᵥ allylWitnessVector ≠ allylWitnessVector := by
  intro h
  have h1 := congrFun h 1
  rw [signMatrix_mulVec_apply] at h1
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp [allylFramework, allylSide, allylWitnessVector] at h1
  linarith

/-- The allyl $\pi$ energies at $\alpha\pm\sqrt2\beta$ are both present,
illustrating the nonzero-$\lambda$ pair with $\lambda=\sqrt2$. -/
theorem allyl_piEnergy_pair_concrete (α β : ℝ) :
    IsPiEnergy allylFramework α β (α + Real.sqrt 2 * β) ∧
      IsPiEnergy allylFramework α β (α - Real.sqrt 2 * β) := by
  constructor
  · rw [allyl_isPiEnergy_iff]; exact Or.inl rfl
  · rw [allyl_isPiEnergy_iff]; exact Or.inr (Or.inr rfl)

/-- The allyl $\alpha$ level is self-paired: it is the $\lambda=0$ level. -/
theorem allyl_piEnergy_self_paired (α β : ℝ) :
    IsPiEnergy allylFramework α β α := by
  rw [allyl_isPiEnergy_iff]
  exact Or.inr (Or.inl rfl)

/-- The abstract $\pi$-energy pairing theorem specialized to allyl with
$\lambda=\sqrt2$. -/
theorem allyl_piEnergy_pairing (α β : ℝ) :
    IsPiEnergy allylFramework α β (α + Real.sqrt 2 * β) ↔
      IsPiEnergy allylFramework α β (α - Real.sqrt 2 * β) :=
  piEnergy_pairing allylFramework α β (Real.sqrt 2)

/-! ### Kernel spectral-model instantiation (allyl spectrum) -/

/-- Energy ladder of the allyl anion/cation π system, listed in the standard
$\beta<0$ order: $E_0=\alpha+\sqrt2\beta$, $E_1=\alpha$,
$E_2=\alpha-\sqrt2\beta$, with the ground level repeated above. -/
def allylEnergy (α β : ℝ) : ℕ → ℝ
  | 0 => α + Real.sqrt 2 * β
  | 1 => α
  | 2 => α - Real.sqrt 2 * β
  | _ => α + Real.sqrt 2 * β

/-- The allyl π spectrum as the shared kernel structure
`ChemLean.Kernel.SpectralModel`, for the standard Hückel sign convention
$\beta<0$ (bonding orbital lowest). -/
def allylSpectralModel (α β : ℝ) (hβ : β < 0) : ChemLean.Kernel.SpectralModel where
  energy := allylEnergy α β
  ground_le := by
    intro n
    have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    match n with
    | 0 => simp [allylEnergy]
    | 1 =>
        simp only [allylEnergy]
        nlinarith
    | 2 =>
        simp only [allylEnergy]
        nlinarith
    | _ + 3 => simp [allylEnergy]

/-- The kernel `SpectralModel` energy at level 2 is the upper paired level
$\alpha-\sqrt2\beta$. -/
theorem allylSpectralModel_energy_two (α β : ℝ) (hβ : β < 0) :
    (allylSpectralModel α β hβ).energy 2 = α - Real.sqrt 2 * β := rfl

/-- The kernel `SpectralModel` ground level is $\alpha+\sqrt2\beta$, the lower
of the two nonzero paired levels under $\beta<0$. -/
theorem allylSpectralModel_energy_zero (α β : ℝ) (hβ : β < 0) :
    (allylSpectralModel α β hβ).energy 0 = α + Real.sqrt 2 * β := rfl

/-! ### Cyclopropenyl: the non-bipartite counterexample -/

/-- **Secular determinant of cyclopropenyl.**
$$\det\bigl(H-E\mathbf{1}\bigr)=(\alpha-E)^3-3\beta^2(\alpha-E)+2\beta^3.$$ -/
theorem cyclopropenyl_secDet (α β E : ℝ) :
    secDet (cyclopropenylHamiltonian α β) E
      = (α - E) ^ 3 - 3 * β ^ 2 * (α - E) + 2 * β ^ 3 := by
  rw [secDet, Matrix.det_fin_three]
  simp [cyclopropenylHamiltonian, huckelMatrixOf, cyclopropenylBond,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

/-- For $\alpha=0$, $\beta=1$ the value $E=2$ is a secular root of
cyclopropenyl (the LUMO-like level of the triangle). -/
theorem cyclopropenyl_two_isEnergy :
    IsSecularRoot (cyclopropenylHamiltonian 0 1) 2 := by
  unfold IsSecularRoot
  rw [cyclopropenyl_secDet]
  norm_num

/-- The paired level $E=-2$ is **not** a secular root of cyclopropenyl. -/
theorem cyclopropenyl_neg_two_not_energy :
    ¬ IsSecularRoot (cyclopropenylHamiltonian 0 1) (-2) := by
  unfold IsSecularRoot
  rw [cyclopropenyl_secDet]
  norm_num

/-- **The pairing theorem fails for the non-bipartite ring.**  With
$\alpha=0$, $\beta=1$ and $\lambda=2$, the level $\alpha+\lambda\beta=2$ is an
energy but $\alpha-\lambda\beta=-2$ is not.  This shows that the bipartite
hypothesis is essential. -/
theorem cyclopropenyl_pairing_fails :
    IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 + 2 * 1) ∧
      ¬ IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 - 2 * 1) := by
  constructor
  · simpa using cyclopropenyl_two_isEnergy
  · simpa using cyclopropenyl_neg_two_not_energy

/-- **Cyclopropenyl admits no alternant bipartition.**  There is no Boolean
side assignment of the three ring atoms for which every bond joins different
sides; hence the ring is excluded from the theorem's model class, exactly as
the Theory Card states for odd-membered rings with a bond inside one subset. -/
theorem cyclopropenyl_not_bipartite :
    ¬ ∃ side : Fin 3 → Bool, ∀ i j : Fin 3, cyclopropenylBond i j → side i ≠ side j := by
  rintro ⟨side, h⟩
  have h01 : side 0 ≠ side 1 := h 0 1 (by simp [cyclopropenylBond])
  have h12 : side 1 ≠ side 2 := h 1 2 (by simp [cyclopropenylBond])
  have h20 : side 2 ≠ side 0 := h 2 0 (by simp [cyclopropenylBond])
  cases h0 : side 0 <;> cases h1 : side 1 <;> cases h2 : side 2 <;> simp_all

end

end ALTPT
