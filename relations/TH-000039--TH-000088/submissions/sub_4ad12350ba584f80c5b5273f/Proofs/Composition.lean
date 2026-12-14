/-
  ChemRelation — the conditional composition (general case).

  【中文】条件组合（一般情形）：把 Stokes 模型的两条电子曲面读作 TRK 的二能级能级表
  （`ChemRelation.energyTable`），在桥前提 BP-2L（`ChemRelation.trkSaturated`）下：

  1. 第一层（纯定义，不需要 BP-2L）：右端的 `TRK.oscillatorStrength`、`TRK.trkSum` 在该能级表上
     就是“垂直能隙 × 偶极平方”乘以常数因子；Condon 近似下两个构型处的振子强度之差正比于
     Stokes 位移（`ChemRelation.condon_trkSum_difference`）。
  2. 第二层（BP-2L）：饱和等价于清除了分母的不变量 $2m_e\,\Delta E(q)\,|x_{10}(q)|^2=\hbar^2$
     （`ChemRelation.trkSaturated_iff`）；于是偶极平方 $=\hbar^2/(2m_e\,\Delta E(q))$，且能隙与偶极
     都非零；右端已接受的 `TRK.Card.card_trk_sum_rule` 与 `TRK.Card.card_double_commutator`
     给出该构型处的求和定则与双对易子；最后 Stokes 位移由两个偶极解码：
     $\Delta E_{Stokes}=\frac{\hbar^2}{2m_e}\bigl(|x_{10}(0)|^{-2}-|x_{10}(1)|^{-2}\bigr)$。

  【English】See the docstrings of the declarations; the structure is: definitional layer
  (no bridge premise), then the layer conditional on BP-2L, ending in the decoding of the
  accepted Stokes shift from the two TRK-saturated transition dipoles.
-/
import Definitions

open scoped BigOperators

namespace ChemRelation

/-! ### Tier 1 — the definitional reading (no bridge premise) -/

/-- **Definitional** (no bridge premise): the accepted `TRK.oscillatorStrength` of the
$0\to1$ transition at `q` is the vertical gap times the squared dipole, with the TRK factor. -/
theorem oscillatorStrength_of_gap (me hbarSq lam e00 q : ℝ) (xq : Fin 2 → Fin 2 → ℝ) :
    TRK.oscillatorStrength me hbarSq (energyTable lam e00 q) xq 1 0
      = 2 * me * (electronicGap lam e00 q * (xq 1 0) ^ 2) / hbarSq := rfl

/-- **Definitional**: out of the ground level of the two-level table the whole accepted
`TRK.trkSum` is carried by the $0\to1$ transition (the diagonal term has zero transition
energy), so it equals `TRK.trkSum_eq` with `dipoleWeight_eq`. -/
theorem trkSum_two_level (me hbarSq lam e00 q : ℝ) (xq : Fin 2 → Fin 2 → ℝ) :
    TRK.trkSum me hbarSq (energyTable lam e00 q) xq 0
      = 2 * me * (electronicGap lam e00 q * (xq 1 0) ^ 2) / hbarSq := by
  rw [TRK.trkSum_eq, dipoleWeight_eq]

/-- **Definitional.** Under a configuration-independent transition dipole (Condon
approximation) the difference of the $0\to1$ oscillator strengths at the absorption and
emission configurations is $\frac{2m_e}{\hbar^2}\,|x_{10}|^2$ times the accepted Stokes shift:
a Condon dipole makes the two strengths differ whenever the Stokes shift is nonzero.
This uses no bridge premise; it is the reason BP-2L and BP-CONDON exclude each other. -/
theorem condon_trkSum_difference {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hcondon : x 0 1 0 = x 1 1 0) :
    TRK.trkSum me hbarSq (energyTable lam e00 0) (x 0) 0
        - TRK.trkSum me hbarSq (energyTable lam e00 1) (x 1) 0
      = 2 * me / hbarSq * ((x 1 1 0) ^ 2 * StokesShift.stokesShift lam e00) := by
  have hs : StokesShift.stokesShift lam e00 = electronicGap lam e00 0 - electronicGap lam e00 1 :=
    rfl
  rw [trkSum_two_level, trkSum_two_level, ← hcondon, hs]
  ring

/-- The same difference with the accepted $2\lambda$ identity substituted. -/
theorem condon_trkSum_difference' {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hcondon : x 0 1 0 = x 1 1 0) :
    TRK.trkSum me hbarSq (energyTable lam e00 0) (x 0) 0
        - TRK.trkSum me hbarSq (energyTable lam e00 1) (x 1) 0
      = 2 * me / hbarSq * ((x 1 1 0) ^ 2 * (2 * lam)) := by
  rw [condon_trkSum_difference hcondon, StokesShift.stokes_shift_eq_two_lambda]

/-! ### Tier 2 — consequences of the bridge premise BP-2L at one configuration -/

/-- Under BP-2L at `q` (and $m_e\neq0$) the accepted canonical commutator clears its
denominator: $2m_e\,\Delta E(q)\,|x_{10}(q)|^2=\hbar^2$. -/
theorem saturated_invariant {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hme : me ≠ 0) :
    2 * me * (electronicGap lam e00 q * (x q 1 0) ^ 2) = hbarSq := by
  unfold trkSaturated TRK.CanonicalCommutator TRK.doubleCommutatorDiag at hsat
  rw [dipoleWeight_eq] at hsat
  have hc : me * (hbarSq / me) = hbarSq := by field_simp
  have h : me * (2 * (electronicGap lam e00 q * (x q 1 0) ^ 2)) = me * (hbarSq / me) := by
    rw [hsat]
  rw [hc] at h
  linarith [h]

/-- Under BP-2L the vertical gap and the transition dipole are both nonzero, and the squared
dipole is $\hbar^2/(2m_e\,\Delta E(q))$. -/
theorem saturated_dipole_sq {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    electronicGap lam e00 q ≠ 0 ∧ x q 1 0 ≠ 0 ∧
      (x q 1 0) ^ 2 = hbarSq / (2 * me * electronicGap lam e00 q) := by
  have h := saturated_invariant hsat hme
  have hx : x q 1 0 ≠ 0 := by
    intro h0
    rw [h0] at h
    norm_num at h
    exact hh h.symm
  have hg : electronicGap lam e00 q ≠ 0 := by
    intro h0
    rw [h0] at h
    norm_num at h
    exact hh h.symm
  refine ⟨hg, hx, ?_⟩
  rw [eq_div_iff (by positivity)]
  have h' := h
  ring_nf at h' ⊢
  linarith [h']

/-- BP-2L is equivalent to the cleared invariant: for $m_e\neq0$,
`TRK.CanonicalCommutator` on the two-surface table holds iff
$2m_e\,\Delta E(q)\,|x_{10}(q)|^2=\hbar^2$. -/
theorem trkSaturated_iff {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ} (hme : me ≠ 0) :
    trkSaturated lam e00 me hbarSq x q
      ↔ 2 * me * (electronicGap lam e00 q * (x q 1 0) ^ 2) = hbarSq := by
  refine ⟨fun h => saturated_invariant h hme, fun h => ?_⟩
  unfold trkSaturated TRK.CanonicalCommutator TRK.doubleCommutatorDiag
  rw [dipoleWeight_eq, eq_div_iff hme]
  nlinarith [h]

/-- The TRK invariant in its product form: vertical gap times squared dipole is
$\hbar^2/2m_e$. -/
theorem saturated_gap_mul_dipole {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hme : me ≠ 0) :
    electronicGap lam e00 q * (x q 1 0) ^ 2 = hbarSq / (2 * me) := by
  have h := saturated_invariant hsat hme
  have h2 : 2 * me ≠ 0 := by positivity [hme]
  rw [eq_div_iff h2]
  nlinarith [h]

/-- Under BP-2L the accepted sum rule holds at `q` (`TRK.Card.card_trk_sum_rule`). -/
theorem saturated_trkSum {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    TRK.trkSum me hbarSq (energyTable lam e00 q) (x q) 0 = 1 :=
  TRK.Card.card_trk_sum_rule hme hh hsat

/-- Under BP-2L the written-out double commutator of the two-surface electronic system at
`q` equals $\hbar^2/m_e$ (`TRK.Card.card_double_commutator`). -/
theorem saturated_doubleCommutator {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hx : TRK.HermitianElements (x q)) :
    (∑ k, (x q 0 k * ((energyTable lam e00 q k - energyTable lam e00 q 0) * x q k 0)
        - ((energyTable lam e00 q 0 - energyTable lam e00 q k) * x q 0 k) * x q k 0))
      = hbarSq / me := by
  rw [TRK.Card.card_double_commutator hx]
  exact hsat

/-- Under BP-2L the inverse squared dipole is $2m_e\,\Delta E(q)/\hbar^2$. -/
theorem saturated_inv_dipole_sq {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    1 / (x q 1 0) ^ 2 = 2 * me * electronicGap lam e00 q / hbarSq := by
  rw [(saturated_dipole_sq hsat hme hh).2.2]
  field_simp

/-! ### Tier 2 — the two configurations: decoding the Stokes shift -/

/-- **Decoding.** With BP-2L at both configurations, the accepted Stokes shift is recovered
from the two TRK-saturated transition dipoles:
$$\Delta E_{Stokes}=\frac{\hbar^2}{2m_e}\left(\frac{1}{|x_{10}(0)|^2}-\frac{1}{|x_{10}(1)|^2}\right).$$
解码：在两个构型处都有 BP-2L 时，已接受的 Stokes 位移可由两个 TRK 饱和跃迁偶极恢复。 -/
theorem stokesShift_eq_dipole_decode {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    StokesShift.stokesShift lam e00
      = hbarSq / (2 * me) * (1 / (x 0 1 0) ^ 2 - 1 / (x 1 1 0) ^ 2) := by
  rw [saturated_inv_dipole_sq hs0 hme hh, saturated_inv_dipole_sq hs1 hme hh]
  show electronicGap lam e00 0 - electronicGap lam e00 1 = _
  field_simp [hme, hh]

/-- The accepted reorganisation energy, decoded from the same two dipoles. -/
theorem reorganizationEnergy_eq_dipole_decode {lam e00 me hbarSq : ℝ}
    {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    StokesShift.reorganizationEnergy lam e00
      = hbarSq / (4 * me) * (1 / (x 0 1 0) ^ 2 - 1 / (x 1 1 0) ^ 2) := by
  have h2 := StokesShift.stokes_shift_eq_twice_reorganization_energy lam e00
  rw [stokesShift_eq_dipole_decode hs0 hs1 hme hh] at h2
  have h3 : StokesShift.reorganizationEnergy lam e00
      = hbarSq / (2 * me) * (1 / (x 0 1 0) ^ 2 - 1 / (x 1 1 0) ^ 2) / 2 := by linarith [h2]
  rw [h3]
  ring

/-- The TRK invariant at both configurations: vertical gap times squared dipole is the same
number $\hbar^2/2m_e$ at absorption and at emission. -/
theorem saturated_invariant_both {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) :
    StokesShift.absorptionEnergy lam e00 * (x 0 1 0) ^ 2
      = StokesShift.emissionEnergy lam e00 * (x 1 1 0) ^ 2 :=
  (saturated_gap_mul_dipole hs0 hme).trans (saturated_gap_mul_dipole hs1 hme).symm

end ChemRelation
