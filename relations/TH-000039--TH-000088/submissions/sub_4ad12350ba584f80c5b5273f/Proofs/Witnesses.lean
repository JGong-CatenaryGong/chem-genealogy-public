/-
  ChemRelation — concrete witnesses.

  【中文】具体见证：
  * `ChemRelation.xW`：饱和见证。$\lambda=3$、$e_{00}=5$（$E_{abs}=8$、$E_{em}=2$）、$m_e=1$、
    $\hbar^2=16$，非对角偶极 $x_{10}(q)=q+1$，即 $x_{10}(0)=1$、$x_{10}(1)=2$；
    $2\cdot1\cdot8\cdot1^2=16=2\cdot1\cdot2\cdot2^2$，BP-2L 在两个构型处都成立。
  * `ChemRelation.xC`：退化见证，取右端工件自己的二能级数值 $E=(0,1)$、$x_{01}=2$、$m_e=1$、
    $\hbar^2=8$（`TRK.witness_two_level`）：$\lambda=0$、$e_{00}=1$、Condon 偶极为常数 $2$，
    BP-2L 与 BP-CONDON 同时成立，而 Stokes 位移为零——说明排除点是紧的。

  【English】A saturated witness ($\lambda=3$, $e_{00}=5$, $m_e=1$, $\hbar^2=16$, dipoles $1$ and
  $2$) showing that the premises of `ChemRelation.Result` are satisfiable with $\lambda>0$, and
  the degenerate $\lambda=0$ witness built from the right artifact's own two-level numbers,
  showing that the exclusion point is sharp.
-/
import Proofs.Boundary

open scoped BigOperators

namespace ChemRelation

/-- The saturated witness: zero diagonal, off-diagonal dipole $x_{10}(q)=q+1$. -/
def xW : ℝ → Fin 2 → Fin 2 → ℝ := fun q k n => if k = n then 0 else q + 1

/-- The degenerate witness: zero diagonal, off-diagonal dipole $x_{10}=2$ at every
configuration (the numbers of the right artifact's `TRK.witness_two_level`). -/
def xC : ℝ → Fin 2 → Fin 2 → ℝ := fun _ k n => if k = n then 0 else 2

theorem xW_hermitian (q : ℝ) : TRK.HermitianElements (xW q) := by
  intro k n
  simp only [xW]
  rcases eq_or_ne k n with h | h
  · simp [h]
  · simp [h, Ne.symm h]

theorem xC_hermitian (q : ℝ) : TRK.HermitianElements (xC q) := by
  intro k n
  simp only [xC]
  rcases eq_or_ne k n with h | h
  · simp [h]
  · simp [h, Ne.symm h]

/-- BP-2L at the absorption configuration of the witness: $2\cdot1\cdot8\cdot1^2=16$. -/
theorem witness_saturated0 : trkSaturated 3 5 1 16 xW 0 := by
  rw [trkSaturated_iff (by norm_num)]
  have hg : electronicGap 3 5 0 = StokesShift.absorptionEnergy 3 5 := rfl
  rw [hg, StokesShift.absorptionEnergy_eq]
  simp [xW]
  norm_num

/-- BP-2L at the emission configuration of the witness: $2\cdot1\cdot2\cdot2^2=16$. -/
theorem witness_saturated1 : trkSaturated 3 5 1 16 xW 1 := by
  rw [trkSaturated_iff (by norm_num)]
  have hg : electronicGap 3 5 1 = StokesShift.emissionEnergy 3 5 := rfl
  rw [hg, StokesShift.emissionEnergy_eq]
  simp [xW]
  norm_num

/-- BP-2L at both configurations for the witness. -/
theorem witness_bridge : bridgePremise 3 5 1 16 xW :=
  ⟨witness_saturated0, witness_saturated1⟩

/-- The right theory's basis premise at both configurations for the witness. -/
theorem witness_hermitian : hermitianAtBoth xW := ⟨xW_hermitian 0, xW_hermitian 1⟩

/-- BP-2L at the absorption configuration of the degenerate witness: $2\cdot1\cdot1\cdot2^2=8$. -/
theorem witness_degenerate_saturated0 : trkSaturated 0 1 1 8 xC 0 := by
  rw [trkSaturated_iff (by norm_num)]
  have hg : electronicGap 0 1 0 = StokesShift.absorptionEnergy 0 1 := rfl
  rw [hg, StokesShift.absorptionEnergy_eq]
  simp [xC]
  norm_num

/-- BP-2L at the emission configuration of the degenerate witness. -/
theorem witness_degenerate_saturated1 : trkSaturated 0 1 1 8 xC 1 := by
  rw [trkSaturated_iff (by norm_num)]
  have hg : electronicGap 0 1 1 = StokesShift.emissionEnergy 0 1 := rfl
  rw [hg, StokesShift.emissionEnergy_eq]
  simp [xC]
  norm_num

/-- BP-2L at both configurations for the degenerate witness. -/
theorem witness_degenerate_bridge : bridgePremise 0 1 1 8 xC :=
  ⟨witness_degenerate_saturated0, witness_degenerate_saturated1⟩

/-- The right theory's basis premise at both configurations for the degenerate witness. -/
theorem witness_degenerate_hermitian : hermitianAtBoth xC :=
  ⟨xC_hermitian 0, xC_hermitian 1⟩

/-- BP-CONDON for the degenerate witness: the dipole is the same $2$ at both configurations. -/
theorem witness_degenerate_condon : condonDipoleSq xC := by
  norm_num [condonDipoleSq, xC]

end ChemRelation
