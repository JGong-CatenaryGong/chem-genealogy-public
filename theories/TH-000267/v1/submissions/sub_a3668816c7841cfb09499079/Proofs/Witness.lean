import Statements
import Mathlib.Tactic.NormNum

/-!
# Octahedral crystal-field splitting: witnesses and nontriviality checks
(TH-000267, CFT-OH)

This file provides concrete witnesses for the main theorem and for the
eigenspace action.  The first witness is the dimensionless standard choice
`ε_t = -2/5`, `ε_e = 3/5`, `ε_b = 0`, so `Δ_o = 1` and the trace condition
`3 ε_t + 2 ε_e = 5 ε_b` holds.  The second witness is
`ε_t = 7`, `ε_e = 12`, `ε_b = 9`, so `Δ_o = 5` and the trace condition holds
with a nonzero barycenter.  The third group of witnesses exhibits explicit
nonzero vectors in `T_{2g}` and `E_g` on which the octahedral potential acts
by the claimed scalar eigenvalues.

中文摘要：本文件给出主定理的两个数值见证（`Δ_o=1, ε_b=0` 与
`Δ_o=5, ε_b=9`），以及 `T_{2g}`、`E_g` 中的显式非零向量见证。
-/

namespace CFT

noncomputable section

/-! ## Dimensionless standard witness: Δ_o = 1, ε_b = 0 -/

/-- Witness `T_{2g}` energy `ε_t = -2/5`. -/
def witnessEpsT : ℝ := -2 / 5

/-- Witness `E_g` energy `ε_e = 3/5`. -/
def witnessEpsE : ℝ := 3 / 5

/-- Witness barycenter energy `ε_b = 0`. -/
def witnessEpsB : ℝ := 0

/-- The witness splitting parameter is `1`. -/
theorem witness_splittingParameter :
    splittingParameter witnessEpsT witnessEpsE = 1 := by
  norm_num [splittingParameter, witnessEpsT, witnessEpsE]

/-- The witness satisfies `Δ_o > 0`. -/
theorem witnessDelta_pos : 0 < splittingParameter witnessEpsT witnessEpsE := by
  rw [witness_splittingParameter]
  norm_num

/-- The witness satisfies the barycenter rule `3 ε_t + 2 ε_e = 5 ε_b`. -/
theorem witness_barycenterRule : barycenterRule witnessEpsT witnessEpsE witnessEpsB := by
  norm_num [barycenterRule, witnessEpsT, witnessEpsE, witnessEpsB]

/-- The witness satisfies the trace condition `tr(V_o) = 5 ε_b`. -/
theorem witness_trace :
    LinearMap.trace ℝ OrbitalSpace (octahedralPotential witnessEpsT witnessEpsE) =
      5 * witnessEpsB := by
  rw [octahedralPotential_trace]
  norm_num [witnessEpsT, witnessEpsE, witnessEpsB]

/-- The witness `Δ_o = 1`, `ε_b = 0`, `ε_t = -2/5`, `ε_e = 3/5` satisfies all
hypotheses of `CFT.main_barycenter_splitting`; the theorem instance proves the
conclusion for these concrete numbers. -/
theorem witness_main_instance :
    witnessEpsT = witnessEpsB - (2 / 5) * splittingParameter witnessEpsT witnessEpsE ∧
    witnessEpsE = witnessEpsB + (3 / 5) * splittingParameter witnessEpsT witnessEpsE ∧
    barycenterRule witnessEpsT witnessEpsE witnessEpsB ∧
    witnessEpsT < witnessEpsB ∧ witnessEpsB < witnessEpsE :=
  main_barycenter_splitting witnessEpsT witnessEpsE witnessEpsB
    witnessDelta_pos witness_trace

/-! ## Nonzero-barycenter witness: Δ_o = 5, ε_b = 9 -/

/-- Second witness `T_{2g}` energy `ε_t = 7`. -/
def witness2EpsT : ℝ := 7

/-- Second witness `E_g` energy `ε_e = 12`. -/
def witness2EpsE : ℝ := 12

/-- Second witness barycenter energy `ε_b = 9`. -/
def witness2EpsB : ℝ := 9

/-- The second witness splitting parameter is `5`. -/
theorem witness2_splittingParameter :
    splittingParameter witness2EpsT witness2EpsE = 5 := by
  norm_num [splittingParameter, witness2EpsT, witness2EpsE]

/-- The second witness satisfies `Δ_o > 0`. -/
theorem witness2Delta_pos : 0 < splittingParameter witness2EpsT witness2EpsE := by
  rw [witness2_splittingParameter]
  norm_num

/-- The second witness satisfies the barycenter rule. -/
theorem witness2_barycenterRule :
    barycenterRule witness2EpsT witness2EpsE witness2EpsB := by
  norm_num [barycenterRule, witness2EpsT, witness2EpsE, witness2EpsB]

/-- The second witness satisfies the trace condition. -/
theorem witness2_trace :
    LinearMap.trace ℝ OrbitalSpace (octahedralPotential witness2EpsT witness2EpsE) =
      5 * witness2EpsB := by
  rw [octahedralPotential_trace]
  norm_num [witness2EpsT, witness2EpsE, witness2EpsB]

/-- The second witness satisfies all hypotheses of the main theorem with a
nonzero barycenter `ε_b = 9`, showing that the theorem is not confined to the
zero-barycenter normalization. -/
theorem witness2_main_instance :
    witness2EpsT = witness2EpsB - (2 / 5) * splittingParameter witness2EpsT witness2EpsE ∧
    witness2EpsE = witness2EpsB + (3 / 5) * splittingParameter witness2EpsT witness2EpsE ∧
    barycenterRule witness2EpsT witness2EpsE witness2EpsB ∧
    witness2EpsT < witness2EpsB ∧ witness2EpsB < witness2EpsE :=
  main_barycenter_splitting witness2EpsT witness2EpsE witness2EpsB
    witness2Delta_pos witness2_trace

/-! ## Explicit eigenspace vectors -/

/-- A nonzero vector in `T_{2g}` using all three orbitals:
`d_xy + 2 d_xz − d_yz`. -/
noncomputable def witnessT2gVector : OrbitalSpace :=
  orbitalBasis DOrbital.dxy + 2 • orbitalBasis DOrbital.dxz - orbitalBasis DOrbital.dyz

/-- A nonzero vector in `E_g` using both orbitals: `d_{z²} + 2 d_{x²−y²}`. -/
noncomputable def witnessEgVector : OrbitalSpace :=
  orbitalBasis DOrbital.dz2 + 2 • orbitalBasis DOrbital.dx2y2

/-- The explicit `T_{2g}` vector is nonzero. -/
theorem witnessT2gVector_ne_zero : witnessT2gVector ≠ 0 := by
  intro h
  have hxy := congr_fun h DOrbital.dxy
  norm_num [witnessT2gVector, orbitalBasis] at hxy

/-- The explicit `E_g` vector is nonzero. -/
theorem witnessEgVector_ne_zero : witnessEgVector ≠ 0 := by
  intro h
  have hz2 := congr_fun h DOrbital.dz2
  norm_num [witnessEgVector, orbitalBasis] at hz2

/-- The explicit `T_{2g}` vector lies in `T_{2g}` and is an eigenvector of the
octahedral potential with eigenvalue `ε_t`. -/
theorem witness_t2g_vector (ε_t ε_e : ℝ) :
    witnessT2gVector ∈ T2g ∧
    octahedralPotential ε_t ε_e witnessT2gVector = ε_t • witnessT2gVector := by
  have hmem : witnessT2gVector ∈ T2g := by
    rw [mem_T2g]
    simp [witnessT2gVector, orbitalBasis]
  exact ⟨hmem, octahedralPotential_eq_t2g ε_t ε_e hmem⟩

/-- The explicit `E_g` vector lies in `E_g` and is an eigenvector of the
octahedral potential with eigenvalue `ε_e`. -/
theorem witness_eg_vector (ε_t ε_e : ℝ) :
    witnessEgVector ∈ Eg ∧
    octahedralPotential ε_t ε_e witnessEgVector = ε_e • witnessEgVector := by
  have hmem : witnessEgVector ∈ Eg := by
    rw [mem_Eg]
    simp [witnessEgVector, orbitalBasis]
  exact ⟨hmem, octahedralPotential_eq_eg ε_t ε_e hmem⟩

/-- The explicit `T_{2g}` witness is actually an eigenvector with the
standard witness eigenvalue `ε_t = -2/5`. -/
theorem witness_t2g_vector_eigenvalue :
    octahedralPotential witnessEpsT witnessEpsE witnessT2gVector =
      witnessEpsT • witnessT2gVector :=
  (witness_t2g_vector witnessEpsT witnessEpsE).2

/-- The explicit `E_g` witness is actually an eigenvector with the standard
witness eigenvalue `ε_e = 3/5`. -/
theorem witness_eg_vector_eigenvalue :
    octahedralPotential witnessEpsT witnessEpsE witnessEgVector =
      witnessEpsE • witnessEgVector :=
  (witness_eg_vector witnessEpsT witnessEpsE).2

end

end CFT
