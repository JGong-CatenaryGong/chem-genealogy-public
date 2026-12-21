import Definitions
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Octahedral crystal-field splitting and the barycenter rule:
statements and proofs (TH-000267, CFT-OH)

The card states that in the ideal octahedral point-charge model the five real
d orbitals form two invariant eigenspaces,
`T_{2g} = span{d_xy, d_xz, d_yz}` (dimension 3) and
`E_g = span{d_{z²}, d_{x²−y²}}` (dimension 2), with
`V_o|_{T_{2g}} = ε_t I_3` and `V_o|_{E_g} = ε_e I_2`.  With the splitting
parameter `Δ_o = ε_e − ε_t > 0` and the sphericalized-field common energy
`ε_b`, the barycenter rule is `3 ε_t + 2 ε_e = 5 ε_b`; equivalently
`ε_t = ε_b − (2/5) Δ_o` and `ε_e = ε_b + (3/5) Δ_o`.

This file proves:

* the explicit five-orbital model realizes the two subspaces as spans of the
  named orbitals, with dimensions 3 and 2, and they are complementary;
* the model operator is scalar on each subspace, i.e. the two invariant
  eigenspaces of the card;
* its trace over the five-dimensional d-orbital space is
  `3 ε_t + 2 ε_e`, equal to the trace `5 ε_b` of the sphericalized-field
  operator `ε_b • id` precisely when the barycenter rule holds;
* the barycenter rule is equivalent to the two shift formulas, and under
  `Δ_o > 0` the ordering `ε_t < ε_b < ε_e` follows;
* a general trace theorem for any finite-dimensional direct-sum eigenspace
  decomposition (`trace_eq_of_isCompl_eigenspaces`) and a general conditional
  form of the barycenter-splitting theorem.

The main theorem `CFT.main_barycenter_splitting` is the concrete
five-orbital statement with the trace condition `tr(V_o) = 5 ε_b` as an
explicit hypothesis.  The hypothesis and the model's scope limitations are
documented in `report.json`; no many-electron, spin-orbit, covalency,
distorted, or tetrahedral claims are made.

中文摘要：本文件证明五维实 d 轨道模型中 `T_{2g}` 与 `E_g` 的维数、互补性、
标量本征作用、迹恒等式与重心规则，并证明重心规则与能级位移公式的等价性。
主定理 `CFT.main_barycenter_splitting` 以迹条件 `tr(V_o) = 5 ε_b` 为显式假设。
-/

namespace CFT

open LinearMap

noncomputable section

/-! ## The five d orbitals and the two subspaces -/

/-- Evaluation formula for the octahedral potential on the five orbital
coordinates: `ε_t` on the three `T_{2g}` orbitals and `ε_e` on the two `E_g`
orbitals. -/
@[simp] theorem octahedralPotential_apply (ε_t ε_e : ℝ) (f : OrbitalSpace)
    (o : DOrbital) :
    octahedralPotential ε_t ε_e f o = match o with
      | DOrbital.dxy | DOrbital.dxz | DOrbital.dyz => ε_t * f o
      | DOrbital.dz2 | DOrbital.dx2y2 => ε_e * f o := by
  cases o <;> rfl

/-- The `T_{2g}` inclusion map is injective: the three orbital coefficients are
recovered from the corresponding coordinates. -/
theorem t2gIncl_injective : Function.Injective t2gIncl := by
  intro v w h
  funext i
  fin_cases i
  · simpa [t2gIncl] using congr_fun h DOrbital.dxy
  · simpa [t2gIncl] using congr_fun h DOrbital.dxz
  · simpa [t2gIncl] using congr_fun h DOrbital.dyz

/-- The `E_g` inclusion map is injective: the two orbital coefficients are
recovered from the corresponding coordinates. -/
theorem egIncl_injective : Function.Injective egIncl := by
  intro v w h
  funext i
  fin_cases i
  · simpa [egIncl] using congr_fun h DOrbital.dz2
  · simpa [egIncl] using congr_fun h DOrbital.dx2y2

/-- Coordinate characterization of `T_{2g}`: a coefficient vector lies in
`T_{2g}` exactly when its `d_{z²}` and `d_{x²−y²}` coordinates vanish. -/
theorem mem_T2g_iff (f : OrbitalSpace) :
    f ∈ T2g ↔ f DOrbital.dz2 = 0 ∧ f DOrbital.dx2y2 = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [t2gIncl]
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => match i with
      | 0 => f DOrbital.dxy
      | 1 => f DOrbital.dxz
      | 2 => f DOrbital.dyz, ?_⟩
    ext o
    cases o <;> simp [t2gIncl, h1, h2]

/-- Coordinate characterization of `E_g`: a coefficient vector lies in `E_g`
exactly when its `d_xy`, `d_xz`, and `d_yz` coordinates vanish. -/
theorem mem_Eg_iff (f : OrbitalSpace) :
    f ∈ Eg ↔ f DOrbital.dxy = 0 ∧ f DOrbital.dxz = 0 ∧ f DOrbital.dyz = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [egIncl]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => match i with
      | 0 => f DOrbital.dz2
      | 1 => f DOrbital.dx2y2, ?_⟩
    ext o
    cases o <;> simp [egIncl, h1, h2, h3]

/-- Simplification form of `mem_T2g_iff`. -/
@[simp] theorem mem_T2g {f : OrbitalSpace} :
    f ∈ T2g ↔ f DOrbital.dz2 = 0 ∧ f DOrbital.dx2y2 = 0 := mem_T2g_iff f

/-- Simplification form of `mem_Eg_iff`. -/
@[simp] theorem mem_Eg {f : OrbitalSpace} :
    f ∈ Eg ↔ f DOrbital.dxy = 0 ∧ f DOrbital.dxz = 0 ∧ f DOrbital.dyz = 0 :=
  mem_Eg_iff f

/-- `T_{2g}` is exactly the span of the three real d orbitals `d_xy`, `d_xz`,
`d_yz`, matching the theory card's definition. -/
theorem T2g_eq_span :
    T2g = Submodule.span ℝ
      {orbitalBasis DOrbital.dxy, orbitalBasis DOrbital.dxz, orbitalBasis DOrbital.dyz} := by
  apply le_antisymm
  · intro f hf
    have hf' : f DOrbital.dz2 = 0 ∧ f DOrbital.dx2y2 = 0 := mem_T2g.mp hf
    have hfeq : f = f DOrbital.dxy • orbitalBasis DOrbital.dxy +
        f DOrbital.dxz • orbitalBasis DOrbital.dxz +
        f DOrbital.dyz • orbitalBasis DOrbital.dyz := by
      ext o
      cases o <;> simp [orbitalBasis, hf'.1, hf'.2]
    rw [hfeq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [mem_T2g, orbitalBasis]

/-- `E_g` is exactly the span of the two real d orbitals `d_{z²}` and
`d_{x²−y²}`, matching the theory card's definition. -/
theorem Eg_eq_span :
    Eg = Submodule.span ℝ
      {orbitalBasis DOrbital.dz2, orbitalBasis DOrbital.dx2y2} := by
  apply le_antisymm
  · intro f hf
    have hf' : f DOrbital.dxy = 0 ∧ f DOrbital.dxz = 0 ∧ f DOrbital.dyz = 0 := mem_Eg.mp hf
    have hfeq : f = f DOrbital.dz2 • orbitalBasis DOrbital.dz2 +
        f DOrbital.dx2y2 • orbitalBasis DOrbital.dx2y2 := by
      ext o
      cases o <;> simp [orbitalBasis, hf'.1, hf'.2.1, hf'.2.2]
    rw [hfeq]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [mem_Eg, orbitalBasis]

/-- `T_{2g}` is invariant under the octahedral potential. -/
theorem octahedralPotential_mem_T2g (ε_t ε_e : ℝ) {f : OrbitalSpace}
    (hf : f ∈ T2g) : octahedralPotential ε_t ε_e f ∈ T2g := by
  rw [mem_T2g] at hf ⊢
  constructor <;> simp [hf.1, hf.2]

/-- `E_g` is invariant under the octahedral potential. -/
theorem octahedralPotential_mem_Eg (ε_t ε_e : ℝ) {f : OrbitalSpace}
    (hf : f ∈ Eg) : octahedralPotential ε_t ε_e f ∈ Eg := by
  rw [mem_Eg] at hf ⊢
  rcases hf with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3]

/-- The octahedral potential acts as the scalar `ε_t` on `T_{2g}`:
`V_o|_{T_{2g}} = ε_t I_3` in the card's notation. -/
theorem octahedralPotential_eq_t2g (ε_t ε_e : ℝ) {f : OrbitalSpace}
    (hf : f ∈ T2g) : octahedralPotential ε_t ε_e f = ε_t • f := by
  rw [mem_T2g] at hf
  ext o
  cases o <;> simp [hf.1, hf.2]

/-- The octahedral potential acts as the scalar `ε_e` on `E_g`:
`V_o|_{E_g} = ε_e I_2` in the card's notation. -/
theorem octahedralPotential_eq_eg (ε_t ε_e : ℝ) {f : OrbitalSpace}
    (hf : f ∈ Eg) : octahedralPotential ε_t ε_e f = ε_e • f := by
  rw [mem_Eg] at hf
  rcases hf with ⟨h1, h2, h3⟩
  ext o
  cases o <;> simp [h1, h2, h3]

/-! ## Dimensions, complements, and the general trace theorem -/

/-- The `T_{2g}` subspace has dimension 3. -/
theorem finrank_T2g : Module.finrank ℝ T2g = 3 := by
  unfold T2g
  rw [LinearMap.finrank_range_of_inj t2gIncl_injective]
  simp

/-- The `E_g` subspace has dimension 2. -/
theorem finrank_Eg : Module.finrank ℝ Eg = 2 := by
  unfold Eg
  rw [LinearMap.finrank_range_of_inj egIncl_injective]
  simp

/-- The five d-orbital labels form a five-element type. -/
theorem card_DOrbital : Fintype.card DOrbital = 5 := rfl

/-- The five-dimensional d-orbital space has dimension 5. -/
theorem orbitalSpace_finrank : Module.finrank ℝ OrbitalSpace = 5 := by
  rw [Module.finrank_fintype_fun_eq_card, card_DOrbital]

/-- `T_{2g}` and `E_g` form a direct-sum decomposition of the five-dimensional
d-orbital space. -/
theorem isCompl_T2g_Eg : IsCompl T2g Eg where
  disjoint := by
    rw [disjoint_iff_inf_le]
    intro f hf
    rw [Submodule.mem_inf] at hf
    rcases hf with ⟨hfT, hfE⟩
    rw [mem_T2g] at hfT
    rw [mem_Eg] at hfE
    rw [Submodule.mem_bot]
    ext o
    cases o <;> simp [hfT.1, hfT.2, hfE.1, hfE.2.1, hfE.2.2]
  codisjoint := by
    rw [codisjoint_iff_le_sup]
    intro f hf
    rw [Submodule.mem_sup]
    refine ⟨fun o => match o with
      | DOrbital.dxy => f o
      | DOrbital.dxz => f o
      | DOrbital.dyz => f o
      | DOrbital.dz2 => 0
      | DOrbital.dx2y2 => 0, ?_, fun o => match o with
      | DOrbital.dxy => 0
      | DOrbital.dxz => 0
      | DOrbital.dyz => 0
      | DOrbital.dz2 => f o
      | DOrbital.dx2y2 => f o, ?_, ?_⟩
    · rw [mem_T2g]
      simp
    · rw [mem_Eg]
      simp
    · ext o
      cases o <;> simp

/-- General trace theorem: if a finite-dimensional real vector space is the
direct sum of two subspaces `T` and `E`, and a linear operator `A` acts as the
scalar `ε_T` on `T` and as the scalar `ε_E` on `E`, then its trace is
`dim(T) ε_T + dim(E) ε_E`.  This is the operator-level content of the
degeneracy-weighted barycenter. -/
theorem trace_eq_of_isCompl_eigenspaces
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T E : Submodule ℝ V) (h : IsCompl T E)
    (ε_T ε_E : ℝ) (A : V →ₗ[ℝ] V)
    (hA_T : ∀ x ∈ T, A x = ε_T • x)
    (hA_E : ∀ y ∈ E, A y = ε_E • y) :
    LinearMap.trace ℝ V A =
      (Module.finrank ℝ T : ℝ) * ε_T + (Module.finrank ℝ E : ℝ) * ε_E := by
  set e := Submodule.prodEquivOfIsCompl T E h
  have hconj : e.symm.conj A =
      LinearMap.prodMap (ε_T • LinearMap.id) (ε_E • LinearMap.id) := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    simp only [LinearEquiv.symm_conj_apply, LinearEquiv.coe_coe, LinearMap.comp_apply,
      LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
    change e.symm (A (e (x, y))) = (ε_T • x, ε_E • y)
    have he : e (x, y) = (x : V) + (y : V) := rfl
    rw [he, map_add, hA_T x x.2, hA_E y y.2]
    have hsymm : e.symm (ε_T • (x : V) + ε_E • (y : V)) =
        (ε_T • x, ε_E • y) := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    exact hsymm
  rw [← LinearMap.trace_conj' A e.symm, hconj, LinearMap.trace_prodMap']
  simp only [map_smul, LinearMap.trace_id, smul_eq_mul]
  ring

/-- The trace of the octahedral potential over the five-dimensional d-orbital
space, computed in the standard d-orbital basis: three `T_{2g}` entries equal
to `ε_t` and two `E_g` entries equal to `ε_e`. -/
theorem octahedralPotential_trace (ε_t ε_e : ℝ) :
    LinearMap.trace ℝ OrbitalSpace (octahedralPotential ε_t ε_e) =
      3 * ε_t + 2 * ε_e := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ DOrbital)]
  have hdiag : LinearMap.toMatrix (Pi.basisFun ℝ DOrbital) (Pi.basisFun ℝ DOrbital)
      (octahedralPotential ε_t ε_e) = Matrix.diagonal (fun o => match o with
        | DOrbital.dxy | DOrbital.dxz | DOrbital.dyz => ε_t
        | DOrbital.dz2 | DOrbital.dx2y2 => ε_e) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases i <;> cases j <;> simp [Pi.basisFun_apply]
  rw [hdiag, Matrix.trace_diagonal]
  rw [show (Finset.univ : Finset DOrbital) =
      {DOrbital.dxy, DOrbital.dxz, DOrbital.dyz, DOrbital.dz2, DOrbital.dx2y2} from rfl]
  simp
  ring

/-- The same trace identity obtained from the general direct-sum eigenspace
theorem, using `dim T_{2g} = 3` and `dim E_g = 2`. -/
theorem octahedralPotential_trace_via_eigenspaces (ε_t ε_e : ℝ) :
    LinearMap.trace ℝ OrbitalSpace (octahedralPotential ε_t ε_e) =
      3 * ε_t + 2 * ε_e := by
  rw [trace_eq_of_isCompl_eigenspaces T2g Eg isCompl_T2g_Eg ε_t ε_e
    (octahedralPotential ε_t ε_e)
    (fun x hx => octahedralPotential_eq_t2g ε_t ε_e hx)
    (fun y hy => octahedralPotential_eq_eg ε_t ε_e hy),
    finrank_T2g, finrank_Eg]
  norm_num

/-- The sphericalized-field operator `ε_b • id` has trace `5 ε_b` on the
five-dimensional d-orbital space. -/
theorem sphericalFieldPotential_trace (ε_b : ℝ) :
    LinearMap.trace ℝ OrbitalSpace (sphericalFieldPotential ε_b) = 5 * ε_b := by
  unfold sphericalFieldPotential
  rw [LinearMap.map_smul]
  simp [LinearMap.trace_id, card_DOrbital]
  ring

/-! ## Barycenter rule, trace conservation, and the level shifts -/

/-- The barycenter rule is equivalent to the trace condition
`tr(V_o) = 5 ε_b`: the octahedral potential and the sphericalized-field
operator have the same trace over the five d orbitals. -/
theorem barycenterRule_iff_trace (ε_t ε_e ε_b : ℝ) :
    barycenterRule ε_t ε_e ε_b ↔
      LinearMap.trace ℝ OrbitalSpace (octahedralPotential ε_t ε_e) = 5 * ε_b := by
  unfold barycenterRule
  rw [octahedralPotential_trace]

/-- The barycenter rule `3 ε_t + 2 ε_e = 5 ε_b` is equivalent to the two level
shift formulas `ε_t = ε_b − (2/5) Δ_o` and `ε_e = ε_b + (3/5) Δ_o`, where
`Δ_o = ε_e − ε_t`. -/
theorem barycenterRule_iff_shifts (ε_t ε_e ε_b : ℝ) :
    barycenterRule ε_t ε_e ε_b ↔
      (ε_t = ε_b - (2 / 5) * splittingParameter ε_t ε_e ∧
       ε_e = ε_b + (3 / 5) * splittingParameter ε_t ε_e) := by
  unfold barycenterRule splittingParameter
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

/-- The barycenter rule is also equivalent to the value of the
degeneracy-weighted barycenter energy being `ε_b`. -/
theorem barycenterRule_iff_barycenterEnergy (ε_t ε_e ε_b : ℝ) :
    barycenterRule ε_t ε_e ε_b ↔ barycenterEnergy ε_t ε_e = ε_b := by
  unfold barycenterRule barycenterEnergy
  constructor <;> intro h <;> linarith

/-- The barycenter rule implies the degeneracy-weighted sum of the level
shifts vanishes. -/
theorem weighted_shift_sum_zero {ε_t ε_e ε_b : ℝ}
    (h : barycenterRule ε_t ε_e ε_b) :
    3 * (ε_t - ε_b) + 2 * (ε_e - ε_b) = 0 := by
  unfold barycenterRule at h
  linarith

/-- Under the barycenter rule, the `T_{2g}` level is displaced below the
barycenter by `(2/5) Δ_o`. -/
theorem t2g_shift_relative {ε_t ε_e ε_b : ℝ}
    (h : barycenterRule ε_t ε_e ε_b) :
    ε_t - ε_b = -(2 / 5) * splittingParameter ε_t ε_e := by
  have hsh := (barycenterRule_iff_shifts ε_t ε_e ε_b).mp h
  linarith [hsh.1]

/-- Under the barycenter rule, the `E_g` level is displaced above the
barycenter by `(3/5) Δ_o`. -/
theorem eg_shift_relative {ε_t ε_e ε_b : ℝ}
    (h : barycenterRule ε_t ε_e ε_b) :
    ε_e - ε_b = (3 / 5) * splittingParameter ε_t ε_e := by
  have hsh := (barycenterRule_iff_shifts ε_t ε_e ε_b).mp h
  linarith [hsh.2]

/-- Positivity of the splitting parameter is equivalent to `ε_t < ε_e`. -/
theorem splittingParameter_pos_iff (ε_t ε_e : ℝ) :
    0 < splittingParameter ε_t ε_e ↔ ε_t < ε_e := by
  unfold splittingParameter
  constructor <;> intro h <;> linarith

/-- The barycenter energy equals one fifth of the trace of the octahedral
potential. -/
theorem barycenterEnergy_eq_trace_div (ε_t ε_e : ℝ) :
    barycenterEnergy ε_t ε_e =
      (LinearMap.trace ℝ OrbitalSpace (octahedralPotential ε_t ε_e)) / 5 := by
  unfold barycenterEnergy
  rw [octahedralPotential_trace]

/-- Under the barycenter rule, the energy `ε_t < ε_b < ε_e` ordering follows
from `Δ_o > 0`. -/
theorem shifts_and_order_of_barycenterRule {ε_t ε_e ε_b : ℝ}
    (hΔ : 0 < splittingParameter ε_t ε_e)
    (h : barycenterRule ε_t ε_e ε_b) :
    ε_t = ε_b - (2 / 5) * splittingParameter ε_t ε_e ∧
    ε_e = ε_b + (3 / 5) * splittingParameter ε_t ε_e ∧
    ε_t < ε_b ∧ ε_b < ε_e := by
  have hsh := (barycenterRule_iff_shifts ε_t ε_e ε_b).mp h
  unfold splittingParameter at hΔ
  constructor
  · exact hsh.1
  constructor
  · exact hsh.2
  constructor <;> linarith [hsh.1, hsh.2]

/-! ## Conditional barycenter-splitting theorems -/

/-- General conditional form: for any finite-dimensional real space with a
direct-sum decomposition into a 3-dimensional `T` and a 2-dimensional `E`, any
operator scalar on `T` and `E` with eigenvalues `ε_t` and `ε_e`, positive
`Δ_o = ε_e − ε_t`, and trace `5 ε_b`, the barycenter rule and the two level
shifts hold. -/
theorem main_barycenter_splitting_general
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T E : Submodule ℝ V) (hcompl : IsCompl T E)
    (hT : Module.finrank ℝ T = 3) (hE : Module.finrank ℝ E = 2)
    (A : V →ₗ[ℝ] V) (ε_t ε_e ε_b : ℝ)
    (hT_eig : ∀ x ∈ T, A x = ε_t • x)
    (hE_eig : ∀ y ∈ E, A y = ε_e • y)
    (hΔ : 0 < splittingParameter ε_t ε_e)
    (h_trace : LinearMap.trace ℝ V A = 5 * ε_b) :
    ε_t = ε_b - (2 / 5) * splittingParameter ε_t ε_e ∧
    ε_e = ε_b + (3 / 5) * splittingParameter ε_t ε_e ∧
    barycenterRule ε_t ε_e ε_b ∧
    ε_t < ε_b ∧ ε_b < ε_e := by
  have ht := trace_eq_of_isCompl_eigenspaces T E hcompl ε_t ε_e A hT_eig hE_eig
  rw [hT, hE] at ht
  norm_num at ht
  have hrule : barycenterRule ε_t ε_e ε_b := by
    unfold barycenterRule
    rw [ht] at h_trace
    linarith
  have h := shifts_and_order_of_barycenterRule hΔ hrule
  exact ⟨h.1, h.2.1, hrule, h.2.2.1, h.2.2.2⟩

/-- The main theorem of the artifact.  In the five-orbital octahedral model,
with the splitting parameter `Δ_o = ε_e − ε_t > 0` and the trace conservation
condition `tr(V_o) = 5 ε_b` (the degeneracy-weighted barycenter conservation),
the barycenter rule and the two level shifts hold, and the `T_{2g}` level lies
below `ε_b` while the `E_g` level lies above it. -/
theorem main_barycenter_splitting (ε_t ε_e ε_b : ℝ)
    (hΔ : 0 < splittingParameter ε_t ε_e)
    (h_trace : LinearMap.trace ℝ OrbitalSpace (octahedralPotential ε_t ε_e) = 5 * ε_b) :
    ε_t = ε_b - (2 / 5) * splittingParameter ε_t ε_e ∧
    ε_e = ε_b + (3 / 5) * splittingParameter ε_t ε_e ∧
    barycenterRule ε_t ε_e ε_b ∧
    ε_t < ε_b ∧ ε_b < ε_e := by
  have hrule : barycenterRule ε_t ε_e ε_b :=
    (barycenterRule_iff_trace ε_t ε_e ε_b).mpr h_trace
  have h := shifts_and_order_of_barycenterRule hΔ hrule
  exact ⟨h.1, h.2.1, hrule, h.2.2.1, h.2.2.2⟩

/-- The operator-level symmetry assertion of the card: the five-dimensional
d-orbital space splits as the direct sum of the 3-dimensional `T_{2g}` and the
2-dimensional `E_g` subspace, the octahedral potential acts as `ε_t` on
`T_{2g}` and `ε_e` on `E_g`, and its trace is `3 ε_t + 2 ε_e`. -/
theorem octahedralPotential_spectral_structure (ε_t ε_e : ℝ) :
    (∀ f ∈ T2g, octahedralPotential ε_t ε_e f = ε_t • f) ∧
    (∀ f ∈ Eg, octahedralPotential ε_t ε_e f = ε_e • f) ∧
    IsCompl T2g Eg ∧
    Module.finrank ℝ T2g = 3 ∧
    Module.finrank ℝ Eg = 2 ∧
    LinearMap.trace ℝ OrbitalSpace (octahedralPotential ε_t ε_e) = 3 * ε_t + 2 * ε_e := by
  exact ⟨fun f hf => octahedralPotential_eq_t2g ε_t ε_e hf,
    fun f hf => octahedralPotential_eq_eg ε_t ε_e hf,
    isCompl_T2g_Eg, finrank_T2g, finrank_Eg, octahedralPotential_trace ε_t ε_e⟩

end

end CFT
