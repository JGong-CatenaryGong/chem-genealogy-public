/-
  ChemRelation — proofs for the relation between
  TH-000001 "Born–Oppenheimer Approximation" (`BO`) and
  TH-000059 "Closed-Shell Density-Matrix Formalism" (`CSDM`).

  Structure of the development:

  0. Two helpers: `star` passes through finite sums over `ℂ` (proved by
     induction so that no heavy `Mathlib` analysis module is imported), and
     the decoding of `CSDM.totalEnergy` splits into electronic and nuclear
     parts (`decode_total`).
  1. **Surface composition** (`surface_compose`): under the bridge premise
     `bridgePremise κ M n₀ D` the `BO` surface of the designated state is the
     decoded `CSDM` total molecular energy.
  2. **Gap composition** (`gap_compose`): for two bridged states the `BO` gap
     is the converted difference of the two `CSDM` electronic energies; the
     nuclear repulsion (both `BO.Model.repulsion` and `CSDM` `Vnn`) cancels.
  3. **Reality** (`electronicEnergy_real`): with Hermitian `H^core` and `F`,
     the closed-shell electronic energy is real; this uses the accepted
     `CSDM.density_matrix_hermitian_statement` (`P = P†`) and shows that the
     real-part decoding loses nothing.
  4. **Domain transfer** (`domain_mono_compose`, `crossing_compose`): the
     accepted `BO.domain_mono` and `BO.crossing_excludes` apply to the
     composed surface; in particular equal electronic energies of two bridged
     states at a relevant geometry exclude every single-surface domain.
  5. **Boundary / exclusion points**: on a one-state space the `BO`
     single-surface predicate is equivalent to positivity of the thresholds
     (`single_state_vacuous`), so a `CSDM`-only state space carries no `BO`
     content; a non-Hermitian core Hamiltonian gives a non-real energy
     (`bad_im`), so `BP-HERM` is load-bearing.
  6. **Electron number** (`electron_number_eq`): the accepted
     `CSDM.closed_shell_trace_identity` holds at every geometry with the same
     value $2m$.
  7. A concrete non-empty witness: two closed-shell states in a two-function
     basis, with electronic energies $-3$, nuclear repulsion $1$, surfaces
     $-2$, an excited state $3$ energy units higher and unit coupling.

  No forbidden proof construct is used; all theorems are closed proofs.
-/
import Definitions
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ChemRelation

open BO CSDM
open ChemLean.Kernel

universe u v w

variable {G : Type u} {S : Type v} {n m : ℕ}

/-! ### 0. Helpers / 辅助引理 -/

/-- `star` passes through finite sums over `ℂ`.  Proved by induction so that no
`Mathlib` analysis module has to be imported for it.

`star` 可穿过 `ℂ` 上的有限和；此处用归纳法直接证明，以免为此引入分析模块。 -/
lemma star_finset_sum {ι : Type w} (s : Finset ι) (f : ι → ℂ) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  have := Classical.decEq ι
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, star_add, ih]

/-- The decoded `CSDM` total molecular energy splits into the decoded electronic
energy and the decoded nuclear repulsion: this is the `CSDM` definition of
`CSDM.totalEnergy` read through `decode κ`.

解码后的 `CSDM` 总分子能量等于解码后的电子能与解码后的核排斥能之和。 -/
theorem decode_total (κ : ℝ) (D : SCFFamily G n m) (R : G) :
    (decode κ (totalEnergyAt D R)).val =
      (decode κ (electronicEnergyAt D R)).val + (decode κ (D.Vnn R)).val := by
  show κ * (electronicEnergy (densityMatrix (D.C R)) (D.H R) (D.F R) + D.Vnn R).re =
    κ * (electronicEnergy (densityMatrix (D.C R)) (D.H R) (D.F R)).re + κ * (D.Vnn R).re
  rw [Complex.add_re, mul_add]

/-! ### 1. Surface composition / 势能面组合 -/

/-- **Surface composition.**  Under the bridge premise `bridgePremise κ M n₀ D`
the `BO` surface of the designated state `n₀` at every geometry is the decoded
`CSDM` total molecular energy of the family.

**势能面组合**：在桥前提 `bridgePremise κ M n₀ D` 下，指定态 `n₀` 在每个构型处的 `BO`
势能面等于该族 `CSDM` 总分子能量的解码值。 -/
theorem surface_compose (κ : ℝ) (M : BO.Model G S) (n₀ : S) (D : SCFFamily G n m)
    (hb : bridgePremise κ M n₀ D) (R : G) :
    (BO.surface M R n₀).val = (decode κ (totalEnergyAt D R)).val := by
  obtain ⟨he, hr⟩ := hb
  have hadd : (BO.surface M R n₀).val = (M.energy R n₀).val + (M.repulsion R).val := rfl
  rw [hadd, he R, hr R, decode_total]

/-- **Gap composition.**  If two designated states `n₀` and `m₀` are bridged
to closed-shell families `D₁` and `D₂`, the `BO` gap from `n₀` to `m₀` is `κ`
times the difference of the two `CSDM` electronic energies.  The nuclear
repulsion cancels, as in the accepted `BO.gap_eq`; no distinctness of the two
states is needed here (it is needed only for the crossing exclusion).

**能隙组合**：若两个指定态 `n₀`、`m₀` 分别桥接到闭壳层族 `D₁`、`D₂`，则从 `n₀` 到 `m₀`
的 `BO` 能隙等于 `κ` 乘以两个 `CSDM` 电子能之差；核排斥能像已接受的 `BO.gap_eq`
中那样消去。此处不需要两态不同（只有交叉排除才需要）。 -/
theorem gap_compose (κ : ℝ) (M : BO.Model G S) (n₀ m₀ : S) (D₁ D₂ : SCFFamily G n m)
    (hb₁ : bridgePremise κ M n₀ D₁) (hb₂ : bridgePremise κ M m₀ D₂) (R : G) :
    (BO.gap M R n₀ m₀).val = κ * ((electronicEnergyAt D₂ R).re - (electronicEnergyAt D₁ R).re) := by
  rw [BO.gap_eq (M := M) R n₀ m₀, hb₁.1 R, hb₂.1 R]
  show κ * (electronicEnergyAt D₂ R).re - κ * (electronicEnergyAt D₁ R).re =
    κ * ((electronicEnergyAt D₂ R).re - (electronicEnergyAt D₁ R).re)
  rw [mul_sub]

/-! ### 2. Reality of the closed-shell electronic energy / 电子能的实性 -/

/-- **Reality.**  If the core-Hamiltonian and Fock matrices are Hermitian, the
closed-shell electronic energy is real.  The density matrix is Hermitian by the
accepted `CSDM.density_matrix_hermitian_statement`, without any further
assumption; conjugating `E_el = ½∑P_{νμ}(H^core_{μν}+F_{μν})` and swapping the
two summation indices returns the same expression.

**实性**：若核哈密顿矩阵与 Fock 矩阵为厄米矩阵，则闭壳层电子能为实数。由已接受的
`CSDM.density_matrix_hermitian_statement`，密度矩阵无需任何附加假设即为厄米；
对 `E_el` 取共轭并交换两个求和指标即回到原表达式。 -/
theorem electronicEnergy_real {n m : ℕ} (C : Fin n → Fin m → ℂ) (H F : Fin n → Fin n → ℂ)
    (hH : IsHermitian H) (hF : IsHermitian F) :
    (electronicEnergy (densityMatrix C) H F).im = 0 := by
  have hP : IsHermitian (densityMatrix C) := density_matrix_hermitian_statement C
  have hterm : ∀ μ ν : Fin n,
      star (densityMatrix C ν μ * (H μ ν + F μ ν)) = densityMatrix C μ ν * (H ν μ + F ν μ) := by
    intro μ ν
    calc star (densityMatrix C ν μ * (H μ ν + F μ ν))
        = (star (H μ ν) + star (F μ ν)) * star (densityMatrix C ν μ) := by
          rw [star_mul, star_add]
      _ = (H ν μ + F ν μ) * densityMatrix C μ ν := by
          rw [← hH μ ν, ← hF μ ν, hP μ ν, star_star]
      _ = densityMatrix C μ ν * (H ν μ + F ν μ) := mul_comm _ _
  have hswap : (∑ μ, ∑ ν, densityMatrix C μ ν * (H ν μ + F ν μ))
      = ∑ μ, ∑ ν, densityMatrix C ν μ * (H μ ν + F μ ν) := by
    rw [Finset.sum_comm]
  have key : star (electronicEnergy (densityMatrix C) H F) = electronicEnergy (densityMatrix C) H F := by
    rw [electronicEnergy, star_mul]
    simp only [star_finset_sum, hterm]
    rw [hswap]
    have h12 : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [h12, mul_comm]
  rw [Complex.star_def] at key
  exact Complex.conj_eq_iff_im.mp key

/-- Under `BP-HERM` the real-part decoding of the electronic energy is
lossless: the decoded value is `κ` times the (real) `CSDM` energy itself. -/
theorem decode_lossless (κ : ℝ) (D : SCFFamily G n m) (R : G) (hh : hermitianInputs D) :
    (decode κ (electronicEnergyAt D R)).val = κ * (electronicEnergyAt D R).re ∧
      electronicEnergyAt D R = ((electronicEnergyAt D R).re : ℂ) := by
  obtain ⟨hH, hF⟩ := hh R
  have him : (electronicEnergyAt D R).im = 0 :=
    electronicEnergy_real (D.C R) (D.H R) (D.F R) hH hF
  refine ⟨rfl, Complex.ext rfl ?_⟩
  rw [Complex.ofReal_im]
  exact him

/-! ### 3. Domain transfer / 单曲面域的迁移 -/

/-- The accepted `BO.domain_mono` applies verbatim to the composed surface: the
single-surface domain of the `CSDM`-built state is monotone in its thresholds. -/
theorem domain_mono_compose (κ : ℝ) (M : BO.Model G S) (n₀ : S) (D : SCFFamily G n m)
    (_hb : bridgePremise κ M n₀ D) {ε tol ε' tol' : ℝ}
    (h : BO.SingleSurface M n₀ ε tol) (hp : 0 < ε') (hg : ε' ≤ ε) (ht : tol ≤ tol') :
    BO.SingleSurface M n₀ ε' tol' :=
  BO.domain_mono h hp hg ht

/-- **Crossing exclusion in `CSDM` terms.**  If two relevant distinct bridged
states have equal closed-shell electronic energies at some geometry, their `BO`
gap vanishes there and, by the accepted `BO.crossing_excludes`, no thresholds
put `n₀` in a single-surface domain.  The nuclear repulsion plays no role.

**以 `CSDM` 表述的交叉排除**：若两个相关且不同的桥接态在某构型处闭壳层电子能相等，
则其 `BO` 能隙在该处为零；由已接受的 `BO.crossing_excludes`，任何阈值都不能使 `n₀`
属于单曲面域。核排斥能在此不起作用。 -/
theorem crossing_compose (κ : ℝ) (M : BO.Model G S) (n₀ m₀ : S) (hne : m₀ ≠ n₀)
    (D₁ D₂ : SCFFamily G n m) (hb₁ : bridgePremise κ M n₀ D₁) (hb₂ : bridgePremise κ M m₀ D₂)
    (R : G) (hr : M.relevant R n₀ m₀)
    (hdeg : electronicEnergyAt D₂ R = electronicEnergyAt D₁ R) (ε tol : ℝ) :
    ¬ BO.SingleSurface M n₀ ε tol := by
  have hgap : (BO.gap M R n₀ m₀).val = 0 := by
    rw [gap_compose κ M n₀ m₀ D₁ D₂ hb₁ hb₂ R, hdeg]
    ring
  exact BO.crossing_excludes (M := M) (n := n₀) (m := m₀) R hr hne hgap

/-! ### 4. Boundary and exclusion points / 相容性边界与排除点 -/

/-- **Single-state vacuity.**  On a one-state space the `BO` single-surface
predicate is equivalent to positivity of the two thresholds: there is no second
state to compare with, so neither gap nor coupling enters.  A state space that
contains only a `CSDM` closed-shell determinant therefore satisfies the `BO`
criterion for every positive thresholds, whatever the data are.

**单态空洞性**：在只有一个态的态空间上，`BO` 单曲面谓词等价于两个阈值为正：没有第二个
态可供比较，能隙与耦合都不出现。因此只含一个 `CSDM` 闭壳层行列式的态空间对任何正阈值
都满足 `BO` 判据，与数据无关。 -/
theorem single_state_vacuous (M : BO.Model G Unit) (ε tol : ℝ) :
    BO.SingleSurface M () ε tol ↔ 0 < ε ∧ 0 < tol := by
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, fun R m _ hne => (hne (Subsingleton.elim m ())).elim⟩

/-! ### 5. Electron number / 电子数 -/

/-- **Electron number.**  At every geometry the integrated density of the family
is $2m$, by the accepted `CSDM.closed_shell_trace_identity` applied at that
geometry; the value does not depend on the geometry.

**电子数**：在每个构型处，该族的积分密度都为 $2m$，即在该构型处应用已接受的
`CSDM.closed_shell_trace_identity`；该值与构型无关。 -/
theorem electron_number_eq (D : DensityFamily G Space n m) (R : G) :
    electronNumber D R = (2 * m : ℂ) := by
  have h := CSDM.closed_shell_trace_identity (χ := fun μ => D.chi μ R) (C := D.C R) (S := D.ovl R)
    (D.conv R) (D.normalized R)
  rw [electronNumber, h.1, h.2]

theorem electron_number_invariant (D : DensityFamily G Space n m) (R R' : G) :
    electronNumber D R = electronNumber D R' :=
  (electron_number_eq D R).trans (electron_number_eq D R').symm

/-! ### 6. Concrete witness / 具体见证 -/

/-- The first closed-shell state has electronic energy $-3$:
$P=\operatorname{diag}(2,0)$ and $H^{core}+F=\begin{pmatrix}-3&1\\1&0\end{pmatrix}$,
so $E_{el}=\tfrac12\cdot2\cdot(-3)=-3$. -/
theorem witness1_energy (R : Unit) : electronicEnergyAt witnessFamily1 R = -3 := by
  simp only [electronicEnergyAt, CSDM.electronicEnergy, witnessFamily1, Fin.sum_univ_two]
  norm_num [CSDM.densityMatrix, CSDM.witnessC, witnessH, witnessF]

/-- The second closed-shell state has electronic energy $-3$:
$P=\operatorname{diag}(0,2)$ and $H^{core}+F'=\begin{pmatrix}-3&1\\1&-3\end{pmatrix}$,
so $E_{el}=\tfrac12\cdot2\cdot(-3)=-3$. -/
theorem witness2_energy (R : Unit) : electronicEnergyAt witnessFamily2 R = -3 := by
  simp only [electronicEnergyAt, CSDM.electronicEnergy, witnessFamily2, Fin.sum_univ_two]
  norm_num [CSDM.densityMatrix, witnessC2, witnessH, witnessF2]

theorem witnessH_hermitian : IsHermitian witnessH := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessH]

theorem witnessF_hermitian : IsHermitian witnessF := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessF]

theorem witnessF2_hermitian : IsHermitian witnessF2 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [witnessF2]

theorem witness1_hermitian : hermitianInputs witnessFamily1 := fun _ =>
  ⟨witnessH_hermitian, witnessF_hermitian⟩

theorem witness2_hermitian : hermitianInputs witnessFamily2 := fun _ =>
  ⟨witnessH_hermitian, witnessF2_hermitian⟩

/-- Bridge premise holds at the regular point, with unit conversion factor. -/
theorem witnessA_bridge : bridgePremise 1 witnessModelA false witnessFamily1 := by
  refine ⟨fun R => ?_, fun R => ?_⟩
  · rw [witness1_energy]
    norm_num [witnessModelA, decode]
  · norm_num [witnessModelA, decode, witnessFamily1]

/-- Adiabatic gap at the regular point: $1-(-2)=3$. -/
theorem witnessA_gap (R : Unit) : (BO.gap witnessModelA R false true).val = 3 := by
  rw [BO.gap_eq]
  norm_num [witnessModelA]

/-- Nonadiabaticity at the regular point: $\eta=\frac{1^2}{2\cdot1}\cdot\frac{1^2}{3}=\frac16$. -/
theorem witnessA_eta (R : Unit) : BO.eta witnessModelA R false true = 1 / 6 := by
  rw [BO.eta, witnessA_gap]
  norm_num [witnessModelA]

/-- At the regular point the composed state is in the single-surface domain for
$(\varepsilon,tol)=(3,1)$, but not for $(4,1)$ (gap floor too large) and not
for $(3,\tfrac1{10})$ (coupling tolerance too small). -/
theorem witnessA_domain :
    BO.SingleSurface witnessModelA false 3 1 ∧ ¬ BO.SingleSurface witnessModelA false 4 1 ∧
      ¬ BO.SingleSurface witnessModelA false 3 (1 / 10) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · intro R m _ hm
    cases m with
    | false => exact (hm rfl).elim
    | true => rw [witnessA_gap, witnessA_eta]; exact ⟨by norm_num, by norm_num⟩
  · intro h
    have bad := (h.2.2 () true trivial (by decide)).1
    rw [witnessA_gap] at bad
    norm_num at bad
  · intro h
    have bad := (h.2.2 () true trivial (by decide)).2
    rw [witnessA_eta] at bad
    norm_num at bad

/-- Surface composition evaluated: $-3+1=-2$. -/
theorem witnessA_surface (R : Unit) : (BO.surface witnessModelA R false).val = -2 := by
  rw [surface_compose 1 witnessModelA false witnessFamily1 witnessA_bridge R, decode_total,
    witness1_energy]
  norm_num [decode, witnessFamily1]

theorem witnessS_bridge : bridgePremise 1 witnessModelS () witnessFamily1 := by
  refine ⟨fun R => ?_, fun R => ?_⟩
  · rw [witness1_energy]
    norm_num [witnessModelS, decode]
  · norm_num [witnessModelS, decode, witnessFamily1]

/-- Bridge premises hold at the crossing point for both states. -/
theorem witnessB_bridge1 : bridgePremise 1 witnessModelB false witnessFamily1 := by
  refine ⟨fun R => ?_, fun R => ?_⟩
  · rw [witness1_energy]
    norm_num [witnessModelB, decode]
  · norm_num [witnessModelB, decode, witnessFamily1]

theorem witnessB_bridge2 : bridgePremise 1 witnessModelB true witnessFamily2 := by
  refine ⟨fun R => ?_, fun R => ?_⟩
  · rw [witness2_energy]
    norm_num [witnessModelB, decode]
  · norm_num [witnessModelB, decode, witnessFamily2]

/-- At the crossing point the two electronic energies coincide, so no thresholds
give a single-surface domain. -/
theorem witnessB_excluded (ε tol : ℝ) : ¬ BO.SingleSurface witnessModelB false ε tol :=
  crossing_compose 1 witnessModelB false true (by decide) witnessFamily1 witnessFamily2
    witnessB_bridge1 witnessB_bridge2 () trivial (by simp [witness1_energy, witness2_energy]) ε tol

/-- Electron number of the density witness: $N=2m=2$ at every geometry. -/
theorem witness_density_number (R : Unit) : electronNumber witnessDensity R = 2 := by
  simpa using electron_number_eq witnessDensity R

/-- Boundary data: the electronic energy is $i$, not a real number. -/
theorem bad_energy : electronicEnergy (densityMatrix badC) badH badF = Complex.I := by
  norm_num [electronicEnergy, densityMatrix, badC, badH, badF]
  ring

/-- **Exclusion point for `BP-HERM`.**  The imaginary part of the energy is
$1\ne0$, so the real-part decoding would discard a nonzero part of the energy.

**`BP-HERM` 的排除点**：电子能的虚部为 $1\ne0$，实部解码会丢掉能量中非零的部分。 -/
theorem bad_im : (electronicEnergy (densityMatrix badC) badH badF).im = 1 := by
  rw [bad_energy]
  rfl

theorem bad_not_hermitian : ¬ IsHermitian badH := by
  intro h
  have h0 := h 0 0
  norm_num [badH, Complex.ext_iff] at h0

theorem bad_not_hermitian_inputs : ¬ hermitianInputs badFamily := by
  intro h
  exact bad_not_hermitian (h ()).1

/-- Evaluated exclusion point: the decoded electronic energy of the boundary
family is $0$ while its `CSDM` energy is $i\ne0$, so the real-part decoding is
lossy as soon as `BP-HERM` fails. -/
theorem bad_decode :
    electronicEnergyAt badFamily () = Complex.I ∧ (decode 1 (electronicEnergyAt badFamily ())).val = 0 ∧
      electronicEnergyAt badFamily () ≠ ((electronicEnergyAt badFamily ()).re : ℂ) := by
  have he : electronicEnergyAt badFamily () = Complex.I := bad_energy
  refine ⟨he, by rw [he]; simp [decode], ?_⟩
  rw [he]
  norm_num [Complex.ext_iff]

end ChemRelation
