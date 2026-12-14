/-
  ChemRelation — Proofs.lean
  Proofs for the relation between TH-000062 "Mulliken Population Analysis"
  and TH-000073 "Kohn–Sham Density-Functional Theory".

  【中文】本模块证明：
  * `density_eq_double_sum`：右端 Kohn–Sham 密度在 LCAO 桥下等于
    $\sum_{\mu\nu}P_{\mu\nu}\chi_\mu\chi_\nu$；
  * `Λ_densityContribution`：每个基函数分片 $\rho_\mu$ 的布居等于
    Mulliken 对角元 $(PS)_{\mu\mu}$，即左端 `grossPopulationBasis`；
  * `sum_densityContribution`：$\sum_\mu\rho_\mu=\rho$；
  * `Λ_rho_eq_electronNumber`：$\Lambda\rho=\sum_\mu N_\mu=N$；
  * `result_core`：主关系陈述 `PopulationStatement`；
  * 具体二维见证（`Witness.B`）与旋转基可区分性见证
    （`Witness.basisRotation_values`）：同一密度与同一总电子数下，
    逐基函数布居从 $1$ 变为 $9/25$；
  * `occupiedBalance_lcao`：把右端已接受的 `KSDFT.occupied_balance`
    改写到 LCAO 密度矩阵变量。
  未使用 `sorry`/`admit`/自定义公理；未全量 `import Mathlib`。

  【English】This module proves:
  * `density_eq_double_sum`: under the LCAO bridge, the right Kohn–Sham density is
    $\sum_{\mu\nu}P_{\mu\nu}\chi_\mu\chi_\nu$;
  * `Λ_densityContribution`: the population of each basis-resolved piece $\rho_\mu$
    equals the Mulliken diagonal $(PS)_{\mu\mu}$, i.e. the left `grossPopulationBasis`;
  * `sum_densityContribution`: $\sum_\mu\rho_\mu=\rho$;
  * `Λ_rho_eq_electronNumber`: $\Lambda\rho=\sum_\mu N_\mu=N$;
  * `result_core`: the main relation statement `PopulationStatement`;
  * a concrete two-dimensional witness (`Witness.B`) and a rotated-basis
    distinguishability witness (`Witness.basisRotation_values`): with the same density
    and total electron number, the per-basis population changes from $1$ to $9/25$;
  * `occupiedBalance_lcao`: the accepted right `KSDFT.occupied_balance` rewritten in
    the LCAO density-matrix variables.
  No `sorry`/`admit`/custom axiom is used, and there is no full `import Mathlib`.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open Finset

namespace ChemRelation

variable {Basis Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Atom] [DecidableEq Atom]

namespace LCAOBridge

variable {n : ℕ} {M : Mulliken.PopulationModel Basis (Fin n) Atom}

lemma Λ_zero (B : LCAOBridge M) : B.Λ (fun _ => 0) = 0 := by
  have h := B.Λ_smul 0 (fun _ : KSDFT.Space => (0 : ℝ))
  simpa using h

lemma Λ_finset_sum (B : LCAOBridge M) {ι : Type*} (s : Finset ι)
    (f : ι → KSDFT.Space → ℝ) :
    B.Λ (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, B.Λ (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [Λ_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    have hfun : (fun x => ∑ i ∈ insert a s, f i x)
        = (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hfun, B.Λ_add, ih]

/-- 【中文】右端密度在 LCAO 桥下展开为密度矩阵的双线性形式。
[English] The right density expands, under the LCAO bridge, into the bilinear form
of the density matrix. -/
lemma density_eq_double_sum (B : LCAOBridge M) (pos : KSDFT.Space) :
    B.rho pos = ∑ μ, ∑ ν, M.densityMatrix μ ν * (B.chi μ pos * B.chi ν pos) := by
  rw [B.rho_eq, KSDFT.density]
  simp only [B.orbital_eq, Complex.normSq_ofReal]
  have hterm : ∀ i : Fin n,
      (B.amp i * ∑ μ, M.coeff μ i * B.chi μ pos) *
        (B.amp i * ∑ μ, M.coeff μ i * B.chi μ pos)
      = M.occ i * (∑ μ, M.coeff μ i * B.chi μ pos) ^ 2 := by
    intro i
    rw [← B.amp_sq i]
    ring
  simp only [hterm]
  have hsq : ∀ (i : Fin n),
      (∑ μ, M.coeff μ i * B.chi μ pos) ^ 2
        = ∑ μ, ∑ ν, (M.coeff μ i * B.chi μ pos) *
            (M.coeff ν i * B.chi ν pos) := by
    intro i
    rw [sq, Finset.sum_mul_sum]
  simp only [hsq]
  calc
    (∑ i, M.occ i * ∑ μ, ∑ ν,
        (M.coeff μ i * B.chi μ pos) * (M.coeff ν i * B.chi ν pos))
        = ∑ i, ∑ μ, ∑ ν,
            M.occ i * ((M.coeff μ i * B.chi μ pos) *
              (M.coeff ν i * B.chi ν pos)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro μ _
            rw [Finset.mul_sum]
    _ = ∑ μ, ∑ i, ∑ ν,
            M.occ i * ((M.coeff μ i * B.chi μ pos) *
              (M.coeff ν i * B.chi ν pos)) := by
            rw [Finset.sum_comm]
    _ = ∑ μ, ∑ ν, ∑ i,
            M.occ i * ((M.coeff μ i * B.chi μ pos) *
              (M.coeff ν i * B.chi ν pos)) := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            rw [Finset.sum_comm]
    _ = ∑ μ, ∑ ν, (∑ i, M.occ i * M.coeff μ i * M.coeff ν i) *
            (B.chi μ pos * B.chi ν pos) := by
            refine Finset.sum_congr rfl ?_
            intro μ _
            refine Finset.sum_congr rfl ?_
            intro ν _
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i _
            ring
    _ = ∑ μ, ∑ ν, M.densityMatrix μ ν * (B.chi μ pos * B.chi ν pos) := by
            simp [Mulliken.PopulationModel.densityMatrix, Mulliken.densityMatrixOf]

/-- 【中文】基函数分片的布居等于 Mulliken 对角元。
[English] The population of a basis-resolved piece equals the Mulliken diagonal. -/
lemma Λ_densityContribution (B : LCAOBridge M) (μ : Basis) :
    B.Λ (B.densityContribution μ) = M.psDiagonal μ := by
  unfold densityContribution
  have hfun : (fun x => B.chi μ x * ∑ ν, M.densityMatrix μ ν * B.chi ν x)
      = (fun x => ∑ ν, M.densityMatrix μ ν * (B.chi μ x * B.chi ν x)) := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ν _
    ring
  rw [hfun, Λ_finset_sum]
  have hterm : ∀ ν, B.Λ (fun x => M.densityMatrix μ ν * (B.chi μ x * B.chi ν x))
      = M.densityMatrix μ ν * M.overlap μ ν := by
    intro ν
    rw [B.Λ_smul, B.Λ_chi]
  simp only [hterm]
  unfold Mulliken.PopulationModel.psDiagonal Mulliken.psDiagonalOf
  simp only [Mulliken.PopulationModel.densityMatrix, Mulliken.densityMatrixOf]
  refine Finset.sum_congr rfl ?_
  intro ν _
  rw [M.overlap_symm ν μ]

/-- 【中文】所有基函数分片逐点加起来就是右端密度。
[English] The basis-resolved pieces sum pointwise to the right density. -/
lemma sum_densityContribution (B : LCAOBridge M) (x : KSDFT.Space) :
    (∑ μ, B.densityContribution μ x) = B.rho x := by
  rw [density_eq_double_sum B x]
  refine Finset.sum_congr rfl ?_
  intro μ _
  unfold densityContribution
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ν _
  ring

/-- 【中文】布居泛函在右端密度上取值等于左端电子数。
[English] The population functional evaluated on the right density equals the
left electron number. -/
lemma Λ_rho_eq_electronNumber (B : LCAOBridge M) :
    B.Λ B.rho = M.electronNumber := by
  have hrho : B.rho = (fun x => ∑ μ, B.densityContribution μ x) := by
    funext x
    exact (sum_densityContribution B x).symm
  rw [hrho, Λ_finset_sum]
  calc
    (∑ μ, B.Λ (B.densityContribution μ)) = ∑ μ, M.psDiagonal μ := by
      refine Finset.sum_congr rfl ?_
      intro μ _
      exact Λ_densityContribution B μ
    _ = M.electronNumber := M.sum_psDiagonal_eq_electronNumber

/-- 【中文】总量一致：右端密度的布居泛函值等于左端 Mulliken 总布居。
[English] Total agreement: the population-functional value of the right density
equals the left Mulliken total population. -/
theorem total_population_agreement (B : LCAOBridge M) :
    B.Λ B.rho = ∑ μ, M.grossPopulationBasis μ := by
  calc
    B.Λ B.rho = M.electronNumber := Λ_rho_eq_electronNumber B
    _ = ∑ μ, M.grossPopulationBasis μ :=
      (M.sum_grossPopulationBasis_eq_electronNumber).symm

/-- 【中文】主关系陈述的核心证明。
[English] Core proof of the main relation statement. -/
theorem result_core (B : LCAOBridge M) : PopulationStatement B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ
    rw [← M.psDiagonal_eq_grossPopulationBasis μ]
    exact (Λ_densityContribution B μ).symm
  · intro x
    exact sum_densityContribution B x
  · exact Λ_rho_eq_electronNumber B
  · exact M.sum_grossPopulationBasis_eq_electronNumber
  · exact M.sum_atomPopulation_eq_electronNumber
  · exact M.sum_netCharge_eq

end LCAOBridge

namespace Witness

open KSDFT

/-- 【中文】见证点 $p=0$。 [English] Witness point $p=0$. -/
noncomputable def p : KSDFT.Space := 0

/-- 【中文】见证点 $q=(1,0,0)$。 [English] Witness point $q=(1,0,0)$. -/
noncomputable def q : KSDFT.Space := fun i => if i = 0 then 1 else 0

lemma p_ne_q : p ≠ q := by
  intro h
  have h0 := congrFun h 0
  simp [p, q] at h0

lemma q_ne_p : q ≠ p := fun h => p_ne_q h.symm

/-- 【中文】点 $p$ 的指示函数。 [English] Indicator function of $p$. -/
noncomputable def chi0 : KSDFT.Space → ℝ := fun x => if x = p then 1 else 0

/-- 【中文】点 $q$ 的指示函数。 [English] Indicator function of $q$. -/
noncomputable def chi1 : KSDFT.Space → ℝ := fun x => if x = q then 1 else 0

lemma chi0_p : chi0 p = 1 := by simp [chi0]
lemma chi0_q : chi0 q = 0 := by
  have h : q ≠ p := fun hq => p_ne_q hq.symm
  simp [chi0, h]
lemma chi1_p : chi1 p = 0 := by simp [chi1, p_ne_q]
lemma chi1_q : chi1 q = 1 := by simp [chi1]

/-- 【中文】两基函数：$\chi_0,\chi_1$。 [English] Two basis functions: $\chi_0,\chi_1$. -/
noncomputable def chi : Fin 2 → KSDFT.Space → ℝ :=
  fun μ => if μ = 0 then chi0 else chi1

/-- 【中文】在两点的计数布居泛函 $\Lambda f=f(p)+f(q)$。
[English] Counting population functional at the two points, $\Lambda f=f(p)+f(q)$. -/
noncomputable def Lambda (f : KSDFT.Space → ℝ) : ℝ := f p + f q

lemma Lambda_add (f g : KSDFT.Space → ℝ) :
    Lambda (fun x => f x + g x) = Lambda f + Lambda g := by
  simp [Lambda]
  ring

lemma Lambda_smul (a : ℝ) (f : KSDFT.Space → ℝ) :
    Lambda (fun x => a * f x) = a * Lambda f := by
  simp [Lambda]
  ring

/-- 【中文】单位重叠矩阵。 [English] Unit overlap matrix. -/
noncomputable def overlap : Fin 2 → Fin 2 → ℝ := fun μ ν => if μ = ν then 1 else 0

lemma Lambda_chi : ∀ μ ν, Lambda (fun x => chi μ x * chi ν x) = overlap μ ν := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Lambda, chi, chi0, chi1, p_ne_q, q_ne_p, overlap]

noncomputable def coeff : Fin 2 → Fin 1 → ℝ := fun μ _ => if μ = 0 then 1 else 0
noncomputable def occ : Fin 1 → ℝ := fun _ => 1

/-- 【中文】二维两原子单轨道见证模型。 [English] Two-basis, two-atom, one-orbital witness model. -/
noncomputable def M : Mulliken.PopulationModel (Fin 2) (Fin 1) (Fin 2) where
  coeff := coeff
  occ := occ
  overlap := overlap
  atomOf := id
  nuclearCharge := fun _ => 1
  overlap_symm := by
    intro μ ν
    unfold overlap
    by_cases h : μ = ν
    · subst h
      simp
    · have h' : ν ≠ μ := fun h' => h h'.symm
      simp [h, h']
  overlap_diag := by
    intro μ
    simp [overlap]
  orbital_normalized := by
    intro i
    fin_cases i
    simp [coeff, overlap]
  occ_nonneg := by
    intro i
    norm_num [occ]

noncomputable def orbital : Fin 1 → KSDFT.Orbital := fun _ x => (chi0 x : ℂ)

/-- 【中文】见证桥实例。 [English] Witness bridge instance. -/
noncomputable def B : LCAOBridge M where
  chi := chi
  amp := fun _ => 1
  amp_sq := by
    intro i
    simp [M, occ]
  orbital := orbital
  orbital_eq := by
    intro i pos
    fin_cases i
    simp [orbital, M, coeff, chi, chi0]
  Λ := Lambda
  Λ_add := Lambda_add
  Λ_smul := Lambda_smul
  Λ_chi := Lambda_chi
  rho := KSDFT.density orbital
  rho_eq := rfl

lemma rho_p : B.rho p = 1 := by
  change KSDFT.density orbital p = 1
  simp [KSDFT.density, orbital, chi0_p]

lemma rho_q : B.rho q = 0 := by
  change KSDFT.density orbital q = 0
  simp [KSDFT.density, orbital, chi0_q]

lemma Lambda_rho : B.Λ B.rho = 1 := by
  change B.rho p + B.rho q = 1
  rw [rho_p, rho_q]
  norm_num

lemma gross_zero : M.grossPopulationBasis 0 = 1 := by
  rw [Mulliken.PopulationModel.grossPopulationBasis, Mulliken.grossPopulationBasisOf]
  simp only [M]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2))]
  rw [Fin.sum_univ_two]
  simp [coeff, occ, overlap]

lemma gross_one : M.grossPopulationBasis 1 = 0 := by
  rw [Mulliken.PopulationModel.grossPopulationBasis, Mulliken.grossPopulationBasisOf]
  simp only [M]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 2))]
  rw [Fin.sum_univ_two]
  simp [coeff, occ, overlap]

lemma atom_zero : M.atomPopulation 0 = 1 := by
  rw [Mulliken.PopulationModel.atomPopulation, Mulliken.atomPopulationOf]
  have hfilter : (Finset.univ.filter (fun μ : Fin 2 => (M.atomOf μ) = 0)) = {0} := by
    decide
  rw [hfilter, Finset.sum_singleton]
  exact gross_zero

lemma atom_one : M.atomPopulation 1 = 0 := by
  rw [Mulliken.PopulationModel.atomPopulation, Mulliken.atomPopulationOf]
  have hfilter : (Finset.univ.filter (fun μ : Fin 2 => (M.atomOf μ) = 1)) = {1} := by
    decide
  rw [hfilter, Finset.sum_singleton]
  exact gross_one

/-- 【中文】见证的具体数值：总布居 $1$，第一个基函数布居 $1$，第二个 $0$。
[English] Concrete witness values: total population $1$, first basis population $1$,
second $0$. -/
lemma witness_values :
    B.Λ B.rho = 1 ∧ M.grossPopulationBasis 0 = 1 ∧
    M.grossPopulationBasis 1 = 0 ∧ M.atomPopulation 0 = 1 ∧
    M.atomPopulation 1 = 0 :=
  ⟨Lambda_rho, gross_zero, gross_one, atom_zero, atom_one⟩

/-- 【中文】右端完整自洽性的一个非空实例：零拉普拉斯、常数外势 $1$、
零库仑/交换相关势、轨道能 $1$。
[English] A non-empty instance of full right self-consistency: zero Laplacian,
constant external potential $1$, zero Coulomb/exchange-correlation potentials,
orbital energy $1$. -/
theorem witness_selfConsistent :
    KSDFT.selfConsistent (fun _ => 0) (fun _ => 1) (fun _ _ => 0) (fun _ _ => 0)
      B.rho B.orbital (fun _ => 1) := by
  refine ⟨rfl, ?_⟩
  intro idx pos
  simp [KSDFT.hamiltonian, B]

/-- 【中文】旋转基 $\chi'_0=\frac35\chi_0+\frac45\chi_1$,
$\chi'_1=\frac45\chi_0-\frac35\chi_1$。
[English] Rotated basis $\chi'_0=\frac35\chi_0+\frac45\chi_1$,
$\chi'_1=\frac45\chi_0-\frac35\chi_1$. -/
noncomputable def chi2 : Fin 2 → KSDFT.Space → ℝ :=
  fun μ => if μ = 0 then
    (fun x => (3 / 5 : ℝ) * chi0 x + (4 / 5 : ℝ) * chi1 x)
  else
    (fun x => (4 / 5 : ℝ) * chi0 x - (3 / 5 : ℝ) * chi1 x)

noncomputable def coeff2 : Fin 2 → Fin 1 → ℝ :=
  fun μ _ => if μ = 0 then 3 / 5 else 4 / 5

lemma Lambda_chi2 : ∀ μ ν,
    Lambda (fun x => chi2 μ x * chi2 ν x) = overlap μ ν := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [Lambda, chi2, chi0_p, chi0_q, chi1_p, chi1_q, overlap]
  all_goals norm_num

/-- 【中文】旋转基下的同一物理模型（同一密度、同一电子数）。
[English] The same physical model in the rotated basis (same density and electron number). -/
noncomputable def M2 : Mulliken.PopulationModel (Fin 2) (Fin 1) (Fin 2) where
  coeff := coeff2
  occ := occ
  overlap := overlap
  atomOf := id
  nuclearCharge := fun _ => 1
  overlap_symm := by
    intro μ ν
    unfold overlap
    by_cases h : μ = ν
    · subst h
      simp
    · have h' : ν ≠ μ := fun h' => h h'.symm
      simp [h, h']
  overlap_diag := by
    intro μ
    simp [overlap]
  orbital_normalized := by
    intro i
    fin_cases i
    simp [coeff2, overlap, Fin.sum_univ_two]
    norm_num
  occ_nonneg := by
    intro i
    norm_num [occ]

noncomputable def B2 : LCAOBridge M2 where
  chi := chi2
  amp := fun _ => 1
  amp_sq := by
    intro i
    simp [M2, occ]
  orbital := orbital
  orbital_eq := by
    intro i pos
    fin_cases i
    by_cases hp : pos = p
    · subst hp
      simp [orbital, M2, coeff2, chi2, chi0, chi1, p_ne_q, Fin.sum_univ_two]
      norm_num
    · by_cases hq : pos = q
      · subst hq
        simp [orbital, M2, coeff2, chi2, chi0, chi1, hp, Fin.sum_univ_two]
        norm_num
      · simp [orbital, M2, coeff2, chi2, chi0, chi1, hp, hq]
  Λ := Lambda
  Λ_add := Lambda_add
  Λ_smul := Lambda_smul
  Λ_chi := Lambda_chi2
  rho := KSDFT.density orbital
  rho_eq := rfl

lemma gross2_zero : M2.grossPopulationBasis 0 = 9 / 25 := by
  rw [Mulliken.PopulationModel.grossPopulationBasis, Mulliken.grossPopulationBasisOf]
  simp only [M2]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2))]
  rw [Fin.sum_univ_two]
  simp [coeff2, occ, overlap]
  norm_num

lemma gross2_one : M2.grossPopulationBasis 1 = 16 / 25 := by
  rw [Mulliken.PopulationModel.grossPopulationBasis, Mulliken.grossPopulationBasisOf]
  simp only [M2]
  rw [Fin.sum_univ_one]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ (1 : Fin 2))]
  rw [Fin.sum_univ_two]
  simp [coeff2, occ, overlap]
  norm_num

/-- 【中文】旋转基可区分性：两个模型的 Kohn–Sham 密度相同、总电子数相同，
但基函数 0 的 Mulliken 布居从 $1$ 变为 $9/25$，故逐基函数/逐原子布居
不能由密度单独决定。
[English] Rotated-basis distinguishability: the two models have the same Kohn–Sham
density and the same total electron number, but the Mulliken population of basis
function 0 changes from $1$ to $9/25$; hence the per-basis/per-atom partition is not
determined by the density alone. -/
theorem basisRotation_values :
    B.rho = B2.rho ∧ M.electronNumber = M2.electronNumber ∧
    M.grossPopulationBasis 0 = 1 ∧ M2.grossPopulationBasis 0 = 9 / 25 := by
  refine ⟨rfl, rfl, gross_zero, gross2_zero⟩

end Witness

open scoped ComplexConjugate

/-- 【中文】把右端已接受的 `KSDFT.occupied_balance` 改写到 LCAO 密度矩阵变量。
[English] The accepted right `KSDFT.occupied_balance` rewritten in the LCAO
density-matrix variables. -/
theorem occupiedBalance_lcao {n : ℕ} {M : Mulliken.PopulationModel Basis (Fin n) Atom}
    (B : LCAOBridge M) {lap : KSDFT.Orbital → KSDFT.Orbital} {ext : KSDFT.Density}
    {vj vxc : KSDFT.Density → KSDFT.Density} {eps : Fin n → ℝ}
    (hsc : KSDFT.selfConsistent lap ext vj vxc B.rho B.orbital eps)
    (pos : KSDFT.Space) :
    (∑ idx, (eps idx : ℂ) * (Complex.normSq (B.orbital idx pos) : ℂ)) =
      (∑ idx, (-(1 / 2 : ℂ) * lap (B.orbital idx) pos) * conj (B.orbital idx pos)) +
      ((ext pos + vj B.rho pos + vxc B.rho pos : ℝ) : ℂ) *
        (∑ μ, ∑ ν, M.densityMatrix μ ν * (B.chi μ pos * B.chi ν pos)) := by
  have h := KSDFT.occupied_balance (lap := lap) (ext := ext) (vj := vj)
    (vxc := vxc) (rho := B.rho) (orb := B.orbital) (eps := eps) hsc pos
  rw [h]
  rw [LCAOBridge.density_eq_double_sum B pos]

end ChemRelation
