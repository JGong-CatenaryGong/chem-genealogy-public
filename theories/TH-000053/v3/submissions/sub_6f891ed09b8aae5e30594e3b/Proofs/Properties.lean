import Proofs.Derivation

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs/Properties module / 性质模块.

  【中文】本模块证明 Fock 方程与自洽场（SCF）迭代的结构性质：
  * 本征轨道对数乘与加法的代数（`fock_smul_eigen`、`fock_add_eigen_of_eq`、
    `fock_add_not_eigen_of_ne`）；
  * SCF 宏迭代只依赖占据轨道（`scf_step_congr`）、迭代到达不动点即为自洽解
    （`selfConsistent_of_stationary`、`selfConsistent_of_stationary_all`）、自洽解在占据轨道上一致则
    仍自洽（`selfConsistent_congr`）；
  * 变分最优蕴含 Fock 方程这一桥前提的解包定理（`fock_equations_of_bridge`）。

  [English] This module proves structural properties of the Fock equations and of the self-consistent-field
  (SCF) iteration:
  * algebra of eigen-orbitals under scalar multiplication and addition (`fock_smul_eigen`,
    `fock_add_eigen_of_eq`, `fock_add_not_eigen_of_ne`);
  * an SCF macro-iteration depends only on the occupied orbitals (`scf_step_congr`), reaching a fixed point
    of the iteration yields a self-consistent solution (`selfConsistent_of_stationary`,
    `selfConsistent_of_stationary_all`), and a solution agreeing with a self-consistent one on the occupied
    orbitals is again self-consistent (`selfConsistent_congr`);
  * the unpacking theorem for the bridge premise that variational optimality implies the Fock equations
    (`fock_equations_of_bridge`).
-/

namespace HFSCF

namespace HFModel

variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}

/-! ### 本征轨道的代数 / Algebra of eigen-orbitals -/

/-- 【中文】本征方程对数乘封闭：若 $\hat{f}x=\varepsilon x$，则 $\hat{f}(cx)=\varepsilon(cx)$。

[English] The eigen-equation is closed under scalar multiplication: if $\hat{f}x=\varepsilon x$ then
$\hat{f}(cx)=\varepsilon(cx)$. -/
theorem fock_smul_eigen (M : HFModel χ ι) (orb : ι → χ) {x : χ} {ε : ℝ}
    (hx : M.fock orb x = ε • x) (c : ℝ) :
    M.fock orb (c • x) = ε • (c • x) := by
  rw [map_smul, hx, smul_comm]

/-- 【中文】简并本征值下本征轨道之和仍是本征轨道：若 $\hat{f}x=\varepsilon x$ 且
$\hat{f}y=\varepsilon y$，则 $\hat{f}(x+y)=\varepsilon(x+y)$。

[English] For a degenerate eigenvalue the sum of eigen-orbitals is again an eigen-orbital: if
$\hat{f}x=\varepsilon x$ and $\hat{f}y=\varepsilon y$ then $\hat{f}(x+y)=\varepsilon(x+y)$. -/
theorem fock_add_eigen_of_eq (M : HFModel χ ι) (orb : ι → χ) {x y : χ} {ε : ℝ}
    (hx : M.fock orb x = ε • x) (hy : M.fock orb y = ε • y) :
    M.fock orb (x + y) = ε • (x + y) := by
  rw [map_add, hx, hy, smul_add]

/-- 【中文】非简并本征值下本征轨道之和不是本征轨道：若 $\hat{f}x=\varepsilon_1 x$、
$\hat{f}y=\varepsilon_2 y$、$\varepsilon_1\neq\varepsilon_2$，且 $x$ 与 $y$ 线性无关（以
「$a\,x=b\,y$ 只在 $a=b=0$ 时成立」的形式给出），则不存在 $\mu$ 使
$\hat{f}(x+y)=\mu(x+y)$。

[English] For non-degenerate eigenvalues the sum of eigen-orbitals is not an eigen-orbital: if
$\hat{f}x=\varepsilon_1 x$, $\hat{f}y=\varepsilon_2 y$, $\varepsilon_1\neq\varepsilon_2$ and $x,y$ are
linearly independent (given in the form "$a\,x=b\,y$ only when $a=b=0$"), then no $\mu$ satisfies
$\hat{f}(x+y)=\mu(x+y)$. -/
theorem fock_add_not_eigen_of_ne (M : HFModel χ ι) (orb : ι → χ) {x y : χ} {ε₁ ε₂ : ℝ}
    (hx : M.fock orb x = ε₁ • x) (hy : M.fock orb y = ε₂ • y) (hne : ε₁ ≠ ε₂)
    (hind : ∀ a b : ℝ, a • x = b • y → a = 0 ∧ b = 0) :
    ¬ ∃ μ : ℝ, M.fock orb (x + y) = μ • (x + y) := by
  rintro ⟨μ, hμ⟩
  rw [map_add, hx, hy, smul_add] at hμ
  have hsub : (ε₁ - μ) • x = (μ - ε₂) • y := by
    rw [sub_smul, sub_smul]
    calc ε₁ • x - μ • x
        = (ε₁ • x + ε₂ • y) - (μ • x + ε₂ • y) := by abel
      _ = (μ • x + μ • y) - (μ • x + ε₂ • y) := by rw [hμ]
      _ = μ • y - ε₂ • y := by abel
  obtain ⟨h1, h2⟩ := hind (ε₁ - μ) (μ - ε₂) hsub
  exact hne (by linarith)

/-! ### SCF 迭代与自洽解 / SCF iteration and self-consistent solutions -/

/-- 【中文】自洽解的显式刻画：轨道既非零又是自身 Fock 算符的本征轨道。

[English] Explicit characterization of a self-consistent solution: each orbital is nonzero and is an
eigen-orbital of the Fock operator built from the orbitals themselves. -/
theorem isSelfConsistent_iff (M : HFModel χ ι) (orb : ι → χ) :
    M.IsSelfConsistent orb ↔
      ∀ i ∈ M.occ, orb i ≠ 0 ∧ ∃ ε : ℝ, M.fock orb (orb i) = ε • orb i :=
  Iff.rfl

/-- 【中文】`IsFockSolution` 与 `IsSelfConsistent` 在 `M.orbital` 上等价（解包定理）。

[English] `IsFockSolution` and `IsSelfConsistent` coincide on `M.orbital` (unpacking theorem). -/
theorem isFockSolution_iff_selfConsistent (M : HFModel χ ι) :
    M.IsFockSolution ↔ M.IsSelfConsistent M.orbital :=
  Iff.rfl

/-- 【中文】SCF 宏迭代只依赖占据轨道：若 `orb₁` 与 `orb` 在 `occ` 上相同，则由 `orb` 产生的
新轨道同样由 `orb₁` 产生。

[English] An SCF macro-iteration depends only on the occupied orbitals: if `orb₁` agrees with `orb` on
`occ`, the new orbitals produced from `orb` are also produced from `orb₁`. -/
theorem scf_step_congr (M : HFModel χ ι) {orb orb₁ orb' : ι → χ}
    (hstep : M.SCFStep orb orb') (h : ∀ j ∈ M.occ, orb₁ j = orb j) :
    M.SCFStep orb₁ orb' := by
  intro i hi
  obtain ⟨hne, ε, hε⟩ := hstep i hi
  have hfk : M.fock orb₁ = M.fock orb := M.fockOn_congr h
  refine ⟨hne, ε, ?_⟩
  rw [hfk]
  exact hε

/-- 【中文】迭代至自洽：若 SCF 迭代在第 `n` 步达到不动点（相邻两步轨道相同），则第 `n` 步的轨道是
自洽解，其 Fock 算符由其自身解构造。

[English] Iterating to self-consistency: if the SCF iteration reaches a fixed point at step `n` (two
consecutive steps have the same orbitals), then the orbitals at step `n` form a self-consistent solution whose
Fock operator is built from its own solutions. -/
theorem selfConsistent_of_stationary (M : HFModel χ ι) {seq : ℕ → (ι → χ)} {n : ℕ}
    (horbit : M.SCFOrbit seq) (hstat : IsStationaryAt seq n) :
    M.IsSelfConsistent (seq n) := by
  have hstep : M.SCFStep (seq n) (seq (n + 1)) := horbit n
  unfold IsStationaryAt at hstat
  rw [hstat] at hstep
  exact hstep

/-- 【中文】若 SCF 迭代从第 `n` 步起一直保持不动，则第 `n` 步是自洽解。

[English] If the SCF iteration stays stationary from step `n` onwards, then step `n` is a self-consistent
solution. -/
theorem selfConsistent_of_stationary_all (M : HFModel χ ι) {seq : ℕ → (ι → χ)} {n : ℕ}
    (horbit : M.SCFOrbit seq) (hstat : ∀ m : ℕ, n ≤ m → IsStationaryAt seq m) :
    M.IsSelfConsistent (seq n) :=
  M.selfConsistent_of_stationary horbit (hstat n le_rfl)

/-- 【中文】自洽解在占据轨道上一致则仍自洽：Fock 算符只依赖占据轨道，故一致的两组轨道给出同一个算符。

[English] A solution agreeing with a self-consistent one on the occupied orbitals is again self-consistent:
the Fock operator depends only on the occupied orbitals, so agreeing assignments give the same operator. -/
theorem selfConsistent_congr (M : HFModel χ ι) {orb orb' : ι → χ}
    (hsc : M.IsSelfConsistent orb) (h : ∀ j ∈ M.occ, orb' j = orb j) :
    M.IsSelfConsistent orb' := by
  intro i hi
  obtain ⟨hne, ε, hε⟩ := hsc i hi
  have hfk : M.fock orb' = M.fock orb := M.fockOn_congr h
  refine ⟨?_, ε, ?_⟩
  · rw [h i hi]
    exact hne
  · rw [hfk, h i hi]
    exact hε

/-- 【中文】自洽解对应的 Fock 算符在占据轨道一致时相同（`selfConsistent_congr` 的算符层陈述）。

[English] Two assignments agreeing on the occupied orbitals give the same Fock operator (the operator-level
statement behind `selfConsistent_congr`). -/
theorem fock_congr_of_occ_eq (M : HFModel χ ι) {orb orb' : ι → χ}
    (h : ∀ j ∈ M.occ, orb' j = orb j) :
    M.fock orb' = M.fock orb :=
  M.fockOn_congr h

/-- 【中文】常值迭代轨道：自洽解本身给出每一步都不动的 SCF 迭代。

[English] Constant iteration orbit: a self-consistent solution itself gives an SCF iteration that is
stationary at every step. -/
theorem scfOrbit_const_of_selfConsistent (M : HFModel χ ι) {orb : ι → χ}
    (hsc : M.IsSelfConsistent orb) : M.SCFOrbit (fun _ : ℕ => orb) :=
  fun _ => hsc

/-! ### 桥前提的解包 / Unpacking the bridge premise -/

/-- 【中文】桥前提的解包定理：若 HF 行列式变分最优，且接受「变分最优蕴含 Fock 方程」这一桥前提，则占据
自旋轨道满足 Fock 方程。

[English] Unpacking theorem for the bridge premise: if the HF determinant is variationally optimal and the
bridge premise "variational optimality implies the Fock equations" is accepted, then the occupied spin-orbitals
satisfy the Fock equations. -/
theorem fock_equations_of_bridge (M : HFModel χ ι) (B : VariationalFockBridge M)
    (hopt : M.IsHFOptimal) : M.IsFockSolution :=
  B.optimal_implies_fock hopt

end HFModel

end HFSCF
