/-
TH-000089 (WESEL) — 汇总主定理、内核接口与非平凡性检查 /
Assembled main theorems, the kernel interface, and nontriviality checks.

* `WESEL.wignerEckart_selection_rules` — 角动量部分的主定理：把卡片的因子化、三角形条件、
  $M'=M+q$、$k=1$ 的 $\Delta J$/$\Delta M$、$J=0\to J'=0$ 禁戒以及 $k=0$ 的 $J'=J$
  收进一个合取式。The main theorem for the angular-momentum half: it collects the
  factorization, the triangle condition, $M'=M+q$, the $k=1$ rules, the $0\to0$
  prohibition and the $k=0$ rule into one conjunction.
* `WESEL.electricDipole_parity_rule` — 宇称部分的主定理：同宇称禁戒与宇称翻转。
  The main theorem for the parity half: same-parity prohibition and parity flip.
* `WESEL.angularSelectionInterface` — 内核 `ChemLean.Kernel.SelectionRuleInterface`
  的实例，把选择定则登记为可复用的关系接口。
  An instance of the kernel `SelectionRuleInterface`, registering the selection rule as a
  reusable relation interface.
* `WESEL.toyModel` 及具体求值 — 非平凡性检查：模型可满足、允许通道确有非零矩阵元。
  The toy model and its concrete evaluations: nontriviality checks that the hypotheses are
  satisfiable and that allowed channels are genuinely nonvanishing.
-/
import Statements

open scoped InnerProductSpace ComplexInnerProductSpace

namespace WESEL

/-! ### 主定理（角动量部分） / Main theorem (angular-momentum part) -/

/-- 角动量部分的主定理。对任意 Wigner–Eckart 模型 `T`：

1. 若 $\langle J'M'|T_q^{(k)}|JM\rangle\ne0$，则 $M'=M+q$、$|J-J'|\le k\le J+J'$，
   且约化矩阵元 $\langle J'\|T^{(k)}\|J\rangle\ne0$；
2. 若电偶极矩阵元（$k=1$，偏振分量 `d`）非零，则 $\Delta J\in\{-1,0,+1\}$ 且
   $\Delta M\in\{+1,0,-1\}$；
3. $J=0\to J'=0$ 的电偶极跃迁恒为零；
4. 从 $J=0$ 出发的电偶极跃迁只能到达 $J'=1$；
5. $k=0$ 的标量算符不改变 $J$。

The main theorem for the angular-momentum half, for any Wigner–Eckart model `T`: a
nonvanishing matrix element forces $M'=M+q$, the triangle condition and a nonvanishing
reduced element; a nonvanishing electric-dipole matrix element forces
$\Delta J\in\{-1,0,+1\}$ and $\Delta M\in\{+1,0,-1\}$; the $0\to0$ dipole transition
vanishes; a dipole transition out of $J=0$ reaches only $J'=1$; and a rank-`0` scalar
operator preserves `J`. -/
theorem wignerEckart_selection_rules (T : SphericalTensorModel) :
    (∀ (ψ ψ' : AngularState) (k : ℕ) (q : ℤ), T.matrixElement ψ' k q ψ ≠ 0 →
        ψ'.M = ψ.M + q ∧ TriangleAllowed k ψ ψ' ∧ T.reduced ψ'.J ψ.J k ≠ 0) ∧
    (∀ (ψ ψ' : AngularState) (d : DipoleComponent), T.matrixElement ψ' 1 d.q ψ ≠ 0 →
        (ψ'.J = ψ.J - 1 ∨ ψ'.J = ψ.J ∨ ψ'.J = ψ.J + 1) ∧
        (ψ'.M = ψ.M + 1 ∨ ψ'.M = ψ.M ∨ ψ'.M = ψ.M - 1)) ∧
    (∀ (ψ ψ' : AngularState) (q : ℤ), ψ.J = 0 → ψ'.J = 0 →
        T.matrixElement ψ' 1 q ψ = 0) ∧
    (∀ (ψ ψ' : AngularState) (q : ℤ), T.matrixElement ψ' 1 q ψ ≠ 0 → ψ.J = 0 → ψ'.J = 1) ∧
    (∀ (ψ ψ' : AngularState) (q : ℤ), T.matrixElement ψ' 0 q ψ ≠ 0 → ψ'.J = ψ.J) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ψ ψ' k q h
    exact ⟨deltaM_of_nonvanishing T h, triangle_of_nonvanishing T h,
      reduced_ne_zero_of_matrixElement_ne_zero T h⟩
  · intro ψ ψ' d h
    exact ⟨deltaJ_of_dipole T h, deltaM_of_dipole T d h⟩
  · intro ψ ψ' q hJ hJ'
    exact dipole_forbidden_zero_zero T hJ hJ'
  · intro ψ ψ' q h hJ
    exact dipole_reaches_one_from_zero T h hJ
  · intro ψ ψ' q h
    exact scalar_preserves_J T h

/-! ### 主定理（宇称部分） / Main theorem (parity part) -/

/-- 宇称部分的主定理。对任意反演奇算符模型 `E`：

1. 若 $\psi$、$\psi'$ 是宇称本征态、本征值 $p,p'\in\{+1,-1\}$ 且 $p'=p$，则
   $\langle\psi'|T|\psi\rangle=0$（同宇称禁戒）；
2. 若 $\langle\psi'|T|\psi\rangle\ne0$，则 $p'p=-1$（宇称必须翻转）。

The main theorem for the parity half: definite-parity states with equal parity have
vanishing matrix elements, and a nonvanishing matrix element forces $p'p=-1$. -/
theorem electricDipole_parity_rule {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (E : InversionOdd V) :
    (∀ (ψ ψ' : V) (p p' : ℂ), IsParityEigen E p ψ → IsParityEigen E p' ψ' →
        IsUnitParity p → IsUnitParity p' → p' = p → ⟪ψ', E.T ψ⟫_ℂ = 0) ∧
    (∀ (ψ ψ' : V) (p p' : ℂ), IsParityEigen E p ψ → IsParityEigen E p' ψ' →
        IsUnitParity p' → ⟪ψ', E.T ψ⟫_ℂ ≠ 0 → p' * p = -1) ∧
    (∀ (ψ ψ' : V) (p p' : ℂ), IsParityEigen E p ψ → IsParityEigen E p' ψ' →
        IsUnitParity p → IsUnitParity p' → p' = p → parityMatrixElement E ψ ψ' = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ ψ' p p' hψ hψ' hp hp' heq
    exact parity_forbidden_of_same_parity E hψ hψ' hp hp' heq
  · intro ψ ψ' p p' hψ hψ' hp' h
    exact parity_change_of_nonvanishing E hψ hψ' hp' h
  · intro ψ ψ' p p' hψ hψ' hp hp' heq
    exact parity_forbidden_of_same_parity E hψ hψ' hp hp' heq

/-! ### 内核选择定则接口 / Kernel selection-rule interface -/

/-- 把 `SphericalTensorModel` 在固定 `(k,q)` 上的选择定则登记为内核
    `ChemLean.Kernel.SelectionRuleInterface` 的实例：状态对 `(ψ, ψ')`，禁戒谓词是
    "三角形条件与磁量子数条件至少一条不成立"，矩阵元是 `T.matrixElement ψ' k q ψ`。
    Registering the selection rule of `SphericalTensorModel` at fixed `(k,q)` as an
    instance of the kernel `SelectionRuleInterface`: the state is the pair `(ψ, ψ')`, the
    forbidden predicate negates the joint triangle and magnetic conditions, and the
    matrix element is `T.matrixElement ψ' k q ψ`. -/
def angularSelectionInterface (T : SphericalTensorModel) (k : ℕ) (q : ℤ) :
    ChemLean.Kernel.SelectionRuleInterface (AngularState × AngularState) where
  matrixElement := fun s t => T.matrixElement t.2 k q s.1
  forbidden := fun s t => SelectionForbidden k q s.1 t.2
  vanishes_of_forbidden := by
    intro s t hs
    by_contra hne
    exact hs ⟨triangle_of_nonvanishing T hne, deltaM_of_nonvanishing T hne⟩

/-- 接口的展开形式：禁戒（三角形或磁量子数条件失败）蕴含矩阵元为零。
    The interface unfolded: a forbidden transition (triangle or magnetic condition fails)
    has a vanishing matrix element. -/
theorem angularSelectionInterface_vanishes (T : SphericalTensorModel) (k : ℕ) (q : ℤ)
    (ψ ψ' : AngularState) (h : SelectionForbidden k q ψ ψ') :
    T.matrixElement ψ' k q ψ = 0 :=
  (angularSelectionInterface T k q).vanishes_of_forbidden (ψ, ψ') (ψ, ψ') h

/-! ### 模型实例与非平凡性检查 / A model instance and nontriviality checks -/

/-- 玩具 CG 系数：仅在三角形条件与磁量子数条件同时成立时取 1，否则取 0。
    它满足模型的两条 CG 支撑前提，因此 `toyModel` 给出 `SphericalTensorModel` 的一个实例。
    A toy Clebsch–Gordan coefficient that equals `1` exactly on the allowed pairs and `0`
    elsewhere. It satisfies both CG support premises, so `toyModel` inhabits
    `SphericalTensorModel`. -/
def toyCg (ψ : AngularState) (k : ℕ) (q : ℤ) (ψ' : AngularState) : ℝ :=
  if TriangleAllowed k ψ ψ' ∧ MAllowed q ψ ψ' then 1 else 0

/-- 玩具模型：约化元恒为 `1`，矩阵元等于玩具 CG 系数。用于非平凡性检查。
    The toy model: the reduced element is identically `1` and the matrix element is the
    toy CG coefficient. It is used for the nontriviality checks. -/
def toyModel : SphericalTensorModel where
  reduced := fun _ _ _ => 1
  cg := toyCg
  matrixElement := fun ψ' k q ψ => toyCg ψ k q ψ'
  factor := by
    intro ψ' k q ψ
    simp [toyCg]
  cg_support_M := by
    intro ψ k q ψ' h
    by_contra hc
    apply h
    have hnot : ¬ (TriangleAllowed k ψ ψ' ∧ MAllowed q ψ ψ') := fun hh => hc hh.2
    simp [toyCg, hnot]
  cg_support_J := by
    intro ψ k q ψ' h
    by_contra hc
    apply h
    have hnot : ¬ (TriangleAllowed k ψ ψ' ∧ MAllowed q ψ ψ') := fun hh => hc hh.1
    simp [toyCg, hnot]

/-! #### 具体态 / Concrete states -/

/-- `|J M⟩ = |0 0⟩`。 -/
def st00 : AngularState := ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
/-- `|J M⟩ = |1 0⟩`。 -/
def st10 : AngularState := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
/-- `|J M⟩ = |2 0⟩`。 -/
def st20 : AngularState := ⟨2, 0, by norm_num, by norm_num, by norm_num⟩
/-- `|J M⟩ = |2 1⟩`。 -/
def st21 : AngularState := ⟨2, 1, by norm_num, by norm_num, by norm_num⟩
/-- `|J M⟩ = |2 2⟩`。 -/
def st22 : AngularState := ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
/-- `|J M⟩ = |3 0⟩`。 -/
def st30 : AngularState := ⟨3, 0, by norm_num, by norm_num, by norm_num⟩

/-- 非平凡性：允许的通道 $|1\,0\rangle\to|2\,1\rangle$（$k=1$，$q=+1$，即 $\sigma^+$）
    在玩具模型中矩阵元为 `1`，说明选择定则不是"一切都为零"的空洞结论。
    Nontriviality: the allowed channel $|1\,0\rangle\to|2\,1\rangle$ with $k=1$, $q=+1$
    ($\sigma^+$) has matrix element `1` in the toy model, so the selection rules are not
    the vacuous statement "everything vanishes". -/
theorem nontrivial_allowed_transition : toyModel.matrixElement st21 1 1 st10 = 1 := by
  simp [toyModel, toyCg, TriangleAllowed, MAllowed, st21, st10]

/-- 上一条的非零形式。The nonvanishing form of the previous check. -/
theorem nontrivial_allowed_transition_ne_zero : toyModel.matrixElement st21 1 1 st10 ≠ 0 := by
  rw [nontrivial_allowed_transition]
  norm_num

/-- 非平凡性：$|2\,2\rangle\to|1\,0\rangle$ 违反 $\Delta M$（此处 $q=-1$ 只允许 $M'=-1$），
    玩具模型的矩阵元恰为 `0`，与主定理的消失结论一致。
    Nontriviality: $|2\,2\rangle\to|1\,0\rangle$ violates the magnetic rule for $q=-1$,
    and the toy model gives exactly `0`, in agreement with the main theorem. -/
theorem nontrivial_forbidden_deltaM : toyModel.matrixElement st10 1 (-1) st22 = 0 := by
  simp [toyModel, toyCg, TriangleAllowed, MAllowed, st10, st22]


/-- 非平凡性：$\Delta J=2$ 的通道被三角形条件排除，玩具模型的矩阵元为 `0`。
    Nontriviality: a $\Delta J=2$ channel is excluded by the triangle condition and the
    toy model gives `0`. -/
theorem nontrivial_forbidden_deltaJ : toyModel.matrixElement st30 1 0 st10 = 0 := by
  simp [toyModel, toyCg, TriangleAllowed, MAllowed, st30, st10]


/-- 非平凡性：$J=0\to J'=0$ 的电偶极通道被禁戒，玩具模型中确实为零。
    Nontriviality: the $J=0\to J'=0$ electric-dipole channel is forbidden and is indeed
    zero in the toy model. -/
theorem nontrivial_forbidden_zero_zero : toyModel.matrixElement st00 1 0 st00 = 0 :=
  dipole_forbidden_zero_zero toyModel rfl rfl

/-- 非平凡性：$k=0$ 的"标量"通道只在 $J'=J$ 时非零，玩具模型给出 $|1\,0\rangle$ 上为 `1`。
    Nontriviality: the rank-`0` scalar channel is nonzero only for $J'=J$; the toy model
    gives `1` on $|1\,0\rangle$. -/
theorem nontrivial_scalar_diagonal : toyModel.matrixElement st10 0 0 st10 = 1 := by
  simp [toyModel, toyCg, TriangleAllowed, MAllowed, st10]

/-! #### 宇称系数的锐性 / Sharpness of the parity coefficient -/

/-- 同宇称时 $1+p'p=2\ne0$，因此关系式强制矩阵元为零。
    For equal parities $1+p'p=2\ne0$, so the relation forces the matrix element to vanish. -/
theorem parity_coefficient_same {p p' : ℂ} (hp : IsUnitParity p) (_hp' : IsUnitParity p')
    (h : p' = p) : 1 + p' * p = 2 := by
  have hpp : p' * p = 1 := by rw [h]; rcases hp with h1 | h1 <;> simp [h1]
  rw [hpp]
  norm_num

/-- 反宇称时 $1+p'p=0$，关系式退化为恒等式，不施加任何约束——宇称选择定则是锐的。
    For opposite parities $1+p'p=0$ and the relation degenerates to an identity, imposing
    no constraint: the parity selection rule is sharp. -/
theorem parity_coefficient_opposite {p p' : ℂ} (hp : IsUnitParity p) (_hp' : IsUnitParity p')
    (h : p' = -p) : 1 + p' * p = 0 := by
  have hpp : p' * p = -1 := by
    rw [h]
    rcases hp with h1 | h1 <;> simp [h1]
  rw [hpp]
  norm_num

end WESEL
