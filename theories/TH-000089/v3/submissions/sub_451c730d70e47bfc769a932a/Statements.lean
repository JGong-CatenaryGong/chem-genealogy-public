/-
TH-000089 (WESEL) — 逐条陈述 / Clause-by-clause statements.

本模块把理论卡的每一款隔离成一个定理 / Each theorem below isolates one clause of the
theory card:

1. Wigner–Eckart 因子化（模型投影）；
2. 非零矩阵元蕴含非零 CG 系数与非零约化元；约化元为零则矩阵元为零
   （因子化本身不给出约化元大小）；
3. 三角形条件与 $M'=M+q$ 的消失定则；
4. 由对易关系 $[J_z,T_q]=q\,T_q$ 独立推出 $\Delta M$ 定则；
5. 电偶极 $k=1$ 的 $\Delta J=0,\pm1$、$\Delta M=0,\pm1$（分偏振）、$J=0\to J'=0$ 禁戒、
   $J=0\to J'=1$ 以及 $J'=0\Rightarrow J\le1$、$k=0$ 的 $J'=J$；
6. 反演奇算符的宇称选择定则（同宇称禁戒、非零矩阵元强制宇称翻转）与平凡反演的锐性。
-/
import Definitions

open scoped InnerProductSpace ComplexInnerProductSpace

namespace WESEL

/-! ### 1. Wigner–Eckart 因子化 / Wigner–Eckart factorization -/

/-- 卡片第一款：把相位约定并入约化矩阵元后，
    $\langle J'M'|T_q^{(k)}|JM\rangle=\langle J'\|T^{(k)}\|J\rangle\langle JM;kq|J'M'\rangle$。
    这是模型 `SphericalTensorModel` 的显式前提，以投影形式导出。
    The card's first clause: with the phase convention absorbed into the reduced matrix
    element, the matrix element factorizes into the reduced element times the
    Clebsch–Gordan coefficient. It is an explicit premise of `SphericalTensorModel`,
    exported here as a projection. -/
theorem matrixElement_eq_reduced_mul_cg (T : SphericalTensorModel) (ψ ψ' : AngularState)
    (k : ℕ) (q : ℤ) :
    T.matrixElement ψ' k q ψ = T.reduced ψ'.J ψ.J k * T.cg ψ k q ψ' :=
  T.factor ψ' k q ψ

/-! ### 2. 因子化的直接推论 / Immediate consequences of the factorization -/

/-- 矩阵元非零则 CG 系数非零（实数中没有零因子）。
    A nonvanishing matrix element forces a nonvanishing Clebsch–Gordan coefficient
    (the real numbers have no zero divisors). -/
theorem cg_ne_zero_of_matrixElement_ne_zero (T : SphericalTensorModel)
    {ψ ψ' : AngularState} {k : ℕ} {q : ℤ} (h : T.matrixElement ψ' k q ψ ≠ 0) :
    T.cg ψ k q ψ' ≠ 0 := by
  intro hc
  exact h (by rw [T.factor, hc, mul_zero])

/-- 矩阵元非零则约化矩阵元非零：几何因子无法"制造"非零矩阵元。
    A nonvanishing matrix element forces a nonvanishing reduced matrix element: the
    geometric factor alone cannot produce a nonvanishing matrix element. -/
theorem reduced_ne_zero_of_matrixElement_ne_zero (T : SphericalTensorModel)
    {ψ ψ' : AngularState} {k : ℕ} {q : ℤ} (h : T.matrixElement ψ' k q ψ ≠ 0) :
    T.reduced ψ'.J ψ.J k ≠ 0 := by
  intro hc
  exact h (by rw [T.factor, hc, zero_mul])

/-- 约化矩阵元为零时矩阵元必为零，无论几何因子如何：因子化不提供约化元大小的信息。
    If the reduced matrix element vanishes then so does the matrix element, whatever the
    geometric factor is; the factorization carries no information about the size of the
    reduced element. -/
theorem matrixElement_eq_zero_of_reduced_eq_zero (T : SphericalTensorModel)
    {ψ ψ' : AngularState} {k : ℕ} {q : ℤ} (h : T.reduced ψ'.J ψ.J k = 0) :
    T.matrixElement ψ' k q ψ = 0 := by
  rw [T.factor, h, zero_mul]

/-! ### 3. 三角形条件与磁量子数条件 / Triangle and magnetic conditions -/

/-- 非零矩阵元强制三角形条件 $|J-J'|\le k\le J+J'$。
    A nonvanishing matrix element forces the triangle condition. -/
theorem triangle_of_nonvanishing (T : SphericalTensorModel) {ψ ψ' : AngularState}
    {k : ℕ} {q : ℤ} (h : T.matrixElement ψ' k q ψ ≠ 0) :
    TriangleAllowed k ψ ψ' :=
  T.cg_support_J ψ k q ψ' (cg_ne_zero_of_matrixElement_ne_zero T h)

/-- 非零矩阵元强制磁量子数条件 $M'=M+q$。
    A nonvanishing matrix element forces the magnetic condition $M'=M+q$. -/
theorem deltaM_of_nonvanishing (T : SphericalTensorModel) {ψ ψ' : AngularState}
    {k : ℕ} {q : ℤ} (h : T.matrixElement ψ' k q ψ ≠ 0) :
    MAllowed q ψ ψ' :=
  T.cg_support_M ψ k q ψ' (cg_ne_zero_of_matrixElement_ne_zero T h)

/-- 选择定则的合取形式：非零矩阵元同时强制三角形条件与 $M'=M+q$。
    The joint form of the selection rules: a nonvanishing matrix element forces the
    triangle condition and $M'=M+q$ simultaneously. -/
theorem selection_rule_of_nonvanishing (T : SphericalTensorModel) {ψ ψ' : AngularState}
    {k : ℕ} {q : ℤ} (h : T.matrixElement ψ' k q ψ ≠ 0) :
    TriangleAllowed k ψ ψ' ∧ MAllowed q ψ ψ' :=
  ⟨triangle_of_nonvanishing T h, deltaM_of_nonvanishing T h⟩

/-! ### 4. 由对易关系独立推出的 $\Delta M$ 定则 / The $\Delta M$ rule from the commutator -/

/-- 若 `ψ` 是 `J_z` 的本征态、本征值为 $M$，且 `T_q ψ` 非零并为本征值 $M'$ 的本征态，
    则 $M'=M+q$。证明只用对易关系 $[J_z,T_q]=q\,T_q$ 与无零因子性。
    If `ψ` is a `J_z` eigenvector with eigenvalue $M$ and `T_q ψ` is a nonzero eigenvector
    with eigenvalue $M'$, then $M'=M+q$. The proof uses only the commutator
    $[J_z,T_q]=q\,T_q$ and the absence of zero divisors. -/
theorem deltaM_of_commutator {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : LadderAlgebra V) {ψ : V} {M M' : ℝ} {q : ℤ}
    (hψ : A.Jz ψ = M • ψ) (hψ' : A.Jz (A.T q ψ) = M' • (A.T q ψ))
    (hne : A.T q ψ ≠ 0) : M' = M + (q : ℝ) := by
  have step : M' • (A.T q ψ) = M • (A.T q ψ) + (q : ℝ) • (A.T q ψ) := by
    calc M' • (A.T q ψ) = A.Jz (A.T q ψ) := hψ'.symm
      _ = A.T q (A.Jz ψ) + (q : ℝ) • (A.T q ψ) := A.comm q ψ
      _ = A.T q (M • ψ) + (q : ℝ) • (A.T q ψ) := by rw [hψ]
      _ = M • (A.T q ψ) + (q : ℝ) • (A.T q ψ) := by rw [map_smul]
  have h2 : (M' - (M + (q : ℝ))) • (A.T q ψ) = 0 := by
    rw [sub_smul, add_smul, step, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · linarith
  · exact absurd h hne

/-! ### 5. 电偶极情形 $k=1$ / The electric-dipole case $k=1$ -/

/-- 电偶极跃迁的磁量子数定则：给定偏振分量 `d` 时 $M'=M+q(d)$，因此
    $\Delta M\in\{+1,0,-1\}$。With a fixed polarization component `d` the magnetic
    quantum number obeys $M'=M+q(d)$, hence $\Delta M\in\{+1,0,-1\}$. -/
theorem deltaM_of_dipole (T : SphericalTensorModel) {ψ ψ' : AngularState}
    (d : DipoleComponent) (h : T.matrixElement ψ' 1 d.q ψ ≠ 0) :
    ψ'.M = ψ.M + 1 ∨ ψ'.M = ψ.M ∨ ψ'.M = ψ.M - 1 := by
  have hm := deltaM_of_nonvanishing T h
  have hd := d.q_cases
  unfold MAllowed at hm
  rcases hd with h1 | h0 | hm1
  · exact Or.inl (by rw [hm, h1])
  · exact Or.inr (Or.inl (by rw [hm, h0, add_zero]))
  · exact Or.inr (Or.inr (by rw [hm, hm1]; ring))

/-- 电偶极跃迁的角动量定则：$\Delta J\in\{-1,0,+1\}$，即 $J'=J-1$、$J'=J$ 或 $J'=J+1$。
    The angular-momentum rule for electric dipole transitions. -/
theorem deltaJ_of_dipole (T : SphericalTensorModel) {ψ ψ' : AngularState} {q : ℤ}
    (h : T.matrixElement ψ' 1 q ψ ≠ 0) :
    ψ'.J = ψ.J - 1 ∨ ψ'.J = ψ.J ∨ ψ'.J = ψ.J + 1 := by
  obtain ⟨h1, h2, -⟩ := triangle_of_nonvanishing T h
  interval_cases hh : (ψ'.J - ψ.J)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- $J=0\to J'=0$ 的电偶极跃迁被禁戒：三角形条件要求 $k\le J+J'=0$，与 $k=1$ 冲突。
    The $J=0\to J'=0$ electric-dipole transition is forbidden: the triangle condition
    demands $k\le J+J'=0$, contradicting $k=1$. -/
theorem dipole_forbidden_zero_zero (T : SphericalTensorModel) {ψ ψ' : AngularState}
    {q : ℤ} (hJ : ψ.J = 0) (hJ' : ψ'.J = 0) : T.matrixElement ψ' 1 q ψ = 0 := by
  by_contra hne
  obtain ⟨-, -, h3⟩ := triangle_of_nonvanishing T hne
  rw [hJ, hJ'] at h3
  norm_num at h3

/-- 从 $J=0$ 能级出发，电偶极跃迁只能到达 $J'=1$。
    From a $J=0$ level, an electric-dipole transition can only reach $J'=1$. -/
theorem dipole_reaches_one_from_zero (T : SphericalTensorModel) {ψ ψ' : AngularState}
    {q : ℤ} (h : T.matrixElement ψ' 1 q ψ ≠ 0) (hJ : ψ.J = 0) : ψ'.J = 1 := by
  obtain ⟨h1, h2, h3⟩ := triangle_of_nonvanishing T h
  rw [hJ] at h1 h2 h3
  norm_num at h1 h2 h3
  linarith

/-- 电偶极跃迁只能到达 $J'=0$ 的态，若出发态满足 $J\le 1$。
    An electric-dipole transition can reach $J'=0$ only from a level with $J\le 1$. -/
theorem dipole_to_zero_le_one (T : SphericalTensorModel) {ψ ψ' : AngularState}
    {q : ℤ} (h : T.matrixElement ψ' 1 q ψ ≠ 0) (hJ' : ψ'.J = 0) : ψ.J ≤ 1 := by
  obtain ⟨h1, -, -⟩ := triangle_of_nonvanishing T h
  rw [hJ'] at h1
  norm_num at h1
  linarith

/-- $k=0$ 的球张量（标量算符）不改变 $J$：三角形条件退化为 $J'=J$。
    A rank-`0` spherical tensor (a scalar operator) does not change `J`: the triangle
    condition degenerates to $J'=J$. -/
theorem scalar_preserves_J (T : SphericalTensorModel) {ψ ψ' : AngularState} {q : ℤ}
    (h : T.matrixElement ψ' 0 q ψ ≠ 0) : ψ'.J = ψ.J := by
  obtain ⟨h1, h2, -⟩ := triangle_of_nonvanishing T h
  norm_num at h1 h2
  linarith

/-! ### 6. 宇称选择定则 / The parity selection rule -/

/-- 反演奇算符的矩阵元满足 $\langle\psi'|T|\psi\rangle=-(p'p)\langle\psi'|T|\psi\rangle$。
    这一步用到了反演的对合性、`P` 的保内积性与 `T` 的奇性。
    The matrix element of an inversion-odd operator obeys
    $\langle\psi'|T|\psi\rangle=-(p'p)\langle\psi'|T|\psi\rangle$. The proof uses the
    involution property of `P`, its preservation of the inner product, and the oddness
    of `T`. -/
theorem parity_relation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : InversionOdd V) {ψ ψ' : V} {p p' : ℂ}
    (hψ : IsParityEigen E p ψ) (hψ' : IsParityEigen E p' ψ') (hp' : IsUnitParity p') :
    ⟪ψ', E.T ψ⟫_ℂ = -(p' * p) * ⟪ψ', E.T ψ⟫_ℂ := by
  have hconj : (starRingEnd ℂ) p' = p' := by rcases hp' with h | h <;> simp [h]
  have hPT : E.P (E.T ψ) = -p • E.T ψ := by
    have h1 : E.T (E.P ψ) = - E.P (E.T ψ) := E.odd ψ
    rw [hψ, map_smul] at h1
    have h2 : E.P (E.T ψ) = -(p • E.T ψ) := by
      have := congrArg Neg.neg h1
      simpa using this.symm
    rw [neg_smul]
    exact h2
  calc ⟪ψ', E.T ψ⟫_ℂ
      = ⟪E.P ψ', E.P (E.T ψ)⟫_ℂ :=
        (LinearIsometryEquiv.inner_map_map E.P ψ' (E.T ψ)).symm
    _ = ⟪p' • ψ', -p • E.T ψ⟫_ℂ := by rw [hψ', hPT]
    _ = (starRingEnd ℂ) p' * (-p) * ⟪ψ', E.T ψ⟫_ℂ := by
        rw [inner_smul_left, inner_smul_right, mul_assoc]
    _ = -(p' * p) * ⟪ψ', E.T ψ⟫_ℂ := by rw [hconj]; ring

/-- 同宇称的两个确定宇称态之间，反演奇算符的矩阵元为零：$p'=p$ 时 $1+p'p=2\ne0$。
    Between two definite-parity states of the same parity the matrix element of an
    inversion-odd operator vanishes: for $p'=p$ one has $1+p'p=2\ne0$. -/
theorem parity_forbidden_of_same_parity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (E : InversionOdd V) {ψ ψ' : V} {p p' : ℂ}
    (hψ : IsParityEigen E p ψ) (hψ' : IsParityEigen E p' ψ')
    (hp : IsUnitParity p) (hp' : IsUnitParity p') (heq : p' = p) :
    ⟪ψ', E.T ψ⟫_ℂ = 0 := by
  have hrel := parity_relation E hψ hψ' hp'
  have hpp : p' * p = 1 := by rw [heq]; rcases hp with h | h <;> simp [h]
  have h2 : (1 + p' * p) * ⟪ψ', E.T ψ⟫_ℂ = 0 := by
    rw [add_mul, one_mul]
    nth_rewrite 1 [hrel]
    ring
  rw [hpp, show (1 : ℂ) + 1 = 2 by norm_num] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- 非零的电偶极矩阵元强制宇称翻转：$p'p=-1$，即 $\psi'$ 与 $\psi$ 宇称相反。
    A nonvanishing electric-dipole matrix element forces a parity flip, $p'p=-1$:
    $\psi'$ and $\psi$ carry opposite parity. -/
theorem parity_change_of_nonvanishing {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (E : InversionOdd V) {ψ ψ' : V} {p p' : ℂ}
    (hψ : IsParityEigen E p ψ) (hψ' : IsParityEigen E p' ψ') (hp' : IsUnitParity p')
    (h : ⟪ψ', E.T ψ⟫_ℂ ≠ 0) : p' * p = -1 := by
  have hrel := parity_relation E hψ hψ' hp'
  have h2 : (1 + p' * p) * ⟪ψ', E.T ψ⟫_ℂ = 0 := by
    rw [add_mul, one_mul]
    nth_rewrite 1 [hrel]
    ring
  have hz : 1 + p' * p = 0 := (mul_eq_zero.mp h2).resolve_right h
  linear_combination hz

/-- 锐性检查：若反演作用在状态空间上是平凡的（`P v = v`），则不存在非零的反演奇算符。
    这说明宇称选择定则要求反演作用非平凡，而不是空泛成立的。
    Sharpness check: if inversion acts trivially on the state space (`P v = v`), then no
    nonzero inversion-odd operator exists. The parity selection rule therefore requires
    a nontrivial inversion action; it is not vacuously true. -/
theorem odd_operator_eq_zero_of_trivial_inversion {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (E : InversionOdd V) (hP : ∀ v, E.P v = v) (v : V) :
    E.T v = 0 := by
  have h1 : E.T v = - E.T v := by
    have := E.odd v
    rwa [hP, hP] at this
  have h2 : E.T v + E.T v = 0 := by
    have h : E.T v - (-E.T v) = 0 := sub_eq_zero.mpr h1
    simpa [sub_neg_eq_add] using h
  have h3 : (2 : ℂ) • E.T v = 0 := by
    rw [two_smul]
    exact h2
  exact (smul_eq_zero.mp h3).resolve_left (by norm_num)

end WESEL
