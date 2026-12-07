import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.Pi
import ChemLean.Kernel.Dimensions

namespace ChemLean.Theory.CoupledCluster

noncomputable section

/-! ## 激发行列式空间的分次分量 / Graded components of the excited-determinant space -/

/-- 单激发（单替换）行列式空间 $V_1$：`Fin n` 个单激发指标。
    Singles (single-replacement) determinant space $V_1$ over `Fin n` indices. -/
abbrev Singles (n : ℕ) := Fin n → ℝ

/-- 双激发（双替换）行列式空间 $V_2$：$n\times n$ 个双激发指标。
    Doubles (double-replacement) determinant space $V_2$ over an $n\times n$ index set. -/
abbrev Doubles (n : ℕ) := Fin n → Fin n → ℝ

/-- 其余激发（三重及其以上）行列式空间 $V_3$：`Fin m` 个指标。
    The remaining (triples and above) determinant space $V_3$ over `Fin m` indices. -/
abbrev RestSpace (m : ℕ) := Fin m → ℝ

/-- 簇振幅空间 $V = V_1 \oplus V_2 \oplus V_3$；`f3` 是三重及其以上分量，在 CCSD 截断下恒为零。
    Cluster-amplitude space $V = V_1 \oplus V_2 \oplus V_3$; the component `f3` collects
    triples and above and vanishes identically under the CCSD truncation. -/
@[ext]
structure Amp (n m : ℕ) where
  f1 : Singles n
  f2 : Doubles n
  f3 : RestSpace m

namespace Amp

variable {n m : ℕ}

/-- 振幅空间的加法（逐分量）。 / Componentwise addition of amplitudes. -/
instance : Add (Amp n m) := ⟨fun u v => ⟨u.f1 + v.f1, u.f2 + v.f2, u.f3 + v.f3⟩⟩

/-- 振幅空间的负运算（逐分量）。 / Componentwise negation of amplitudes. -/
instance : Neg (Amp n m) := ⟨fun u => ⟨-u.f1, -u.f2, -u.f3⟩⟩

/-- 振幅空间的实数标量乘（逐分量）。 / Componentwise real scaling of amplitudes. -/
instance : SMul ℝ (Amp n m) := ⟨fun c u => ⟨c • u.f1, c • u.f2, c • u.f3⟩⟩

instance : Zero (Amp n m) := ⟨⟨0, 0, 0⟩⟩

instance : AddCommGroup (Amp n m) where
  add := (· + ·)
  zero := ⟨0, 0, 0⟩
  neg := fun u => ⟨-u.f1, -u.f2, -u.f3⟩
  sub := fun u v => ⟨u.f1 - v.f1, u.f2 - v.f2, u.f3 - v.f3⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    intro a b c; ext i <;> exact add_assoc _ _ _
  zero_add := by
    intro a; ext i <;> exact zero_add _
  add_zero := by
    intro a; ext i <;> exact add_zero _
  neg_add_cancel := by
    intro a; ext i <;> exact neg_add_cancel _
  sub_eq_add_neg := by
    intro a b; ext i <;> exact sub_eq_add_neg _ _
  add_comm := by
    intro a b; ext i <;> exact add_comm _ _

instance : Module ℝ (Amp n m) where
  smul := (· • ·)
  one_smul := by
    intro u; ext i <;> exact one_smul ℝ _
  mul_smul := by
    intro r s u; ext i <;> exact mul_smul r s _
  smul_zero := by
    intro r; ext i <;> exact smul_zero r
  smul_add := by
    intro r u v; ext i <;> exact smul_add r _ _
  add_smul := by
    intro r s u; ext i <;> exact add_smul r s _
  zero_smul := by
    intro u; ext i <;> exact zero_smul ℝ _

@[simp] theorem add_f1 (u v : Amp n m) : (u + v).f1 = u.f1 + v.f1 := rfl
@[simp] theorem add_f2 (u v : Amp n m) : (u + v).f2 = u.f2 + v.f2 := rfl
@[simp] theorem add_f3 (u v : Amp n m) : (u + v).f3 = u.f3 + v.f3 := rfl

/-- 零振幅（$T = 0$）。 / The zero amplitudes ($T = 0$). -/
def zero : Amp n m := ⟨0, 0, 0⟩

/-- 截断为 $T = T_1 + T_2$：高阶分量置零（CCSD 截断）。 / Truncate to $T = T_1 + T_2$: zero the higher components (CCSD truncation). -/
def truncate (t : Amp n m) : Amp n m := ⟨t.f1, t.f2, 0⟩

/-- 指向单激发指标 $x$ 的单位振幅：$t_1 = e_x$，其余为零。
    The unit amplitude supported on the singles index $x$. -/
def single (x : Fin n) : Amp n m := ⟨Pi.single x 1, 0, 0⟩

/-- 指向双激发指标 $(x,y)$ 的单位振幅：$t_2 = e_{(x,y)}$，其余为零。
    The unit amplitude supported on the doubles index $(x,y)$. -/
def double (x y : Fin n) : Amp n m :=
  ⟨0, (fun a b => if a = x ∧ b = y then (1 : ℝ) else 0), 0⟩

end Amp

/-! ## 分次模型 / The graded model -/

/-- 耦合簇指数化拟设的有限维分次模型。`H0` 为参考态（Hartree–Fock）能量；`H1`、`H2`
    为参考态→单激发、参考态→双激发的 Hamiltonian 块；`Hexc` 为作用在振幅空间上的
    “激发类内部” Hamiltonian 块，承载其余全部矩阵元。
    All model data are explicit structure fields — no hypothesis is hidden in a typeclass.
    A finite-dimensional graded model of the coupled-cluster exponential ansatz: `H0` is the
    reference (Hartree–Fock) energy, `H1`/`H2` are the reference→singles and
    reference→doubles Hamiltonian blocks, and `Hexc` is the excitation-internal block acting
    on the amplitude space and carrying all remaining matrix elements. -/
structure CCModel (n m : ℕ) where
  H0 : ℝ
  H1 : Matrix (Fin m) (Fin n) ℝ
  H2 : Matrix (Fin m) (Fin n × Fin n) ℝ
  Hexc : Amp n m →ₗ[ℝ] Amp n m

/-- 单激发向量的迹型线性读数（指标 $i$ 的唯一分量对应的残差通道）。
    A trace-type linear readout of a singles vector (the residual channel of index $i$). -/
def tr {n : ℕ} (x : Singles n) : ℝ := ∑ a, x a

/-- 双激发向量的迹型线性读数（行列式指标 $(i,j)$ 对应的残差通道）。
    A trace-type linear readout of a doubles vector (the residual channel of $(i,j)$). -/
def tr2 {n : ℕ} (X : Doubles n) : ℝ := ∑ a, ∑ b, X a b

namespace CCModel

variable {n m : ℕ} (M : CCModel n m)

/-- T1 型复合：$H_1$ 作用在 $t_1$ 上：$\sum_{ka} H_{ka}\, t^{a}$。
    T1-type contraction $H_1$ applied to $t_1$: $\sum_{ka} H_{ka} t^{a}$. -/
def f1lin (t : Amp n m) : ℝ := ∑ k, ∑ a, M.H1 k a * t.f1 a

/-- T2 型复合（二次项）：$H_2$ 作用在 $t_1 \otimes t_1$ 上：$\sum_{kab} H_{kab}\, t^{a} t^{b}$。
    T2-type contraction (quadratic term): $\sum_{kab} H_{kab} t^{a} t^{b}$. -/
def f2quad (t : Amp n m) : ℝ := ∑ k, ∑ a, ∑ b, M.H2 k (a, b) * (t.f1 a * t.f1 b)

/-- T3 型复合（线性项）：$H_2$ 作用在 $t_2$ 上：$\sum_{kab} H_{kab}\, t^{ab}$。
    T3-type contraction (linear term): $\sum_{kab} H_{kab} t^{ab}$. -/
def f2lin (t : Amp n m) : ℝ := ∑ k, ∑ a, ∑ b, M.H2 k (a, b) * t.f2 a b

/-- 参考能量 $\bar H_0 = H_0 + \langle H_1, t_1\rangle + \langle H_2, t_1\otimes t_1\rangle + \langle H_2, t_2\rangle$
    （Slater–Condon 展开中参考态投影的线性与二次项）。
    Reference energy $\bar H_0$ (linear and quadratic parts of the reference projection). -/
def Hbar0 (t : Amp n m) : ℝ := M.H0 + M.f1lin t + M.f2quad t + M.f2lin t

/-- 簇关联能 $E_{\mathrm{corr}} = \bar H_0 - H_0$。
    Cluster correlation energy $E_{\mathrm{corr}} = \bar H_0 - H_0$. -/
def corrEnergy (t : Amp n m) : ℝ := M.Hbar0 t - M.H0

/-- Hartree–Fock 参考能量 $E_{\mathrm{HF}} = H_0$（kernel 能量量纲）。
    Hartree–Fock reference energy $E_{\mathrm{HF}} = H_0$ in the kernel energy dimension. -/
def hfEnergy : ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy := ⟨M.H0⟩

/-- 耦合簇总能量 $E_{\mathrm{CC}} = E_{\mathrm{HF}} + E_{\mathrm{corr}}$（kernel 能量量纲）。
    Coupled-cluster total energy $E_{\mathrm{CC}} = E_{\mathrm{HF}} + E_{\mathrm{corr}}$. -/
def ccEnergy (t : Amp n m) : ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy :=
  ChemLean.Kernel.Quantity.add M.hfEnergy ⟨M.corrEnergy t⟩

/-! ## 耦合非线性簇方程 / Coupled nonlinear cluster equations -/

/-- 参考态投影残差 $R_0 = \bar H_0 - E_{\mathrm{CC}}$，其中精度取 $E_{\mathrm{CC}}$ 为
    CC 能量 `Hbar0`；故 `R0 = Hbar0` 仅作为可取零的残差值的记号（零等价于
    $E_{\mathrm{CC}}=\bar H_0$）。
    Reference-projection residual; with the CC convention $E_{\mathrm{CC}} = \bar H_0$,
    vanishing of `R0` is the reference-projection equation. -/
def R0 (t : Amp n m) : ℝ := M.Hbar0 t

/-- 单激发投影残差 $R^{a}_{i}$：$\langle \Phi_i^a | e^{-\hat T}\hat H e^{\hat T}|\Phi_{\mathrm{HF}}\rangle$。
    Singles-projection residual $R^{a}_{i}$. -/
def R1 (t : Amp n m) : ℝ := tr (M.Hexc t).f1 + M.f1lin t

/-- 双激发投影残差 $R^{ab}_{ij}$：$\langle \Phi_{ij}^{ab}| e^{-\hat T}\hat H e^{\hat T}|\Phi_{\mathrm{HF}}\rangle$。
    Doubles-projection residual $R^{ab}_{ij}$. -/
def R2 (t : Amp n m) : ℝ := tr2 (M.Hexc t).f2 + M.f2lin t + M.f2quad t

/-- 三重及其以上投影残差 $R_3 = (H_{\mathrm{exc}} t)_3$。
    Triples-and-above projection residual $R_3 = (H_{\mathrm{exc}} t)_3$. -/
def R3 (t : Amp n m) : RestSpace m := (M.Hexc t).f3

/-- CCSD 方程成立：参考、单、双激发三个投影残差全为零。
    The CCSD equations hold: the reference, singles and doubles residuals all vanish. -/
def IsCCSDSolution (t : Amp n m) : Prop :=
  M.R0 t = 0 ∧ M.R1 t = 0 ∧ M.R2 t = 0

/-- CCSD 为精确解：CCSD 方程成立且三重及其以上投影也恰为零。
    CCSD is exact: the CCSD equations hold and the triples-and-above projection vanishes. -/
def IsExact (t : Amp n m) : Prop := M.R0 t = 0 ∧ M.R1 t = 0 ∧ M.R2 t = 0 ∧ M.R3 t = 0

/-- 尺寸一致性（可加性）谓词：对振幅的函数 $F$ 满足 $F(u+v) = F(u) + F(v)$。
    Size consistency (additivity) predicate for a function $F$ of the amplitudes. -/
def IsSizeConsistent (F : Amp n m → ℝ) : Prop := ∀ u v, F (u + v) = F u + F v

/-- (T) 微扰修正在形式上是“加性修正” $E_{\mathrm{CCSD(T)}} = E_{\mathrm{CCSD}} + E_{\mathrm{(T)}}$，
    此处以显式函数 `tcorr : Amp n m → ℝ` 表示 $E_{\mathrm{(T)}}$，(T) 唯一的结构性要求是
    其参考量为三重激发残差 $R_3$ 的无穷小修正来源；在本文中 $E_{\mathrm{(T)}}$ 作为
    显式函数给出，不声称其具体电子结构推导。
    The (T) correction is formalized as an additive correction
    $E_{\mathrm{CCSD(T)}} = E_{\mathrm{CCSD}} + E_{\mathrm{(T)}}$ with an explicit function
    `tcorr`; no microelectronic-structure derivation of $E_{\mathrm{(T)}}$ is claimed. -/
def ccEnergyT (tcorr : Amp n m → ℝ) (t : Amp n m) :
    ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy :=
  ChemLean.Kernel.Quantity.add (M.ccEnergy t) ⟨tcorr t⟩

end CCModel

end

end ChemLean.Theory.CoupledCluster
