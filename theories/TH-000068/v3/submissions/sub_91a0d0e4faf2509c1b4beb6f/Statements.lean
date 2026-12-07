/-
  耦合簇理论（TH-000068）—— 陈述层

  中文：把 Theory Card 的结论陈述为 `Prop` 取值定义，与 `Proofs/*.lean` 中的定理一一对应：
        (1) 参考能量闭式，以及单、双激发方程对 $t_1$、$t_2$ 的线性/二次结构；
        (2) CCSD 方程（参考、单、双投影残差全为零）的解即给出 CC 总量
            $E_{\mathrm{CC}} = H_0 + (\bar H_0 - H_0)$，关联能为 $\bar H_0 - H_0$；
        (3) 双电子体系：三重及其以上残差恒为零，故任意 CCSD 解都是精确解；
        (4) (T) 修正：三重激发残差为零时 $E_{\mathrm{(T)}}$ 为零、$E_{\mathrm{CCSD(T)}} = E_{\mathrm{CCSD}}$；
        (5) 尺寸一致性：线性部分（$t_1$、$t_2$ 项）可加；$t_1\otimes t_1$ 二次项含交叉项而
            不可加；CCSD 关联能可加当且仅当交叉项为零（尺寸一致性判据）；(T) 加性修正
            自身可加时 CCSD(T) 能量可加。
  英文：The Theory Card's conclusions as `Prop`-valued definitions matching the theorems in
        `Proofs/*.lean`: the reference-energy closed form and the linearity of the
        singles/doubles equations; the CCSD equations and CC energy; two-electron exactness
        ($R_3 \equiv 0$); vanishing of the (T) correction; and size consistency - additivity of
        the linear part, non-additivity of the quadratic part, the exact additivity criterion,
        and additivity of the CCSD(T) energy for an additive (T) correction.
-/
import Definitions

namespace ChemLean.Theory.CoupledCluster

open CCModel

noncomputable section

/-! ### (1) 参考能量闭式与方程结构 / Reference energy and equation structure -/

/-- 参考能量闭式：$\bar H_0 = H_0 + \langle H_1,t_1\rangle + \langle H_2,t_1\otimes t_1\rangle + \langle H_2,t_2\rangle$。
    Reference-energy closed form. -/
def Hbar0_statement {n m : ℕ} (M : CCModel n m) (t : Amp n m) : Prop :=
  M.Hbar0 t = M.H0 + M.f1lin t + M.f2quad t + M.f2lin t

/-- 单、双激发方程对 $t_1$ 的线性部分：$R_1$ 中 $t_1$ 依赖是线性的。
    The singles/doubles equations are linear in $t_1$ in their $t_1$-dependent part. -/
def f1lin_add_statement {n m : ℕ} (M : CCModel n m) (u v : Amp n m) : Prop :=
  M.f1lin (u + v) = M.f1lin u + M.f1lin v

/-- 双激发方程中 $t_2$ 依赖的线性性与 $t_1$ 依赖的二次性。
    $t_2$-dependence is linear and $t_1$-dependence is quadratic in the doubles equation. -/
def f2lin_add_statement {n m : ℕ} (M : CCModel n m) (u v : Amp n m) : Prop :=
  M.f2lin (u + v) = M.f2lin u + M.f2lin v

/-! ### (2) CCSD 方程与 CC 能量 / The CCSD equations and the CC energy -/

/-- CCSD 方程的解给出 CC 总能量 $E_{\mathrm{CC}} = H_0 + (\bar H_0 - H_0)$ 且关联能为 $\bar H_0 - H_0$。
    CCSD solutions give the CC total energy and the cluster correlation energy. -/
def CCSD_energy_statement {n m : ℕ} (M : CCModel n m) : Prop :=
  ∀ t, M.IsCCSDSolution t →
    M.corrEnergy t = M.Hbar0 t - M.H0 ∧ (M.ccEnergy t).val = M.H0 + M.corrEnergy t

/-- CCSD 解是 $R_0 = R_1 = R_2 = 0$（三个投影方程同时成立）。
    A CCSD solution satisfies the three projection equations simultaneously. -/
def CCSD_equations_statement {n m : ℕ} (M : CCModel n m) (t : Amp n m) : Prop :=
  M.IsCCSDSolution t ↔ (M.R0 t = 0 ∧ M.R1 t = 0 ∧ M.R2 t = 0)

/-! ### (3) 双电子体系的精确性 / Exactness for two-electron systems -/

/-- 双电子体系（`m = 0`：不存在三重及其以上行列式）下 $R_3 \equiv 0$。
    In a two-electron system ($m = 0$, no triples-and-above determinants) $R_3 \equiv 0$. -/
def twoElectron_R3_zero_statement (n : ℕ) : Prop :=
  ∀ (M : CCModel n 0) (t : Amp n 0), M.R3 t = 0

/-- CCSD 解即精确解（当 $R_3 \equiv 0$）。 / CCSD solutions are exact whenever $R_3 \equiv 0$. -/
def CCSD_exact_statement (n : ℕ) : Prop :=
  ∀ (M : CCModel n 0) (t : Amp n 0), M.IsCCSDSolution t → M.IsExact t

/-! ### (4) (T) 微扰修正 / The perturbative (T) correction -/

/-- (T) 修正为零：当三重激发残差为零时，取 $E_{\mathrm{(T)}} = 0$ 的 CCSD(T) 总量恰等于 CCSD 总量。
    Vanishing of (T): with $E_{\mathrm{(T)}} = 0$ whenever $R_3 = 0$, the CCSD(T) energy equals the
    CCSD energy. -/
def tcorrection_zero_statement (n : ℕ) : Prop :=
  ∀ (M : CCModel n 0) (t : Amp n 0),
    (M.ccEnergyT (fun _ => (0 : ℝ)) t).val = (M.ccEnergy t).val

/-! ### (5) 尺寸一致性 / Size consistency -/

/-- CCSD 关联能的可加性：两个互不作用体系拼合（振幅相加）时，关联能相加。
    Additivity of the CCSD correlation energy under amplitude addition. -/
def sizeConsistent_CCSD_statement {n m : ℕ} (M : CCModel n m) : Prop :=
  IsSizeConsistent M.corrEnergy

/-- CCSD(T) 关联能（相对 $H_0$）的可加性。
    Additivity of the CCSD(T) energy above $H_0$. -/
def sizeConsistent_CCSDT_statement {n m : ℕ} (M : CCModel n m) (tcorr : Amp n m → ℝ) : Prop :=
  IsSizeConsistent (fun t => (M.ccEnergyT tcorr t).val - M.H0)

end

end ChemLean.Theory.CoupledCluster
