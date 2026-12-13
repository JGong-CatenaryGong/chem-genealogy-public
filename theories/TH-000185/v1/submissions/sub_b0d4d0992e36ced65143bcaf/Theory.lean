/-
MORSE 顶层：打包定理、摘要与公理自检入口。
-/
import Proofs

namespace MORSE

open ChemLean.Kernel

noncomputable section

/-- 打包：曲率-频率一致与两种能量显示一致同时成立。 -/
theorem composed_bundle (De a mu re hbar : ℝ) (v : ℕ)
    (hDe : 0 < De) (hmu : 0 < mu) (ha : 0 < a) (hh : 0 < hbar) (hre : 0 < re) :
    curvatureStatement De a mu ∧ formsAgreeStatement hbar (omega0 De a mu) De v := by
  have h := Result_proof De a mu re hbar v hDe hmu ha hh hre
  exact ⟨h.1, h.2.1⟩

/-- 理论摘要（双语）。 -/
def theory_summary : String :=
  "MORSE：Morse 势 V(r)=D_e(1-e^{-a(r-r_e)})^2 在 r_e 附近的二阶展开给出曲率 D_e a²，\
与谐振角频率 ω₀=a√(2D_e/μ) 满足 ½μω₀²=D_e a²；束缚能级 ε_v=ħω₀(v+½)-(ħω₀(v+½))²/(4D_e) \
与其 hν₀ 形式一致，相邻能级间距为 ħω₀(1-2x_e(v+1))，参数满足 λ=1/(2x_e)，满足 v+½<λ 的能级\
构成有限集合。 / MORSE: the quadratic term D_e a² of the Morse potential near r_e fixes the harmonic \
frequency ω₀=a√(2D_e/μ) via ½μω₀²=D_e a²; the bound energies ε_v=ħω₀(v+½)-(ħω₀(v+½))²/(4D_e) agree \
with their hν₀ form, successive spacings are ħω₀(1-2x_e(v+1)), the parameters satisfy λ=1/(2x_e), and \
the levels with v+½<λ form a finite set."

end
