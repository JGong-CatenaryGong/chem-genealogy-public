/-
  Butler–Volmer 方程（TH-000042）—— 主定理

  中文：主定理 `butler_volmer_main` 及外电势单调性。
  英文：The main theorem `butler_volmer_main` and monotonicity in the applied potential.
-/
import Proofs.Linearization

namespace ChemLean.Theory.BV

open ButlerVolmer Filter
open scoped Topology

noncomputable section

/-- **外电势单调性**：$J(E)$ 关于 $E$ 严格递增。
    **Monotonicity in the applied potential**: $J(E)$ is strictly increasing in $E$. -/
theorem currentAtPotential_strictMono (M : ButlerVolmer) (E_eq : ℝ) :
    StrictMono (fun E => M.currentAtPotential E E_eq) := by
  intro E1 E2 h12
  show M.current (M.etaOf E1 E_eq) < M.current (M.etaOf E2 E_eq)
  rw [etaOf_eq, etaOf_eq]
  exact (current_strictMono M).1 (by linarith)

/-- **主定理**。 / **Main theorem**.

    参数 $j_0>0$、$\alpha_a>0$、$\alpha_c>0$、$n>0$、$F>0$、$R>0$、$T>0$ 由 `ButlerVolmer` 字段给出；
    结论：$j(0)=0$；$j$ 严格递增；$j(\eta)-j_0\frac{(\alpha_a+\alpha_c)nF}{RT}\eta=o(\eta)$（$\eta\to0$）；
    $\eta\to+\infty$ 时 $j/(j_0e^{a\eta})\to1$；$\eta\to-\infty$ 时 $-j/(j_0e^{-c\eta})\to1$。
    The positive parameters are carried by the `ButlerVolmer` fields; the conclusion is
    $j(0)=0$, strict monotonicity, $j(\eta)-j_0\frac{(\alpha_a+\alpha_c)nF}{RT}\eta=o(\eta)$ as $\eta\to0$,
    $j/(j_0e^{a\eta})\to1$ as $\eta\to+\infty$, and $-j/(j_0e^{-c\eta})\to1$ as $\eta\to-\infty$. -/
theorem butler_volmer_main (M : ButlerVolmer) :
    M.current 0 = 0
      ∧ StrictMono M.current
      ∧ (fun η : ℝ => M.current η - M.linearCurrent η) =o[nhds 0] (fun η : ℝ => η)
      ∧ Tendsto (fun η : ℝ => M.current η / (M.j0 * Real.exp (M.anodicRate * η)))
          atTop (nhds 1)
      ∧ Tendsto (fun η : ℝ => -M.current η / (M.j0 * Real.exp (-(M.cathodicRate * η))))
          atBot (nhds 1) := by
  obtain ⟨h0, _⟩ := current_zero M 0
  exact ⟨h0, (current_strictMono M).1, (current_linearization M).1,
    (current_tafel_anodic M).1, (current_tafel_cathodic M).1⟩

end

end ChemLean.Theory.BV
