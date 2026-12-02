/-
  Theory TH-000002 — Conical Intersection (锥形交叉)
  Root module of the formalization artifact / 形式化工件的根模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对依赖核坐标的实对称二态哈密顿量 $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$，
  本征值为 $(a+d)/2 \pm \sqrt{((a-d)/2)^2+b^2}$，能隙为
  $\sqrt{(a-d)^2+4b^2}$。因此能隙等于零当且仅当 $a=d$ 且 $b=0$。该结论只是
  所声明二态模型的代数简并条件，并不自动给出所有分子交叉的分类，也不声称每个
  交叉都是锥形交叉。

  Theory Card (statement_en):
  For a real symmetric two-state Hamiltonian $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$
  depending on nuclear coordinates, its eigenvalues are
  $(a+d)/2 \pm \sqrt{((a-d)/2)^2+b^2}$, hence the energy gap is
  $\sqrt{(a-d)^2+4b^2}$. Therefore the gap vanishes if and only if $a=d$ and
  $b=0$. This is an algebraic degeneracy condition for the declared two-state
  model; it does not by itself classify all molecular intersections or assert
  that every crossing is conical.

  Module layout / 模块布局:
  * `Definitions` — the two-state real symmetric matrix `CI.hamiltonian`, the
    closed forms `CI.meanEnergy`, `CI.eigenSqrt`, `CI.upperEigenvalue`,
    `CI.lowerEigenvalue`, the gap `CI.gap`, the characteristic determinant
    `CI.charDet`, the spectral predicate `CI.IsEigenvalue`, the splitting
    coordinates `CI.splittingGap`, the nuclear-coordinate family
    `CI.TwoStateSurface` with its degeneracy and crossing sets, and the shared
    kernel instantiation `CI.spectralModel`.
  * `Proofs.Basic` — the characteristic polynomial is
    $(λ-a)(λ-d)-b^2$ and factors as $(λ-λ_+)(λ-λ_-)$; the eigenvalues of the
    matrix are exactly the two closed forms; Vieta identities; the gap formula
    $\sqrt{(a-d)^2+4b^2}$; the degeneracy criterion `gap = 0 ↔ a = d ∧ b = 0`;
    invariance under swapping the states and under shifting the energy zero;
    the conical homogeneity $2\sqrt{(tx)^2+(ty)^2}=t\cdot2\sqrt{x^2+y^2}$ for
    $t\ge0$; the pointwise nuclear-coordinate versions; and the
    `SpectralModel` ground-level characterization.
  * `Proofs.Examples` — concrete numerical witnesses: the fully degenerate
    case `gap 0 0 0 = 0`, the Pythagorean case $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$
    with eigenvalues `4`, `-1` and gap `5` (with explicit eigenvectors), the
    avoided crossing $a=d=0$, $b=1$ with gap `2`, the zero-coupling crossing
    $a=1$, $d=-1$ with gap `2`, energy-shift invariance, and a nuclear-coordinate
    family $a(x)=x$, $b(x)=x$, $d(x)=0$ degenerate only at $x=0$.
  * `Proofs` — proof hub re-exporting the two `Proofs.*` modules.
  * `Statements` — the card-level statements: `eigenvalues_closed_form`,
    `gap_formula`, `degeneracy_criterion`, the primary result
    `conical_intersection_criterion`, `degeneracy_set`, `crossing_gap_pos`, and
    `spectral_ground_degeneracy`.

  Scope notes / 范围说明:
  * Everything is the algebra of the declared real symmetric two-state model.
    The nuclear-coordinate type `X` is arbitrary; no topology, smoothness or
    metric is assumed and all statements are pointwise in `x`.
  * "Eigenvalue" is the standard matrix notion: existence of a nonzero real
    eigenvector; `CI.isEigenvalue_iff_charDet` connects it to the characteristic
    determinant, and both closed forms are shown to be realized by eigenvectors.
  * The word "conical" appears only in the degree-one homogeneity of the gap in
    the two-dimensional splitting/coupling plane.  The card explicitly does not
    classify all molecular intersections and does not assert that every
    crossing is conical; the artifact makes no such claim either.  The crossing
    case $a=d$, $b\ne0$ is an avoided crossing with strictly positive gap
    (`CI.TwoStateSurface.gapAt_pos_of_crossing_of_coupling_ne_zero`).
  * No additional mathematical or physical premise is used: `report.json`
    records `premise_gaps = []`.  The Born–Oppenheimer two-state truncation and
    the orthonormal two-state basis are the card's declared model, not hidden
    assumptions.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Spectral` (which transitively provides
  `Units` and `Dimensions`).  The umbrella `Mathlib` module is deliberately
  avoided.  The artifact contains no placeholder proof and no custom
  foundational declaration.
-/
import Statements
