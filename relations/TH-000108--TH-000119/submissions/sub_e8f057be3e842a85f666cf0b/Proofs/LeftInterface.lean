/-
  Relation interface copy — LEFT theory TH-000108 (Legendre Transformation of
  Thermodynamic Potentials), version 3, submission sub_d5eebc4cdfe658eabdab5f46.

  Source: theories/TH-000108/v3/submissions/sub_d5eebc4cdfe658eabdab5f46.
  The declarations are copied verbatim from `Definitions.lean` and
  `Proofs/Basic.lean` of that artifact; names and signatures are unchanged.
  The aggregate imports (`import Proofs.Basic`, `import Definitions`) are
  replaced by a self-contained verbatim union so that no module name clashing
  with the right interface arises.  Nothing is added to the left theory.
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace Legendre

open ChemLean.Kernel
open scoped BigOperators

/- ── verbatim from TH-000108 Definitions.lean ── -/

structure Process (m : ℕ) where
  T : ℝ → ℝ
  T' : ℝ → ℝ
  p : ℝ → ℝ
  p' : ℝ → ℝ
  S : ℝ → ℝ
  S' : ℝ → ℝ
  V : ℝ → ℝ
  V' : ℝ → ℝ
  U : ℝ → ℝ
  n : Fin m → ℝ → ℝ
  n' : Fin m → ℝ → ℝ
  μ : Fin m → ℝ → ℝ
  hasDeriv_T : ∀ t, HasDerivAt T (T' t) t
  hasDeriv_p : ∀ t, HasDerivAt p (p' t) t
  hasDeriv_S : ∀ t, HasDerivAt S (S' t) t
  hasDeriv_V : ∀ t, HasDerivAt V (V' t) t
  hasDeriv_n : ∀ i t, HasDerivAt (n i) (n' i t) t
  first_law : ∀ t,
    HasDerivAt U (T t * S' t - p t * V' t + ∑ i, μ i t * n' i t) t

namespace Process

variable {m : ℕ} (M : Process m)

def F (t : ℝ) : ℝ := M.U t - M.T t * M.S t

def H (t : ℝ) : ℝ := M.U t + M.p t * M.V t

def G (t : ℝ) : ℝ := M.U t - M.T t * M.S t + M.p t * M.V t

@[simp]
theorem F_def (t : ℝ) : M.F t = M.U t - M.T t * M.S t := rfl

@[simp]
theorem H_def (t : ℝ) : M.H t = M.U t + M.p t * M.V t := rfl

@[simp]
theorem G_def (t : ℝ) : M.G t = M.U t - M.T t * M.S t + M.p t * M.V t := rfl

theorem F_eq_H_sub_TS_sub_pV (t : ℝ) :
    M.F t = M.H t - M.T t * M.S t - M.p t * M.V t := by
  rw [F_def, H_def]
  ring

theorem H_eq_F_add_TS_add_pV (t : ℝ) :
    M.H t = M.F t + M.T t * M.S t + M.p t * M.V t := by
  rw [F_def, H_def]
  ring

theorem G_eq_F_add_pV (t : ℝ) : M.G t = M.F t + M.p t * M.V t := by
  rw [G_def, F_def]

theorem G_eq_H_sub_TS (t : ℝ) : M.G t = M.H t - M.T t * M.S t := by
  rw [G_def, H_def]
  ring

end Process

/- ── verbatim from TH-000108 Proofs/Basic.lean (process part) ── -/

namespace Process

variable {m : ℕ} (M : Process m)

theorem hasDerivAt_U (t : ℝ) :
    HasDerivAt M.U (M.T t * M.S' t - M.p t * M.V' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t :=
  M.first_law t

theorem hasDerivAt_T_mul_S (t : ℝ) :
    HasDerivAt (fun s => M.T s * M.S s)
      (M.T' t * M.S t + M.T t * M.S' t) t :=
  (M.hasDeriv_T t).mul (M.hasDeriv_S t)

theorem hasDerivAt_p_mul_V (t : ℝ) :
    HasDerivAt (fun s => M.p s * M.V s)
      (M.p' t * M.V t + M.p t * M.V' t) t :=
  (M.hasDeriv_p t).mul (M.hasDeriv_V t)

theorem hasDerivAt_F (t : ℝ) :
    HasDerivAt M.F (-(M.S t) * M.T' t - M.p t * M.V' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t := by
  have h := (M.hasDerivAt_U t).sub (M.hasDerivAt_T_mul_S t)
  convert h using 1
  · ext s
    simp [F]
  · ring

theorem hasDerivAt_H (t : ℝ) :
    HasDerivAt M.H (M.T t * M.S' t + M.V t * M.p' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t := by
  have h := (M.hasDerivAt_U t).add (M.hasDerivAt_p_mul_V t)
  convert h using 1
  · ext s
    simp [H]
  · ring

theorem hasDerivAt_G (t : ℝ) :
    HasDerivAt M.G (-(M.S t) * M.T' t + M.V t * M.p' t +
      ∑ i : Fin m, M.μ i t * M.n' i t) t := by
  have h := ((M.hasDerivAt_U t).sub (M.hasDerivAt_T_mul_S t)).add
    (M.hasDerivAt_p_mul_V t)
  convert h using 1
  · ext s
    simp [G]
  · ring

theorem hasDerivAt_F_fixed_volume (t : ℝ) (hV : M.V' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.F (-(M.S t) * M.T' t) t := by
  have h := M.hasDerivAt_F t
  convert h using 1; simp [hV, hn]

theorem hasDerivAt_F_fixed_temperature (t : ℝ) (hT : M.T' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.F (-(M.p t) * M.V' t) t := by
  have h := M.hasDerivAt_F t
  convert h using 1; simp [hT, hn]

theorem hasDerivAt_H_fixed_pressure (t : ℝ) (hp : M.p' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.H (M.T t * M.S' t) t := by
  have h := M.hasDerivAt_H t
  convert h using 1; simp [hp, hn]

theorem hasDerivAt_H_fixed_entropy (t : ℝ) (hS : M.S' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.H (M.V t * M.p' t) t := by
  have h := M.hasDerivAt_H t
  convert h using 1; simp [hS, hn]

theorem hasDerivAt_G_fixed_pressure_temperature (t : ℝ) (hp : M.p' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.G (-(M.S t) * M.T' t) t := by
  have h := M.hasDerivAt_G t
  convert h using 1; simp [hp, hn]

theorem hasDerivAt_G_fixed_temperature (t : ℝ) (hT : M.T' t = 0)
    (hn : ∀ i, M.n' i t = 0) :
    HasDerivAt M.G (M.V t * M.p' t) t := by
  have h := M.hasDerivAt_G t
  convert h using 1; simp [hT, hn]

end Process

structure HelmholtzConjugate where
  U : ℝ → ℝ
  S : ℝ → ℝ
  S' : ℝ → ℝ
  hasDeriv_S : ∀ T, HasDerivAt S (S' T) T
  conjugate : ∀ T, HasDerivAt U T (S T)

namespace HelmholtzConjugate

variable (C : HelmholtzConjugate)

def transform (T : ℝ) : ℝ := C.U (C.S T) - T * C.S T

theorem hasDerivAt_transform (T : ℝ) :
    HasDerivAt C.transform (-(C.S T)) T := by
  have hchain : HasDerivAt (fun z => C.U (C.S z)) (T * C.S' T) T :=
    HasDerivAt.comp T (C.conjugate T) (C.hasDeriv_S T)
  have hid : HasDerivAt (fun z : ℝ => z) 1 T := hasDerivAt_id' T
  have hprod : HasDerivAt (fun z => z * C.S z) (C.S T + T * C.S' T) T := by
    convert hid.mul (C.hasDeriv_S T) using 1
    ring
  have h := hchain.sub hprod
  convert h using 1
  · ext z
    simp [transform]
  · ring

noncomputable def quadratic : HelmholtzConjugate where
  U := fun s => s ^ 2 / 2
  S := fun T => T
  S' := fun _ => 1
  hasDeriv_S := by
    intro T
    simpa using hasDerivAt_id' T
  conjugate := by
    intro T
    have h : HasDerivAt (fun s : ℝ => s ^ 2) (2 * T) T := by
      convert (hasDerivAt_id' T).pow 2 using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((2 * T) / 2) T :=
      h.div_const 2
    convert h2 using 1
    ring

end HelmholtzConjugate

structure EnthalpyConjugate where
  U : ℝ → ℝ
  V : ℝ → ℝ
  V' : ℝ → ℝ
  hasDeriv_V : ∀ p, HasDerivAt V (V' p) p
  conjugate : ∀ p, HasDerivAt U (-p) (V p)

namespace EnthalpyConjugate

variable (C : EnthalpyConjugate)

def transform (p : ℝ) : ℝ := C.U (C.V p) + p * C.V p

theorem hasDerivAt_transform (p : ℝ) :
    HasDerivAt C.transform (C.V p) p := by
  have hchain : HasDerivAt (fun z => C.U (C.V z)) ((-p) * C.V' p) p :=
    HasDerivAt.comp p (C.conjugate p) (C.hasDeriv_V p)
  have hid : HasDerivAt (fun z : ℝ => z) 1 p := hasDerivAt_id' p
  have hprod : HasDerivAt (fun z => z * C.V z) (C.V p + p * C.V' p) p := by
    convert hid.mul (C.hasDeriv_V p) using 1
    ring
  have h := hchain.add hprod
  convert h using 1
  · ext z
    simp [transform]
  · ring

end EnthalpyConjugate

end Legendre
