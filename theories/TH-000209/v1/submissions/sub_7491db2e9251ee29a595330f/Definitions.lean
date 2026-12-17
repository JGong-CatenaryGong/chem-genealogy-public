import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Fermionic second quantization and Fock algebra: definitions (TH-000209)

Model class: finite-mode fermionic canonical-anticommutation algebra on `K` ordered
single-particle modes.

* `FOCK.Occ K` — occupation patterns `n : Fin K → Bool` (`n_i ∈ {0,1}`);
* `FOCK.Fock K` — the Fock space of real-valued functions on occupation patterns,
  a finite-dimensional real vector space with basis `FOCK.fockBasis`;
* `FOCK.jwSign n i` — the fixed-ordering (Jordan–Wigner) sign of mode `i` in the
  pattern `n`, i.e. `(-1)` raised to the number of occupied modes strictly below `i`;
* `FOCK.ann` / `FOCK.cre` — annihilation and creation operators as linear maps;
* `FOCK.anticomm` — the anticommutator `{A,B} = AB + BA`;
* `FOCK.numOp` / `FOCK.totalNum` — mode and total particle-number operators;
* `FOCK.vacuumVec` — the normalized vacuum state `|0⟩`.
-/

namespace FOCK

/-- Occupation pattern of the `K` ordered fermionic single-particle modes,
with `n i = true` meaning mode `i` is occupied. -/
abbrev Occ (K : ℕ) := Fin K → Bool

/-- The Fock space `ℱ` spanned by the occupation states `|n_1,…,n_K⟩`,
modelled as real-valued functions on occupation patterns. -/
abbrev Fock (K : ℕ) := Occ K → ℝ

/-- The fixed-ordering sign of mode `i` in the pattern `n`: `(-1)` raised to the
number of occupied modes `j < i`. This is the sign convention that makes the
operators obey the canonical anticommutation relations. -/
def jwSign {K : ℕ} (n : Occ K) (i : Fin K) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin K => j < i), (if n j = true then (-1 : ℝ) else 1)

/-- The occupation basis state `|n_1,…,n_K⟩`. -/
def fockBasis {K : ℕ} (n : Occ K) : Fock K := Pi.single n 1

/-- Action of the annihilation operator `a_i` on an occupation basis state. -/
def annBasis {K : ℕ} (i : Fin K) (n : Occ K) : Fock K :=
  if n i = true then jwSign n i • fockBasis (Function.update n i false) else 0

/-- Action of the creation operator `a_i†` on an occupation basis state. -/
def creBasis {K : ℕ} (i : Fin K) (n : Occ K) : Fock K :=
  if n i = false then jwSign n i • fockBasis (Function.update n i true) else 0

lemma annBasis_apply {K : ℕ} (i : Fin K) (n : Occ K) :
    annBasis i n =
      if n i = true then jwSign n i • fockBasis (Function.update n i false) else 0 := rfl

lemma creBasis_apply {K : ℕ} (i : Fin K) (n : Occ K) :
    creBasis i n =
      if n i = false then jwSign n i • fockBasis (Function.update n i true) else 0 := rfl

/-- Annihilation operator `a_i` as a real linear map on the Fock space. -/
def ann {K : ℕ} (i : Fin K) : Fock K →ₗ[ℝ] Fock K where
  toFun f := ∑ n : Occ K, f n • annBasis i n
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, mul_smul]

/-- Creation operator `a_i†` as a real linear map on the Fock space. -/
def cre {K : ℕ} (i : Fin K) : Fock K →ₗ[ℝ] Fock K where
  toFun f := ∑ n : Occ K, f n • creBasis i n
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, mul_smul]

/-- The anticommutator `{A,B} = AB + BA` of two operators on the Fock space. -/
def anticomm {K : ℕ} (A B : Fock K →ₗ[ℝ] Fock K) : Fock K →ₗ[ℝ] Fock K :=
  A.comp B + B.comp A

/-- The vacuum occupation pattern `n_i = 0` for every mode. -/
def vacuum (K : ℕ) : Occ K := fun _ => false

/-- The normalized vacuum state `|0⟩`. -/
def vacuumVec (K : ℕ) : Fock K := fockBasis (vacuum K)

/-- Mode occupation operator `n̂_i = a_i† a_i`. -/
def numOp {K : ℕ} (i : Fin K) : Fock K →ₗ[ℝ] Fock K := (cre i).comp (ann i)

/-- Total particle-number operator `N̂ = ∑_i n̂_i`. -/
def totalNum {K : ℕ} : Fock K →ₗ[ℝ] Fock K := ∑ i : Fin K, numOp i

/-- Shared-kernel quantity convention: mode occupation numbers and all Fock-space
counts in this theory are dimensionless. -/
def occupationConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "n_i"
    unit := "1"
    reference := "dimensionless mode occupation number (n_i ∈ {0,1})" }

/-- The recorded convention really is the dimensionless occupation-number
convention. -/
theorem occupationConvention_symbol : occupationConvention.symbol = "n_i" := rfl

/-! ### Concrete two-mode occupation patterns used by the witnesses -/

/-- Two-mode pattern with only mode `1` occupied. -/
def occOne1 : Occ 2 := fun i => decide (i = 1)

/-- Two-mode pattern with only mode `0` occupied. -/
def occOne0 : Occ 2 := fun i => decide (i = 0)

/-- Two-mode pattern with both modes occupied. -/
def occFull2 : Occ 2 := fun _ => true

end FOCK
