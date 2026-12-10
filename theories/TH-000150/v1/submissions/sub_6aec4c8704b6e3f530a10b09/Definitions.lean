/-
Copyright: ChemLean formalization of TH-000150 (HOSOYA).

Hosoya index on finite simple graphs, the path and cycle families, and the
edge-index bookkeeping used for the matching recurrences.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.Fib.Basic

namespace Hosoya

open Finset

variable {V : Type*}

/-! ### Matchings and the Hosoya index -/

/-- A family of unordered vertex pairs is *edge disjoint* when any two distinct
members share no vertex.  Used to select matchings inside a powerset. -/
def EdgeDisjoint [DecidableEq V] (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset

theorem edgeDisjoint_iff [DecidableEq V] {M : Finset (Sym2 V)} :
    EdgeDisjoint M ↔ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset := Iff.rfl


instance instDecidableEdgeDisjoint [DecidableEq V] (M : Finset (Sym2 V)) :
    Decidable (EdgeDisjoint M) :=
  inferInstanceAs (Decidable (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e.toFinset f.toFinset))

instance instDecidablePredEdgeDisjoint [DecidableEq V] : DecidablePred (EdgeDisjoint (V := V)) :=
  fun M => instDecidableEdgeDisjoint M

/-- The edges of `G` collected as a `Finset` of unordered pairs.  This is the
computable version of `G.edgeFinset`; both have the same members. -/
def edgePairs (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  ((univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)).image (fun p => Sym2.mk p.1 p.2)

/-- The **Hosoya index** `Z(G)`: the number of matchings of `G`, where a matching
is a set of pairwise vertex-disjoint edges.  The empty set of edges is a matching,
so it is counted exactly once. -/
def hosoyaIndex (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : ℕ :=
  ((edgePairs G).powerset.filter EdgeDisjoint).card

/-! ### Chains of consecutive edge slots on `ℕ` -/

/-- The `i`-th unit edge `{i, i+1}` of the infinite path on `ℕ`. -/
def unitEdge (i : ℕ) : Sym2 ℕ := Sym2.mk i (i + 1)

/-- The `k` consecutive edge slots starting at offset `a`, i.e. the edges
`{a, a+1}, {a+1, a+2}, …, {a+k-1, a+k}`. -/
def chainEdgesFrom (a k : ℕ) : Finset (Sym2 ℕ) :=
  (range k).image (fun i => unitEdge (a + i))

/-- The number of matchings confined to `k` consecutive edge slots starting at `a`. -/
def chainMatchFrom (a k : ℕ) : ℕ :=
  ((chainEdgesFrom a k).powerset.filter EdgeDisjoint).card

/-! ### Paths and cycles -/

/-- The path `P_n` on `Fin n`: consecutive vertices are adjacent. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- The cycle `C_n` on `Fin n`: vertex `i` is adjacent to `i + 1` modulo `n`.
The extra `i ≠ j` conjunct keeps the relation loopless in the degenerate cases
`n ≤ 2`; for `n ≥ 3` this is the usual cycle graph. -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance decidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun i j => inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

instance decidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun i j => inferInstanceAs
    (Decidable (i ≠ j ∧ ((i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1)))

/-- The edge `{0, n-1}` of `C_n`, i.e. the edge that closes the path `P_n` up into a cycle. -/
def closingEdge (n : ℕ) (hn : 1 ≤ n) : Sym2 (Fin n) :=
  Sym2.mk ⟨0, by omega⟩ ⟨n - 1, by omega⟩

/-- Lucas numbers normalised as in the theory card: `L₁ = 1`, `L₂ = 3`. -/
def lucas (n : ℕ) : ℕ := Nat.fib (n - 1) + Nat.fib (n + 1)

end Hosoya
