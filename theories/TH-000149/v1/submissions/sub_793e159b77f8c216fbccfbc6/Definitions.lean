import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Wiener index and edge cuts

This module gives local provisional definitions for the finite unweighted tree model.
`unorderedPairs` selects each two-element vertex set exactly once using a linear order;
the order is only a reporting convention and does not change the represented mathematics.
`cutSide` is the component of one endpoint after deleting the edge, represented by the
chosen quotient representative `e.out`.
-/

namespace Wiener

open scoped BigOperators
open SimpleGraph

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Finite vertex sets have finitely many connected components. -/
noncomputable instance connectedComponentFintype (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := Fintype.ofFinite _

/-- Ordered representatives of unordered two-element vertex subsets. -/
def unorderedPairs : Finset (V × V) :=
  (Finset.univ : Finset V).offDiag.filter (fun p => p.1 < p.2)

/-- The Wiener index: the sum of distances over unordered pairs of distinct vertices. -/
def wienerIndex (G : SimpleGraph V) : ℕ :=
  ∑ p ∈ unorderedPairs, G.dist p.1 p.2

/-- The side of the cut made by `e` containing the first endpoint of its representative. -/
def cutSide (G : SimpleGraph V) (e : Sym2 V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (G.deleteEdges {e}).Reachable v e.out.1)

/-- Component of endpoint `a` after deleting the edge `s(a,b)`. -/
def endpointSide (G : SimpleGraph V) (a b : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (G.deleteEdges {s(a, b)}).Reachable v a)

/-- Number of vertices in the selected component after deleting `e`. -/
def cutSize (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  (cutSide G e).card

/-- Contribution of `e`: the product of the two cut-component sizes. -/
def edgeContribution (G : SimpleGraph V) (e : Sym2 V) : ℕ :=
  cutSize G e * (Fintype.card V - cutSize G e)

/-- Whether the unique path between the endpoints of `p` must use `e`. -/
def Separated (G : SimpleGraph V) (e : Sym2 V) (p : V × V) : Prop :=
  ¬ (G.deleteEdges {e}).Reachable p.1 p.2

/-- Numeric indicator that deleting `e` separates two vertices. -/
def separatedIndicator (G : SimpleGraph V) (e : Sym2 V) (u v : V) : ℕ := by
  classical
  exact if ¬ (G.deleteEdges {e}).Reachable u v then 1 else 0

/-- Unordered pairs whose unique tree path uses `e`. -/
def separatedPairs (G : SimpleGraph V) (e : Sym2 V) : Finset (V × V) := by
  classical
  exact unorderedPairs.filter (fun p => Separated G e p)

/-- Unordered vertex pairs whose endpoints lie on opposite sides of a finset cut. -/
def crossingPairs (S : Finset V) : Finset (V × V) :=
  unorderedPairs.filter (fun p =>
    (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))

/-- Sort a pair; used only to give a bijection with unordered-pair representatives. -/
def orientPair (p : V × V) : V × V :=
  if p.1 < p.2 then p else (p.2, p.1)

/-- Pairs lying in one connected component, with disconnected pairs omitted. -/
def forestIndex (G : SimpleGraph V) : ℕ := by
  classical
  exact ∑ p ∈ unorderedPairs,
    if G.Reachable p.1 p.2 then G.dist p.1 p.2 else 0

/-- Wiener contribution of one connected component, expressed in ambient vertices. -/
def componentWiener (G : SimpleGraph V) (c : G.ConnectedComponent) : ℕ := by
  classical
  exact ∑ p ∈ unorderedPairs,
    if p.1 ∈ c.supp ∧ p.2 ∈ c.supp then G.dist p.1 p.2 else 0

@[simp] lemma mem_unorderedPairs {p : V × V} :
    p ∈ unorderedPairs ↔ p.1 ≠ p.2 ∧ p.1 < p.2 := by
  simp [unorderedPairs]

@[simp] lemma mem_endpointSide {G : SimpleGraph V} {a b v : V} :
    v ∈ endpointSide G a b ↔ (G.deleteEdges {s(a, b)}).Reachable v a := by
  classical
  simp [endpointSide]

@[simp] lemma mem_cutSide {G : SimpleGraph V} {e : Sym2 V} {v : V} :
    v ∈ cutSide G e ↔ (G.deleteEdges {e}).Reachable v e.out.1 := by
  classical
  simp [cutSide]

@[simp] lemma mem_crossingPairs {S : Finset V} {p : V × V} :
    p ∈ crossingPairs S ↔ p ∈ unorderedPairs ∧
      ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)) := by
  simp [crossingPairs]

lemma cutSize_add_card_compl (G : SimpleGraph V) (e : Sym2 V) :
    cutSize G e + (cutSide G e)ᶜ.card = Fintype.card V := by
  exact Finset.card_add_card_compl (cutSide G e)

lemma edgeContribution_eq_cutSize_mul_compl (G : SimpleGraph V) (e : Sym2 V) :
    edgeContribution G e = cutSize G e * (cutSide G e)ᶜ.card := by
  rw [edgeContribution, cutSize, Finset.card_compl]

end

end Wiener
