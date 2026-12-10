import Definitions

/-!
# Statement forms for the Hosoya index recurrences (card `TH-000150`)

Each `Prop` below is the Lean rendering of one sentence of the theory card; the proofs live in
`Proofs/`.  The card states its content for *unweighted simple graphs* whose matching enumerator
counts every matching, the empty one included exactly once.  `Hosoya.hosoyaIndex` is defined on
an arbitrary `SimpleGraph V` with `[Fintype V]`, and the two families entering the card are
`Hosoya.pathGraph n` (`Pₙ` on `Fin n`) and `Hosoya.cycleGraph n` (`Cₙ`, with the extra `i ≠ j`
conjunct that keeps the relation loopless for `n ≤ 2`).
-/

namespace Hosoya

/-- Card: the two base cases `Z(P₀) = Z(P₁) = 1`. -/
def PathBaseStatement : Prop :=
  hosoyaIndex (pathGraph 0) = 1 ∧ hosoyaIndex (pathGraph 1) = 1

/-- Card: the edge-inclusion/exclusion recurrence `Z(Pₙ) = Z(Pₙ₋₁) + Z(Pₙ₋₂)` for `n ≥ 2`,
written in the shifted form that carries the hypotheses in the indices. -/
def PathRecurrenceStatement : Prop :=
  ∀ n : ℕ, hosoyaIndex (pathGraph (n + 2)) =
    hosoyaIndex (pathGraph (n + 1)) + hosoyaIndex (pathGraph n)

/-- Card: with `F₁ = F₂ = 1`, the closed form `Z(Pₙ) = Fₙ₊₁`. -/
def PathFibStatement : Prop :=
  ∀ n : ℕ, hosoyaIndex (pathGraph n) = Nat.fib (n + 1)

/-- Card: the cycle split `Z(Cₙ) = Z(Pₙ) + Z(Pₙ₋₂)` for `n ≥ 3`, obtained by conditioning on
the closing edge `{0, n-1}`. -/
def CycleSplitStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    hosoyaIndex (cycleGraph n) = hosoyaIndex (pathGraph n) + hosoyaIndex (pathGraph (n - 2))

/-- Card: the cycle closed form `Z(Cₙ) = Lₙ` for the Lucas sequence `L₁ = 1`, `L₂ = 3`. -/
def CycleLucasStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → hosoyaIndex (cycleGraph n) = lucas n

/-- Card: the empty matching is counted exactly once.  The edgeless graphs on zero and on two
vertices have exactly one matching, namely the empty one. -/
def EmptyMatchingStatement : Prop :=
  hosoyaIndex (⊥ : SimpleGraph (Fin 0)) = 1 ∧ hosoyaIndex (⊥ : SimpleGraph (Fin 2)) = 1

/-- Non-vacuity witness for the theory: the enumeration really computes the classical values
`Z(P₄) = 5`, `Z(P₅) = 8`, `Z(C₃) = 4`, `Z(C₅) = 11`, which agree with `Fₙ₊₁` and `Lₙ`. -/
def NontrivialityStatement : Prop :=
  hosoyaIndex (pathGraph 4) = 5 ∧ hosoyaIndex (pathGraph 5) = 8 ∧
    hosoyaIndex (cycleGraph 3) = 4 ∧ hosoyaIndex (cycleGraph 5) = 11

end Hosoya
