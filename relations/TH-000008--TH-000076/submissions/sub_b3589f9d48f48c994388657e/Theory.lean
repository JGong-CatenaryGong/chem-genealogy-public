import Statements
import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Entry point

`ChemRelation.Result` lives in `Statements.lean`. The two interface files hold verbatim
copies of the accepted formalizations of the two cards, so the comparison is
against their Lean interfaces:

* `Proofs/LeftInterface.lean` — TH-000008, namespace `LZ`: the Landau–Zener model
  with `P_dia = exp(-Ξ)`, `Ξ = 2πV²/(ℏ|α|)`, `P_ad = 1 - P_dia`;
* `Proofs/RightInterface.lean` — TH-000076, namespace
  `ChemLean.Theory.HellmannFeynman`: the parameter-derivative theorem
  `dE/dλ = ⟨ψ|∂Ĥ/∂λ|ψ⟩` with its explicit bridge condition.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- A card endpoint, recorded as a summary of the interface actually used. -/
structure ComparedTheory where
  theory_no : String
  namespace_name : String
  main_declaration : String
  convention : QuantityConvention

/-- Left endpoint: the Landau–Zener card. -/
def leftEndpoint : ComparedTheory :=
  { theory_no := "TH-000008"
    namespace_name := "LZ"
    main_declaration := "LZ.landauZener_transition"
    convention :=
      { symbol := "V, α, ℏ"
        unit := "coherent SI: J, J/s, J·s"
        reference := "diabatic basis; linear sweep through the avoided crossing at t = 0" } }

/-- Right endpoint: the Hellmann–Feynman card. -/
def rightEndpoint : ComparedTheory :=
  { theory_no := "TH-000076"
    namespace_name := "ChemLean.Theory.HellmannFeynman"
    main_declaration := "ChemLean.Theory.HellmannFeynman.hellmann_feynman"
    convention :=
      { symbol := "∂E/∂λ"
        unit := "Hartree per parameter unit"
        reference := "exact normalized eigenstate" } }

end ChemRelation
