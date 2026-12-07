import ChemLean.Kernel.StatMech
import Mathlib.Data.Fintype.BigOperators

namespace Jarzynski
open ChemLean.Kernel
noncomputable section

def ensemble (e : Bool → ℝ) : DiscreteEnsemble Bool where
  energy := e
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => zero_lt_one
  beta := 1
  beta_pos := zero_lt_one
  nonempty := inferInstance

def initial := ensemble (fun i => if i then 1 else 0)
def final := ensemble (fun i => if i then 0 else 2)
def work (i : Bool) : ℝ := if i then -1 else 2
def deltaF : ℝ := -Real.log final.partitionFunction + Real.log initial.partitionFunction
def expWork : ℝ := initial.ensembleAverage (fun i => Real.exp (-initial.beta * work i))

theorem partition_values :
    initial.partitionFunction = 1 + Real.exp (-1) ∧
    final.partitionFunction = 1 + Real.exp (-2) := by
  simp [initial, final, ensemble, DiscreteEnsemble.partitionFunction,
    DiscreteEnsemble.boltzmannWeight, add_comm]

theorem probability_values :
    initial.prob false = 1 / initial.partitionFunction ∧
    initial.prob true = Real.exp (-1) / initial.partitionFunction := by
  simp [DiscreteEnsemble.prob, DiscreteEnsemble.boltzmannWeight, initial, ensemble]

end
end Jarzynski
