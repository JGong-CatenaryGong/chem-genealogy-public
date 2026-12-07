import Definitions

namespace ERISYM

def Eightfold {ι : Type*} (v : Quartet ι → ℝ) (a b : ι × ι) : Prop :=
  v (a,b) = v (a.swap,b) ∧ v (a,b) = v (a,b.swap) ∧
  v (a,b) = v (a.swap,b.swap) ∧ v (a,b) = v (b,a) ∧
  v (a,b) = v (b.swap,a) ∧ v (a,b) = v (b,a.swap) ∧
  v (a,b) = v (b.swap,a.swap)

end ERISYM
