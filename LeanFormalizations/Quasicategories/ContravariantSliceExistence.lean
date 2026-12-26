module

public import LeanFormalizations.Quasicategories.ContravariantSliceModel
public import LeanFormalizations.Quasicategories.KanQuillenSliceModel

/-!
# The contravariant slice model over a Kan base

This import exposes existence of the contravariant model and its comparison
with the induced Kan–Quillen slice model.
-/

public section

open HomotopicalAlgebra

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

variable (S : SSet.{u})

/-- The specified model specializes to the induced Kan–Quillen structure
when the base is Kan. -/
theorem sliceModel_eq_kan [S.KanComplex] : sliceModel S = KanQuillen.sliceModel S := by
  let := KanQuillen.sliceModel S
  exact (unique (factors S) (KanQuillen.sliceModel S) (KanQuillen.kanBase S).classes.1
    (KanQuillen.kanBase S).fibrant).symm

end LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant
