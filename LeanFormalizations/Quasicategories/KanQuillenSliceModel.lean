module

public import LeanFormalizations.Quasicategories.RightFibrationSliceModel
public import LeanFormalizations.Quasicategories.KanQuillenModel
public import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
public import Mathlib.AlgebraicTopology.ModelCategory.Over

/-!
# Slices of the Kan–Quillen model over Kan complexes

[Cisinski 3.1.8–9, pp. 76–77](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=92)
and the Kan-base comparison at the start of
[4.1.6, p. 138](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=154), 30 July 2026.
We construct named models and prove uniqueness from cofibrations and fibrant
objects alone. No model instance is installed globally.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace LeanFormalizations.Quasicategories.KanQuillen

open SSet RightFibrationCategory SimplicialComponents
open scoped Simplicial SSet.modelCategoryQuillen

attribute [local instance] model

/-- Pull the model back along the forgetful functor from the slice. -/
noncomputable abbrev sliceModel (S : SSet.{u}) : ModelCategory (Over S) :=
  ModelCategory.over S

private theorem right_of_kan {A B : SSet.{u}} (p : A ⟶ B) (h : Fibration p) :
    rightFibrations p := by
  have hJ := (HomotopicalAlgebra.fibration_iff p).1 h
  rw [kanFibrations_eq_left_inf_right] at hJ
  exact hJ.2

/-- The induced model is contravariant whenever the base is Kan (4.1.6). -/
theorem kanBase (S : SSet.{u}) [S.KanComplex] : @IsContravariantModel S (sliceModel S) where
  cof f := (cofibrations_over_iff S f).trans
    ((modelCategoryQuillen.cofibration_iff f.left).trans
      ⟨fun _ ↦ Over.mono_of_mono_left f, fun _ ↦ inferInstance⟩)
  fibrant X := by
    let t : X ⟶ Over.mk (𝟙 S) := Over.homMk X.hom (Category.comp_id _)
    rw [isFibrant_iff_of_isTerminal t Over.mkIdTerminal, fibrations_over_iff]
    change Fibration X.hom ↔ rightFibrations X.hom
    exact ⟨right_of_kan X.hom, fibration_of_rightFibrations_of_kanComplex X.hom⟩
  fib {X Y} f _ hY := by
    let t : Y ⟶ Over.mk (𝟙 S) := Over.homMk Y.hom (Category.comp_id _)
    let : Fibration Y.hom :=
      (fibrations_over_iff _ t).1 ((isFibrant_iff_of_isTerminal t Over.mkIdTerminal).1 hY)
    let : Y.left.KanComplex := isFibrant_of_fibration Y.hom
    rw [fibrations_over_iff]
    exact ⟨right_of_kan f.left, fibration_of_rightFibrations_of_kanComplex f.left⟩

/-- Even without assuming the third specification in 4.1.5, the first
two force equality with the induced model over a Kan base. -/
theorem slice_unique (S : SSet.{u}) [S.KanComplex] (M : ModelCategory (Over S))
    (hc : @cofibrations (Over S) _ M.categoryWithCofibrations = monomorphisms _)
    (hf : ∀ X, @IsFibrant (Over S) _ M.categoryWithFibrations _ X ↔ rightFibrations X.hom) :
    M = sliceModel S := by
  let _ : ModelCategory (Over S) := sliceModel S
  apply modelCategory_eq_of_cofibrations_of_isFibrant
  · rw [hc]
    funext X Y f
    exact propext (((cofibration_iff f).symm.trans ((kanBase S).cof f)).symm)
  · exact fun X ↦ (hf X).trans ((kanBase S).fibrant X).symm

/-- For arbitrary triangles over a Kan base, the component localization
detects precisely weak homotopy equivalences of the total spaces. -/
theorem isIso_sliceComponents_map_iff {S : SSet.{u}} [S.KanComplex]
    {X Y : Over S} (f : X ⟶ Y) :
    IsIso ((sliceComponents S).map f) ↔ IsIso (toKanHomotopyCategory.map f.left) :=
  ((kanBase S).weakEquivalence_iff_isIso f).symm.trans
    ((weakEquivalences_over_iff S f).trans (weakEquivalence_iff f.left))

/-- Over a Kan target, right cofinality is weak homotopy equivalence. -/
theorem isRightCofinal_iff {A B : SSet.{u}} [B.KanComplex] (f : A ⟶ B) :
    IsRightCofinal f ↔ IsIso (toKanHomotopyCategory.map f) :=
  (isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle f (𝟙 B))
    (rightFibrations.id_mem _)).symm.trans (isIso_sliceComponents_map_iff _)

end LeanFormalizations.Quasicategories.KanQuillen
