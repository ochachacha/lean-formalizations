module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# Detecting weak equivalences by lifting into fibrant targets
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace LeanFormalizations.Quasicategories

/-- Lifting against fibrations with fibrant codomain already implies weak
equivalence. Neither object of the given arrow needs to be fibrant. -/
theorem weakEquivalence_of_lifts_fibrantTargets {D : Type u} [Category.{v} D]
    [ModelCategory D] {X Y : D} (f : X ⟶ Y)
    (h : ∀ ⦃A B : D⦄ (p : A ⟶ B), IsFibrant B → Fibration p → HasLiftingProperty f p) :
    WeakEquivalence f := by
  let J := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from Y)
  let K := factorizationData (trivialCofibrations D) (fibrations D) (f ≫ J.i)
  have hz : IsFibrant J.Z := (isFibrant_iff _).2 ((fibration_iff _).2
    (terminal.hom_ext J.p (terminal.from J.Z) ▸ J.hp))
  have : HasLiftingProperty f K.p := h K.p hz ((fibration_iff _).2 K.hp)
  let a : CommSq K.i f K.p J.i := ⟨K.fac⟩
  have : HasLiftingProperty J.i K.p := hasLiftingProperty_of_wfs _ _ J.hi K.hp
  let b : CommSq a.lift J.i K.p (𝟙 J.Z) := ⟨a.fac_right.trans (Category.comp_id _).symm⟩
  -- The endomorphism fixes K.i, hence is a weak equivalence. The final
  -- fibration K.p is its retract in the arrow category.
  have fix : K.i ≫ K.p ≫ b.lift = K.i := by
    rw [← Category.assoc, K.fac, Category.assoc, b.fac_left, a.fac_left]
  have we : weakEquivalences D (K.p ≫ b.lift) :=
    (weakEquivalences D).of_precomp K.i _ K.hi.2 (fix.symm ▸ K.hi.2)
  let r : RetractArrow K.p (K.p ≫ b.lift) :=
    { i := Arrow.homMk (𝟙 K.Z) b.lift (Category.id_comp _)
      r := Arrow.homMk (𝟙 K.Z) K.p (by
        change 𝟙 _ ≫ K.p = (K.p ≫ b.lift) ≫ K.p
        rw [Category.id_comp, Category.assoc, b.fac_right, Category.comp_id])
      retract := Arrow.hom_ext _ _ (Category.id_comp _) b.fac_right }
  apply (weakEquivalence_iff _).2
  apply (weakEquivalences D).of_postcomp f J.i J.hi.2
  rw [← K.fac]
  exact (weakEquivalences D).comp_mem _ _ K.hi.2 (of_retract r we)

end LeanFormalizations.Quasicategories
