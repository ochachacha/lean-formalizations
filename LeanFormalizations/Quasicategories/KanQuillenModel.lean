module

public import LeanFormalizations.Quasicategories.KanQuillenCriterion
public import LeanFormalizations.Quasicategories.BoundaryFactorization
public import LeanFormalizations.CategoryTheory.ModelCategoryRecognition

/-!
# The Kan–Quillen model on simplicial sets

Cisinski 3.1.8–9, pp. 76–77, 30 July 2026. The named model uses weak
homotopy equivalences detected in the Kan localization.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace LeanFormalizations.Quasicategories

section Uniqueness

variable {D : Type u} [Category.{v} D] {X Y : D}

private theorem extend [ModelCategory D] (i : X ⟶ Y) (hi : trivialCofibrations D i)
    {Z : D} (hz : IsFibrant Z) (a : X ⟶ Z) : ∃ d : Y ⟶ Z, i ≫ d = a := by
  have : HasLiftingProperty i (terminal.from Z) :=
    hasLiftingProperty_of_wfs _ _ hi ((isFibrant_iff _).1 hz).1
  let sq : CommSq a i (terminal.from Z) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

-- A relative cylinder lets us correct an arbitrary extension into the
-- domain of p to a lift over its codomain.
private theorem correct [ModelCategory D] (i : X ⟶ Y) {T : D}
    (k : pushout i i ⟶ T) (r : T ⟶ Y) (hi : cofibrations D i)
    (hk : cofibrations D k) (hr : trivialFibrations D r)
    (fac : k ≫ r = pushout.desc (𝟙 Y) (𝟙 Y) rfl)
    (ei : ∀ {Z : D}, IsFibrant Z → ∀ a : X ⟶ Z, ∃ d : Y ⟶ Z, i ≫ d = a)
    (ek : ∀ {Z : D}, IsFibrant Z → ∀ a : pushout i i ⟶ Z, ∃ d : T ⟶ Z, k ≫ d = a) :
    weakEquivalences D i := by
  have hl : trivialCofibrations D (pushout.inl i i ≫ k) := by
    refine ⟨(cofibrations D).comp_mem _ _ (pushout_inl i i hi) hk,
      (weakEquivalences D).of_postcomp _ r hr.2 ?_⟩
    rw [Category.assoc, fac, pushout.inl_desc]
    exact (weakEquivalences D).id_mem _
  apply (weakEquivalence_iff i).1
  apply weakEquivalence_of_lifts_fibrantTargets
  intro U V p hV hp
  have : HasLiftingProperty (pushout.inl i i ≫ k) p :=
    hasLiftingProperty_of_wfs _ _ hl hp.1
  constructor
  intro a b sq
  obtain ⟨d, hd⟩ := ei (isFibrant_of_fibration p) a
  have w : i ≫ d ≫ p = i ≫ b := by rw [← Category.assoc, hd, sq.w]
  obtain ⟨H, hH⟩ := ek hV (pushout.desc (d ≫ p) b w)
  let s : CommSq d (pushout.inl i i ≫ k) p H :=
    ⟨by rw [Category.assoc, hH, pushout.inl_desc]⟩
  exact ⟨⟨⟨pushout.inr i i ≫ k ≫ s.lift,
    by rw [← pushout.condition_assoc, ← Category.assoc _ k, s.fac_left, hd],
    by rw [Category.assoc, Category.assoc, s.fac_right, hH, pushout.inr_desc]⟩⟩⟩

private abbrev cof (M : ModelCategory D) := @cofibrations D _ M.categoryWithCofibrations
private abbrev we (M : ModelCategory D) := @weakEquivalences D _ M.categoryWithWeakEquivalences

-- Factor a weak equivalence in M. The last map is a trivial fibration in
-- both models. Factor the relative codiagonal of the first map in M as
-- well. Both cofibrations then extend into every N-fibrant object.
private theorem compareWE (M N : ModelCategory D) (hc : cof M = cof N)
    (hf : ∀ Z, @IsFibrant D _ M.categoryWithFibrations _ Z ↔
      @IsFibrant D _ N.categoryWithFibrations _ Z) : we M ≤ we N := by
  let _ : ModelCategory D := M
  have ht : trivialFibrations D = @trivialFibrations D _ N.categoryWithFibrations
      N.categoryWithWeakEquivalences := by
    refine (cofibrations_rlp D).symm.trans ((congrArg rlp hc).trans ?_)
    let _ : ModelCategory D := N
    exact cofibrations_rlp D
  intro A B f h
  let F := factorizationData (cofibrations D) (trivialFibrations D) f
  have hi : trivialCofibrations D F.i :=
    ⟨F.hi, (weakEquivalences D).of_postcomp _ _ F.hp.2 (by rw [F.fac]; exact h)⟩
  let δ : pushout F.i F.i ⟶ F.Z := pushout.desc (𝟙 F.Z) (𝟙 F.Z) rfl
  let K := factorizationData (cofibrations D) (trivialFibrations D) δ
  have hw : weakEquivalences D δ := by
    apply (weakEquivalences D).of_precomp (pushout.inl F.i F.i) _ (pushout_inl _ _ hi).2
    unfold δ
    rw [pushout.inl_desc]
    exact (weakEquivalences D).id_mem _
  have hk : trivialCofibrations D K.i :=
    ⟨K.hi, (weakEquivalences D).of_postcomp _ _ K.hp.2 (K.fac.symm ▸ hw)⟩
  let _ : ModelCategory D := N
  rw [← F.fac]
  exact (weakEquivalences D).comp_mem _ _
    (correct F.i K.i K.p (hc.le _ F.hi) (hc.le _ K.hi) (ht ▸ K.hp) K.fac
      (fun {Z} hz ↦ @extend D _ _ _ M _ hi Z ((hf Z).2 hz))
      (fun {Z} hz ↦ @extend D _ _ _ M _ hk Z ((hf Z).2 hz)))
    (show trivialFibrations D F.p from ht ▸ F.hp).2

/-- Cofibrations and fibrant objects determine the entire model structure. -/
theorem modelCategory_eq_of_cofibrations_of_isFibrant (M N : ModelCategory D)
    (hc : @cofibrations D _ M.categoryWithCofibrations =
      @cofibrations D _ N.categoryWithCofibrations)
    (hf : ∀ Z, @IsFibrant D _ M.categoryWithFibrations _ Z ↔
      @IsFibrant D _ N.categoryWithFibrations _ Z) : M = N := by
  have hw := le_antisymm (compareWE M N hc hf)
    (compareWE N M hc.symm fun Z ↦ (hf Z).symm)
  have fib (L : ModelCategory D) :
      @fibrations D _ L.categoryWithFibrations = (cof L ⊓ we L).rlp := by
    let _ : ModelCategory D := L
    exact (trivialCofibrations_rlp D).symm
  have he : @fibrations D _ M.categoryWithFibrations =
      @fibrations D _ N.categoryWithFibrations := by
    change cof M = cof N at hc
    rw [fib M, fib N, hc, hw]
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, _⟩ := M
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, _⟩ := N
  cases hc
  cases hw
  cases he
  rfl

end Uniqueness

namespace KanQuillen

open SSet
open scoped Simplicial SSet.modelCategoryQuillen

/-- Weak homotopy equivalences (3.1.9), detected in the Kan localization. -/
abbrev weakHomotopyEquivalences : MorphismProperty SSet.{u} :=
  (isomorphisms _).inverseImage toKanHomotopyCategory.{u}

local instance kanWeak : CategoryWithWeakEquivalences SSet.{u} :=
  ⟨weakHomotopyEquivalences⟩

private theorem tc : trivialCofibrations SSet.{u} = anodyneExtensions := by
  funext X Y f
  exact propext (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map f).symm

private theorem tf : trivialFibrations SSet.{u} = (monomorphisms SSet.{u}).rlp := by
  funext X Y p
  apply propext
  constructor
  · intro h
    let : Fibration p := ⟨h.1⟩
    exact (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration p).2 h.2
  · intro h
    let : Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms p h)
    exact ⟨(fibration_iff p).1 inferInstance,
      (rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration p).1 h⟩

/-- The Kan–Quillen model structure of 3.1.8–9. -/
noncomputable abbrev model : ModelCategory SSet.{u} where
  categoryWithFibrations := inferInstance
  categoryWithCofibrations := inferInstance
  categoryWithWeakEquivalences := inferInstance
  cm2 := (inferInstance : weakHomotopyEquivalences.{u}.HasTwoOutOfThreeProperty)
  cm3a := (inferInstance : weakHomotopyEquivalences.{u}.IsStableUnderRetracts)
  cm4a i p hi hw hp := by
    have ht : trivialCofibrations SSet.{u} i := ⟨hi.1, hw.1⟩
    rw [tc] at ht
    exact ht _ hp.1
  cm4b i p hi hp hw := by
    have ht : trivialFibrations SSet.{u} p := ⟨hp.1, hw.1⟩
    rw [tf] at ht
    exact ht _ hi.1
  cm5a := by
    rw [tc, anodyneExtensions_eq_llp_rlp, modelCategoryQuillen.fibrations_eq]
    infer_instance
  cm5b := by
    rw [tf, modelCategoryQuillen.cofibrations_eq]
    infer_instance

attribute [local instance] model

/-- The prescribed cofibrations and fibrant objects, and the two additional
conclusions of 3.1.8. The fibration and anodyne tests hold for all maps. -/
theorem model_spec :
    @cofibrations SSet.{u} _ model.categoryWithCofibrations = monomorphisms _ ∧
    (∀ X : SSet.{u}, @IsFibrant SSet _ model.categoryWithFibrations _ X ↔ X.KanComplex) ∧
    @trivialCofibrations SSet.{u} _ model.categoryWithCofibrations
      model.categoryWithWeakEquivalences = anodyneExtensions ∧
    @fibrations SSet.{u} _ model.categoryWithFibrations = modelCategoryQuillen.J.rlp ∧
    @weakEquivalences SSet.{u} _ model.categoryWithWeakEquivalences = weakHomotopyEquivalences :=
  ⟨rfl, fun _ ↦ Iff.rfl, tc, rfl, rfl⟩

/-- Uniqueness in 3.1.8 does not require a fibration test as input. -/
theorem unique (M : ModelCategory SSet.{u})
    (hc : @cofibrations SSet _ M.categoryWithCofibrations = monomorphisms _)
    (hf : ∀ X, @IsFibrant SSet _ M.categoryWithFibrations _ X ↔ X.KanComplex) :
    M = model :=
  modelCategory_eq_of_cofibrations_of_isFibrant M model hc hf

end KanQuillen

end LeanFormalizations.Quasicategories
