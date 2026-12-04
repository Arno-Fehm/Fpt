import Fpt.References.MilneConstant.TateFunctionFieldChart
import WeilConjectures.AlgebraicGeometry.Morphisms.FiberDegree
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! Generic ranks of finite dominant morphisms, without a flatness hypothesis. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TensorProduct
open scoped TensorProduct

universe u

noncomputable section

private theorem rankAtStalk_eq_fiber_of_isField (R M : Type u) [CommRing R]
    [AddCommGroup M] [Module R M] (p : PrimeSpectrum R)
    (h : IsField (Localization.AtPrime p.asIdeal)) :
    Module.rankAtStalk M p = Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) := by
  let := h.toField
  let k := p.asIdeal.ResidueField
  let e : k ⊗[Localization.AtPrime p.asIdeal] (Localization.AtPrime p.asIdeal ⊗[R] M) ≃ₗ[k]
      k ⊗[R] M := AlgebraTensorModule.cancelBaseChange _ _ _ _ _
  rw [← e.finrank_eq, Module.finrank_baseChange, Module.rankAtStalk_eq_finrank_tensorProduct]

set_option backward.isDefEq.respectTransparency false in
/-- The generic rank of a finite morphism to an integral scheme is its generic fibre degree. -/
theorem finrank_genericPoint_eq_fiberDegree_of_finite {X Y : Scheme.{u}} [IsIntegral Y]
    (q : X ⟶ Y) [IsFinite q] :
    q.finrank (genericPoint Y) = q.fiberDegree (genericPoint Y) := by
  let η := genericPoint Y
  let i := Y.affineOpenCover.idx η
  let R := Y.affineOpenCover.X i
  let C := Y.affineOpenCover.f i
  let z := (Y.affineOpenCover.covers η).choose
  have hz : C z = η := (Y.affineOpenCover.covers η).choose_spec
  let Z := pullback q C
  let f : Z ⟶ Spec R := pullback.snd q C
  have : IsFinite f := inferInstanceAs (IsFinite (pullback.snd q C))
  have : IsAffine Z := isAffine_of_isAffineHom f
  have : Nonempty (Spec R) := ⟨z⟩
  have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion C
  have hz' : z = genericPoint (Spec R) :=
    C.isOpenEmbedding.injective (hz.trans (genericPoint_eq_of_isOpenImmersion C).symm)
  let p := (Spec R).isoSpec.hom z
  let φ := f.appTop
  let g := Spec.map φ
  have : IsFinite g := (IsFinite.SpecMap_iff _).2 f.finite_appTop
  have hsq : IsPullback Z.isoSpec.inv g f (Spec R).isoSpec.inv := by
    apply IsPullback.of_horiz_isIso
    exact ⟨(Scheme.isoSpec_inv_naturality f).symm⟩
  have hyr : g.fiberDegree p = q.fiberDegree η := by
    calc
      g.fiberDegree p = f.fiberDegree ((Spec R).isoSpec.inv p) :=
        f.fiberDegree_of_isPullback hsq p
      _ = f.fiberDegree z := by
        congr 1
        change ((Spec R).isoSpec.hom ≫ (Spec R).isoSpec.inv) z = z
        rw [Iso.hom_inv_id]
        rfl
      _ = q.fiberDegree (C z) := q.fiberDegree_of_isPullback
        (IsPullback.of_hasPullback q C) z
      _ = q.fiberDegree η := congrArg q.fiberDegree hz
  have hfield : IsField (Localization.AtPrime p.asIdeal) := by
    let e := (Spec R).isoSpec
    have hS : IsIntegral (Spec Γ(Spec R, ⊤)) := isIntegral_of_isOpenImmersion e.inv
    have hp : p = genericPoint (Spec Γ(Spec R, ⊤)) :=
      (congrArg e.hom hz').trans (genericPoint_eq_of_isOpenImmersion e.hom)
    have hstalk : IsField ((Spec Γ(Spec R, ⊤)).presheaf.stalk p) :=
      hp.symm ▸ Field.toIsField (Spec Γ(Spec R, ⊤)).functionField
    exact MulEquiv.isField hstalk
      (Spec.stalkIso Γ(Spec R, ⊤) p).symm.commRingCatIsoToRingEquiv
  have hfin : q.finrank η = φ.hom.finrank p := rfl
  rw [hfin, ← hyr]
  let := φ.hom.toAlgebra
  have hg : g = Spec.map (CommRingCat.ofHom (algebraMap Γ(Spec R, ⊤) Γ(Z, ⊤))) := rfl
  rw [hg, Scheme.Hom.fiberDegree_SpecMap, ← RingHom.algebraMap_toAlgebra φ.hom,
    RingHom.finrank_algebraMap]
  exact rankAtStalk_eq_fiber_of_isField _ _ p hfield

private theorem residue_bijective_of_field_ring {R : Type u} [CommRing R] [IsLocalRing R]
    (h : IsField R) : Function.Bijective (IsLocalRing.residue R) := by
  refine ⟨?_, IsLocalRing.residue_surjective⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  rwa [IsLocalRing.residue_eq_zero_iff, (IsLocalRing.isField_iff_maximalIdeal_eq).mp h,
    Ideal.mem_bot] at ha

set_option backward.isDefEq.respectTransparency false in
/-- The generic rank appearing in the pullback formula for degrees is the
finite degree of the actual extension of rational-function fields. -/
theorem finrank_genericPoint_eq_functionField_of_finite {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (q : X ⟶ Y) [IsFinite q] (hq : DenseRange q) :
    letI : Algebra Y.functionField X.functionField :=
      (Scheme.Hom.functionFieldMap q hq).toAlgebra
    q.finrank (genericPoint Y) = Module.finrank Y.functionField X.functionField := by
  let : Algebra Y.functionField X.functionField :=
    (Scheme.Hom.functionFieldMap q hq).toAlgebra
  let x := genericPoint X
  let y := q x
  have hy : y = genericPoint Y := q.map_genericPoint_of_denseRange hq
  rw [finrank_genericPoint_eq_fiberDegree_of_finite, ← hy, q.fiberDegree_genericPoint]
  have hY : IsField (Y.presheaf.stalk y) := hy ▸ Field.toIsField Y.functionField
  have hX : IsField (X.presheaf.stalk x) := Field.toIsField X.functionField
  let e := RingEquiv.ofBijective _ (residue_bijective_of_field_ring hY)
  let eX := RingEquiv.ofBijective _ (residue_bijective_of_field_ring hX)
  let e₀ : Y.functionField ≃+* Y.presheaf.stalk y :=
    (eqToIso (congrArg (fun z ↦ Y.presheaf.stalk z) hy.symm)).commRingCatIsoToRingEquiv
  let := (q.residueFieldMap x).hom.toAlgebra
  symm
  refine Algebra.finrank_eq_of_equiv_equiv (e₀.trans e) eX ?_
  ext a
  exact congr($(Scheme.residue_residueFieldMap q x) (e₀ a))

end

end Fpt.MilneConstant
