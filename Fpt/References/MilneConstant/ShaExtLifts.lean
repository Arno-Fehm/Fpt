import Fpt.References.MilneConstant.ShaExtTorsors

/-! Generic lifting of sections of represented abelian sheaves over a smooth curve. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u v

variable {C : Scheme.{u}} [IsIntegral C]

/-- The generic point as an object of the big site of the curve. -/
abbrev genericObject := Over.mk C.fromSpecFunctionField

/-- Restriction from the curve to its function field on the big site. -/
def genericInclusion : genericObject (C := C) ⟶ Over.mk (𝟙 C) :=
  Over.homMk C.fromSpecFunctionField

theorem genericRestriction_injective (F : (Over C)ᵒᵖ ⥤ Type u) (Y : Over C)
    [IsSeparated Y.hom] (h : F.RepresentableBy Y) :
    Function.Injective (F.map (genericInclusion (C := C)).op) := by
  intro a b hab
  apply h.homEquiv.symm.injective
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated (X := C) Y.hom
    ((h.homEquiv.symm a).w.trans (h.homEquiv.symm b).w.symm) C.fromSpecFunctionField
  have hg := congrArg (fun t => (h.homEquiv.symm t : genericObject ⟶ Y)) hab
  rw [← h.comp_homEquiv_symm, ← h.comp_homEquiv_symm] at hg
  exact congrArg CommaMorphism.left hg

theorem genericRestriction_surjective {k : Type u} [Field k] (π : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 π] [C.IsSeparated]
    (F : (Over C)ᵒᵖ ⥤ Type u) (Y : Over C) [IsProper Y.hom] (h : F.RepresentableBy Y) :
    Function.Surjective (F.map (genericInclusion (C := C)).op) := by
  intro a
  let g : genericObject ⟶ Y := h.homEquiv.symm a
  obtain ⟨f, hf, _⟩ := ConstantMaps.existsUnique_section_of_generic π Y.hom g.left g.w
  let s : Over.mk (𝟙 C) ⟶ Y := Over.homMk f hf.1
  refine ⟨h.homEquiv s, ?_⟩
  rw [← h.homEquiv_comp]
  exact (congrArg h.homEquiv (Over.OverMorphism.ext hf.2 : genericInclusion ≫ s = g)).trans
    (h.homEquiv.apply_symm_apply a)

/-- For an extension of represented groups, the generic lifting criterion only needs
properness of the middle group and separatedness of the quotient. In particular it applies
to extensions of abelian varieties, without constructing the fiber torsor as a scheme. -/
theorem represented_boundary_eq_zero_iff_generic_lift
    {k : Type u} [Field k] (π : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 π] [C.IsSeparated]
    {J : GrothendieckTopology (Over C)} {A I Q : Sheaf J AddCommGrpCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasExt.{v} (Sheaf J AddCommGrpCat.{u})] [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]
    {i : A ⟶ I} {d : I ⟶ Q} {w : i ≫ d = 0}
    (seq : (ShortComplex.mk i d w).ShortExact) (a : Q.obj.obj (op (Over.mk (𝟙 C))))
    (U V : Over C) [IsProper U.hom] [IsSeparated V.hom]
    (hI : (I.obj ⋙ forget AddCommGrpCat).RepresentableBy U)
    (hQ : (Q.obj ⋙ forget AddCommGrpCat).RepresentableBy V) :
    Sheaf.H.δSections seq Over.mkIdTerminal a = 0 ↔
      ∃ b : I.obj.obj (op (genericObject (C := C))),
        d.hom.app _ b = Q.obj.map genericInclusion.op a := by
  rw [← Sheaf.Torsor.classH1_lifts Over.mkIdTerminal seq a, Sheaf.Torsor.classH1_eq_zero_iff,
    Sheaf.Torsor.nonempty_lifts_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨I.obj.map genericInclusion.op b,
      (d.hom.naturality_apply genericInclusion.op b).trans (congrArg _ hb)⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := genericRestriction_surjective π _ U hI b
    refine ⟨c, genericRestriction_injective _ V hQ ?_⟩
    change Q.obj.map genericInclusion.op (d.hom.app _ c) = Q.obj.map genericInclusion.op a
    rw [← d.hom.naturality_apply genericInclusion.op c]
    exact (congrArg (d.hom.app _) hc).trans hb

end
end Fpt.MilneConstant.ShaExt
