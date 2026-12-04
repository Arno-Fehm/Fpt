import Fpt.References.MilneConstant.ConstantMapsCurve
import WeilConjectures.CategoryTheory.Sites.Torsor

/-! Generic detection of triviality of a properly represented torsor on a smooth curve. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u v
variable {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C] [C.IsSeparated]
variable (π : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 π]
variable {J : GrothendieckTopology (Over C)} (A : Sheaf J AddCommGrpCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasExt.{v} (Sheaf J AddCommGrpCat.{u})] [EnoughInjectives (Sheaf J AddCommGrpCat.{u})]

include π

/-- For a torsor represented by a proper scheme over the curve, its actual sheaf cohomology class
vanishes exactly when it has a section over the function field. -/
theorem classH1_eq_zero_iff_generic_section (P : Sheaf.Torsor A) (Y : Over C) [IsProper Y.hom]
    (represent : P.sheaf.obj.RepresentableBy Y) :
    Sheaf.Torsor.classH1 A (Over.mkIdTerminal (X := C)) ⟦P⟧ = 0 ↔
      Nonempty (P.sheaf.obj.obj (op (Over.mk C.fromSpecFunctionField))) := by
  rw [Sheaf.Torsor.classH1_eq_zero_iff]
  constructor
  · rintro ⟨s⟩
    let i : Over.mk C.fromSpecFunctionField ⟶ Over.mk (𝟙 C) := Over.homMk C.fromSpecFunctionField
    exact ⟨P.sheaf.obj.map i.op s⟩
  · rintro ⟨s⟩
    let g : Over.mk C.fromSpecFunctionField ⟶ Y := represent.homEquiv.symm s
    obtain ⟨f, hf, _⟩ := ConstantMaps.existsUnique_section_of_generic π Y.hom g.left g.w
    exact ⟨represent.homEquiv (Over.homMk f hf.1)⟩

/-- In the pullback of an extension along a section (in particular, an Abel–Jacobi map),
Milne's boundary class is zero precisely when that section lifts over the function field,
provided the pullback torsor is represented by a proper scheme over the curve. -/
theorem boundary_eq_zero_iff_generic_lift
    {I Q : Sheaf J AddCommGrpCat.{u}} {i : A ⟶ I} {d : I ⟶ Q} {w : i ≫ d = 0}
    (seq : (ShortComplex.mk i d w).ShortExact) (a : Q.obj.obj (op (Over.mk (𝟙 C))))
    (Y : Over C) [IsProper Y.hom]
    (represent : (Sheaf.Torsor.lifts Over.mkIdTerminal seq a).sheaf.obj.RepresentableBy Y) :
    Sheaf.H.δSections seq Over.mkIdTerminal a = 0 ↔
      ∃ b : I.obj.obj (op (Over.mk C.fromSpecFunctionField)),
        d.hom.app _ b = Q.obj.map (Over.mkIdTerminal.from (Over.mk C.fromSpecFunctionField)).op a := by
  rw [← Sheaf.Torsor.classH1_lifts Over.mkIdTerminal seq a,
    classH1_eq_zero_iff_generic_section π A _ Y represent]
  exact nonempty_subtype

end
end Fpt.MilneConstant.ShaExt
