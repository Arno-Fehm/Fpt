import Fpt.References.MilneConstant.QuotientRigidIsom
import Fpt.References.MilneConstant.ConstantMapsCurve

/-! Extending a traced generic lift to a homomorphism on the elliptic source. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section
variable {k : Type u} [Field k] {E Z : Over (Spec (.of k))}
  [GrpObj E] [IsAbelianVariety E] [GrpObj Z] [IsAbelianVariety Z]

/-- Translating the extension to take zero to zero preserves its specified
composition with the quotient map whenever that composition is pointed. -/
theorem pointed_lift_of_scheme_lift (f : Z ⟶ E) [IsMonHom f] (t : E ⟶ E) [IsMonHom t]
    (s : E ⟶ Z) (hs : s ≫ f = t) : ∃ h : E ⟶ Z, IsMonHom h ∧ h ≫ f = t := by
  let c := toUnit E ≫ η[E] ≫ s
  let h := s / c
  have orig : η[E] ≫ c = η[E] ≫ s := by simp [c]
  have pointed : η[E] ≫ h = η[Z] := by
    change η[E] ≫ (s / c) = _
    rw [GrpObj.comp_div,orig,div_self']
    simp [Hom.one_def]
  refine ⟨h,isMonHom_of_pointed h pointed,?_⟩
  change (s / c) ≫ f = t
  rw [GrpObj.div_comp,hs]
  have cf : c ≫ f = 1 := by simp [c,Category.assoc,hs,Hom.one_def]
  rw [cf,div_one]

/-- On a smooth integral curve the preimage of a multiple of the generic
point extends uniquely as a scheme map, and translation gives a group map. -/
theorem group_lift_of_generic_curve_lift [IsIntegral E.left] [SmoothOfRelativeDimension 1 E.hom]
    (f : Z ⟶ E) [IsMonHom f] (t : E ⟶ E) [IsMonHom t]
    (z : ConstantMaps.generic E ⟶ Z)
    (hz : z ≫ f = ConstantMaps.genericPoint E ≫ t) :
    ∃ h : E ⟶ Z, IsMonHom h ∧ h ≫ f = t := by
  have : Smooth E.hom := SmoothOfRelativeDimension.smooth 1 E.hom
  have : IsRegular E.left := IsRegular.of_smooth E.hom
  obtain ⟨s,hs⟩ := ConstantMaps.genericPoint_surjective Z
    (Scheme.valuationRing_stalk_of_smoothOfRelativeDimension_one E.hom) z
  apply pointed_lift_of_scheme_lift f t s
  apply ConstantMaps.genericPoint_injective E
  change ConstantMaps.genericPoint E ≫ s ≫ f = _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hs).trans hz)

end
end Fpt.MilneConstant.TateGraph
