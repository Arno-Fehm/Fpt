import Fpt.References.MilneConstant.ShaWeilCurveMapFlat
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! Pullback along a constant morphism of curves kills every line-bundle class. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] {C Y : Scheme.{u}}

theorem picard_constant_pullback (c : C ⟶ Spec (.of k)) (p : Spec (.of k) ⟶ Y)
    (L : Additive Y.Pic) : (Pic.mapHom (c ≫ p)).toAdditive L = 0 := by
  change Pic.map (c ≫ p) L.toMul = 1
  rw [Pic.map_comp,Pic.eq_one_of_subsingleton (IsLocalRing.closedPoint k) (Pic.map p L.toMul),Pic.map_one]

variable [IsAlgClosed k] [C.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral C] [IsIntegral Y] [IsProper (C ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]
    (q : C ⟶ Y) [q.IsOver (Spec (.of k))]

include k in
theorem curveMap_finiteFlat_or_zero_picard :
    (IsDominant q ∧ IsFinite q ∧ Flat q) ∨ (Pic.mapHom q).toAdditive = 0 := by
  rcases curveMap_dominant_or_constant (k:=k) q with h | ⟨p,_,hq⟩
  · exact Or.inl ⟨h,finite_curveMap_of_dominant (k:=k) q,flat_curveMap_of_dominant (k:=k) q⟩
  · right
    apply AddMonoidHom.ext
    intro L
    exact hq ▸ picard_constant_pullback (C ↘ Spec (.of k)) p L

end
end Fpt.MilneConstant.ShaTate
