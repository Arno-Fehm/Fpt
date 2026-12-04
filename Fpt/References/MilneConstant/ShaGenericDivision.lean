import Fpt.References.MilneConstant.ShaGenericLift
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Galois
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity

/-! Generic Kummer division of a nonconstant elliptic point. A map
from the function field of the elliptic curve lifts through multiplication
by an invertible integer. The Galois action on the division point is
the translation action on the lifted function field. -/
namespace Fpt.MilneConstant.ShaTate
open WeierstrassCurve.Affine TauCeti.Isogeny
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {k F Ω : Type*} [Field k] [IsSepClosed k] [Field F] [Field Ω] [IsSepClosed Ω]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  (W : WeierstrassCurve.Affine k) [W.IsElliptic]

theorem exists_generic_division_lift (n : ℤ) (hn : psiFunctionField W n ≠ 0) (hnk : (n : k) ≠ 0)
    (j : W.FunctionField →ₐ[k] F) :
    ∃ b : W.FunctionField →ₐ[k] Ω,
      (∀ t, b ((mulByIntIsogeny W hn).fieldPullback t) = algebraMap F Ω (j t)) ∧
      n • Point.map b (genericPoint W) =
        Point.map ((IsScalarTower.toAlgHom k F Ω).comp j) (genericPoint W) ∧
      ∀ σ : Gal(Ω/F), ∃ T : (W⁄k).toAffine.Point, n • T = 0 ∧
        (∀ x, b (translation W T x) = σ (b x)) ∧
        Point.map (σ.restrictScalars k).toAlgHom (Point.map b (genericPoint W)) -
          Point.map b (genericPoint W) = Point.baseChange (W' := W) k Ω T := by
  let a := (mulByIntIsogeny W hn).fieldPullback
  have : IsGalois a.fieldRange W.FunctionField :=
    isGalois_fieldRange_mulByIntIsogeny W hnk
  obtain ⟨b, hb, deck⟩ := exists_galois_lift (Ω := Ω) a j
  refine ⟨b, hb, ?_, fun σ => ?_⟩
  · have eq : b.comp a = (IsScalarTower.toAlgHom k F Ω).comp j := AlgHom.ext hb
    rw [← map_zsmul, ← map_mulByIntIsogeny_genericPoint W hn, Point.map_map]
    exact congrArg (fun f => Point.map f (genericPoint W)) eq
  · obtain ⟨τ, hτ, act⟩ := deck σ
    obtain ⟨T, tors, rfl⟩ := (mem_fixingSubgroup_fieldRange_mulByIntIsogeny_iff W hnk).mp hτ
    refine ⟨T, tors, act, ?_⟩
    have eq : (σ.restrictScalars k).toAlgHom.comp b = b.comp (translation W T).toAlgHom :=
      AlgHom.ext fun x => (act x).symm
    rw [Point.map_map, eq, ← Point.map_map, map_translation_genericPoint, translatedGenericPoint_def,
      map_add, Point.map_baseChange, add_sub_cancel_left]

end
end Fpt.MilneConstant.ShaTate
