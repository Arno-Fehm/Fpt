import Fpt.References.MilneConstant.ShaGeometricRestrictionImage

/-! Division points on the geometric curve descend through the chosen
comparison of separable closures, preserving their geometric character. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField WeierstrassCurve
noncomputable section
attribute [local instance] Classical.decEq

variable {k D F : Type} [Field k] [Field D] [Field F] [Algebra k (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S


theorem geometricCurveMap_lift_bijective (e : (Δ) ≃+* F) : Function.Bijective (geometricCurveMap (k:=k) (D:=D) (F:=F) e.toRingHom).lift := by
  let g := geometricCurveMap (k:=k) (D:=D) (F:=F) e.toRingHom
  letI : Algebra F S := ((algebraMap (Δ) S).comp e.symm.toRingHom).toAlgebra
  letI : Algebra S (SeparableClosure F) := g.lift.toAlgebra
  haveI : IsScalarTower F S (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun t =>
    ((geometricCurveMap_lift (k:=k) (D:=D) (F:=F) e.toRingHom (e.symm t)).trans (congrArg _ (e.apply_symm_apply t))).symm
  haveI := Algebra.isSeparable_tower_top_of_isSeparable F S (SeparableClosure F)
  exact IsSepClosed.algebraMap_bijective S (SeparableClosure F)

theorem geometricCurveMap_points_bijective (e : (Δ) ≃+* F) : Function.Bijective (geometricCurveMap (k:=k) (D:=D) (F:=F) e.toRingHom).points := by
  let g := geometricCurveMap (k:=k) (D:=D) (F:=F) e.toRingHom
  let i := RingEquiv.ofBijective g.lift (geometricCurveMap_lift_bijective (k:=k) (D:=D) (F:=F) e)
  let W := geometricModel (constantModel D)
  let V := geometricModel ((constantModel D).map (e.toRingHom.comp (algebraMap D (Δ))))
  have eq : W.map i.toRingHom = V := by
    change ((constantModel D).map (algebraMap D S)).map i.toRingHom = _
    rw [WeierstrassCurve.map_map]
    change (constantModel D).map _ = (((constantModel D).map _).map _)
    rw [WeierstrassCurve.map_map]
    apply congrArg (constantModel D).map
    apply RingHom.ext
    intro t
    exact geometricCurveMap_lift (k:=k) (D:=D) (F:=F) e.toRingHom (algebraMap D (Δ) t)
  have rev : V.map i.symm.toRingHom = W := by
    rw [← eq, WeierstrassCurve.map_map]
    simp
  let back := mapCoordinates i.symm.toRingHom rev
  have left : back.comp g.points = AddMonoidHom.id _ :=
    ((mapCoordinates_spec _ rev).comp g.coordinates).congr
      (fun x y h => ⟨h,rfl⟩ : OnCoordinates (RingHom.id _) _) (fun x => i.symm_apply_apply x)
  have right : g.points.comp back = AddMonoidHom.id _ :=
    (g.coordinates.comp (mapCoordinates_spec _ rev)).congr
      (fun x y h => ⟨h,rfl⟩ : OnCoordinates (RingHom.id _) _) (fun x => i.apply_symm_apply x)
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun left x),
    Function.RightInverse.surjective (fun x => DFunLike.congr_fun right x)⟩

/-- A division point realizing the geometric character can be transported
back to the arithmetic separable closure with its prescribed multiple. -/
theorem descend_geometric_division (e : (Δ) ≃+* F) (m : ℤ)
    (z : Galois D → GeometricPoints (constantModel D)) (a : GeometricPoints (constantModel D))
    (p : GeometricPoints ((constantModel D).map (e.toRingHom.comp (algebraMap D (Δ)))))
    (multiple : m • p = (geometricCurveMap e.toRingHom).points a)
    (character : ∀ σ : Galois F, (geometricCurveMap e.toRingHom).points
      (z ((geometricCurveMap e.toRingHom).res σ)) = σ • p - p) :
    ∃ b : GeometricPoints (constantModel D), m • b = a ∧
      ∀ h : (Δ).fixingSubgroup, z h.val = h.val • b - b := by
  let g := geometricCurveMap e.toRingHom
  have bij := geometricCurveMap_points_bijective e
  obtain ⟨b,hb⟩ := bij.surjective p
  refine ⟨b, bij.injective ?_, fun h => ?_⟩
  · rw [map_zsmul, hb, multiple]
  · have mem : h.val ∈ g.res.toMonoidHom.range := (geometricCurveMap_res_image e).symm ▸ h.property
    obtain ⟨σ, hs⟩ := mem
    change g.res σ = h.val at hs
    apply bij.injective
    rw [← hs, map_sub, g.equivariant, hb]
    exact character σ

end
end Fpt.MilneConstant.ShaTate
