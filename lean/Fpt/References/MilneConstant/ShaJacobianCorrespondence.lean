import Fpt.References.MilneConstant.ShaDescendedJacobianTate
import Fpt.References.MilneConstant.ConstantMaps
import WeilConjectures.AlgebraicGeometry.Picard.RationalPoint

/-! A morphism to the degree-zero Picard scheme of a pointed curve is a
single normalized class on the product. Its restrictions are the prescribed
Jacobian points, including after passage to the generic point. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
set_option quotPrecheck false
universe u
variable {k : Type u} [Field k] (C : Scheme.{u}) [C.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [GeometricallyIntegral (C ↘ Spec (.of k))]

variable (s : Spec (.of k) ⟶ C) (hs : s ≫ (C ↘ Spec (.of k)) = 𝟙 _)
    {J : Over (Spec (.of k))} (rep : (picardFunctorDegree (C ↘ Spec (.of k)) 0).obj.RepresentableBy J)

def jacobianCorrespondence {T : Over (Spec (.of k))} (q : T ⟶ J) :
    (picardFunctorNormalized (C ↘ Spec (.of k)) s hs).toFunctor.obj (.op T) :=
  (bijective_toPicardFunctor_picardFunctorNormalized (C ↘ Spec (.of k)) s hs
    (fun U => isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral U) T).surjective
    ((picardFunctorDegreeι (C ↘ Spec (.of k)) 0).hom.app _ (rep.homEquiv q)) |>.choose

theorem jacobianCorrespondence_spec {T : Over (Spec (.of k))} (q : T ⟶ J) :
    (toPicardFunctor (C ↘ Spec (.of k))).app _ (jacobianCorrespondence C s hs rep q).val =
      (picardFunctorDegreeι (C ↘ Spec (.of k)) 0).hom.app _ (rep.homEquiv q) :=
  (bijective_toPicardFunctor_picardFunctorNormalized (C ↘ Spec (.of k)) s hs
    (fun U => isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral U) T).surjective
    ((picardFunctorDegreeι (C ↘ Spec (.of k)) 0).hom.app _ (rep.homEquiv q)) |>.choose_spec

theorem jacobianCorrespondence_natural {T V : Over (Spec (.of k))} (q : T ⟶ J) (p : V ⟶ T) :
    (picardFunctorNormalized (C ↘ Spec (.of k)) s hs).toFunctor.map p.op (jacobianCorrespondence C s hs rep q) =
      jacobianCorrespondence C s hs rep (p ≫ q) := by
  apply (bijective_toPicardFunctor_picardFunctorNormalized (C ↘ Spec (.of k)) s hs
    (fun U => isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral U) V).injective
  change (toPicardFunctor (C ↘ Spec (.of k))).app _ ((picardPresheaf (C ↘ Spec (.of k))).map p.op _) =
    (toPicardFunctor (C ↘ Spec (.of k))).app _ (jacobianCorrespondence C s hs rep (p ≫ q)).val
  rw [NatTrans.naturality_apply, jacobianCorrespondence_spec, jacobianCorrespondence_spec,
    rep.homEquiv_comp, NatTrans.naturality_apply]

theorem jacobianCorrespondence_injective {T : Over (Spec (.of k))} :
    Function.Injective (jacobianCorrespondence C s hs rep (T:=T)) := by
  intro a b eq
  apply rep.homEquiv.injective
  apply injective_picardFunctorDegreeι_app (C ↘ Spec (.of k)) 0 T
  rw [← jacobianCorrespondence_spec C s hs rep a, ← jacobianCorrespondence_spec C s hs rep b, eq]

/-- Two normalized families representing maps to the Jacobian agree as soon
as they agree on the generic fibre of an integral parameter scheme. -/
theorem jacobianCorrespondence_generic_ext {T : Over (Spec (.of k))} [IsIntegral T.left]
    [IsSeparated J.hom] {a b : T ⟶ J}
    (eq : (picardPresheaf (C ↘ Spec (.of k))).map (ConstantMaps.genericPoint T).op
        (jacobianCorrespondence C s hs rep a).val =
      (picardPresheaf (C ↘ Spec (.of k))).map (ConstantMaps.genericPoint T).op
        (jacobianCorrespondence C s hs rep b).val) : a = b := by
  apply ConstantMaps.genericPoint_injective J
  apply jacobianCorrespondence_injective C s hs rep
  rw [← jacobianCorrespondence_natural, ← jacobianCorrespondence_natural]
  exact Subtype.ext eq

end
end Fpt.MilneConstant.ShaTate
