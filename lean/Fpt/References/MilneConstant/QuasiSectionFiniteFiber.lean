import WeilConjectures.PointCount

/-! A finite extension suffices to lift a point through a surjective
locally finite-type morphism, also for the generic point of a curve. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
theorem finite_extension_point_lift {F : Type u} [Field F] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFiniteType f] [Surjective f] (p : Spec (.of F) ⟶ Y) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : FiniteDimensional F L)
      (z : Spec (.of L) ⟶ X), z ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F L)) ≫ p := by
  let W := pullback f p
  let q := pullback.snd f p
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨w, hw⟩ := q.surjective (IsLocalRing.closedPoint F)
  letI : Nonempty W := ⟨w⟩
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (X := W) Set.univ_nonempty isOpen_univ.isLocallyClosed
  let L := W.residueField x
  letI : Algebra F L := (q.residueFieldAlgebraMap x).toAlgebra
  refine ⟨L, inferInstance, inferInstance, q.finite_residueField_of_isClosed x hx,
    W.fromSpecResidueField x ≫ pullback.fst f p, ?_⟩
  change (_ ≫ _) ≫ _ = Spec.map (CommRingCat.ofHom (q.residueFieldAlgebraMap x)) ≫ p
  rw [q.specMap_residueFieldAlgebraMap, Category.assoc, pullback.condition, Category.assoc]

end
end Fpt.MilneConstant.TateGraph
