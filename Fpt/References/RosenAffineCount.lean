import Fpt.References.RosenAffineScheme
import Fpt.References.RosenAffineWeil
import Fpt.References.RosenBoundary
import Fpt.References.RosenSmoothCurve

/-! Passage from the Weil estimate on a smooth open curve to the
point count on the original affine model. -/
namespace Fpt.Rosen
noncomputable section
open AlgebraicGeometry CategoryTheory

/-- A uniform Weil lower bound for the points of smooth curves of
dimension one. This follows from smooth proper compactification and
the Hasse–Weil bound on that compactification. -/
def SmoothCurveWeilEstimates : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Smooth f]
    [GeometricallyIntegral f], topologicalKrullDim X = 1 →
    ∃ betti boundary : ℕ, ∀ (E : Type) [Field E] [Finite E] [Algebra k E],
      Nat.card k ^ Module.finrank k E + 1 ≤ Nat.card (RationalPoint f E) +
        betti * Nat.card k ^ (Module.finrank k E / 2 + 1) + boundary

private theorem finite_affine_evaluations {k A E : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [Field E] [Algebra k E] [Finite E] :
    Finite (A →ₐ[k] E) := by
  obtain ⟨n, presentation, surjective⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k A)
  let evaluations (f : A →ₐ[k] E) (i : Fin n) := f (presentation (MvPolynomial.X i))
  refine Finite.of_injective evaluations fun f g equal => ?_
  have comp : f.comp presentation = g.comp presentation :=
    MvPolynomial.algHom_ext (congrFun equal)
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := surjective a
  exact DFunLike.congr_fun comp p

/-- Counting points on any smooth open gives the required lower
bound for all points of the ambient affine curve. -/
theorem affine_weil_estimates_of_smooth (hw : SmoothCurveWeilEstimates) : AffineWeilEstimates := by
  intro k _ _ A _ _ _ _ dim geom
  let f := affineStructureMorphism k A
  let : IsSeparated f := affineStructureMorphism_separated k A
  let : LocallyOfFiniteType f := (affineStructureMorphism_finiteType k A).1
  let : QuasiCompact f := (affineStructureMorphism_finiteType k A).2
  let : GeometricallyIntegral f := affineStructureMorphism_geometricallyIntegral k A geom
  obtain ⟨U, i, hopen, smooth, integral, dimU⟩ :=
    exists_smooth_curve_open f (affineStructureMorphism_dimension A dim)
  let g := i ≫ f
  let : IsOpenImmersion i := hopen
  let : Smooth g := smooth
  let : GeometricallyIntegral g := integral
  let : QuasiCompact g := quasiCompact_comp_openImmersion_of_field i f
  let : LocallyOfFiniteType g := by dsimp [g]; infer_instance
  let : IsSeparated g := by dsimp [g]; infer_instance
  obtain ⟨betti, boundary, bound⟩ := hw k U g dimU
  refine ⟨betti, boundary, fun E _ _ _ => (bound E).trans ?_⟩
  let equiv : RationalPoint f E ≃ (A →ₐ[k] E) := rationalPointSpecEquiv (k:=k) E A
  let : Finite (A →ₐ[k] E) := finite_affine_evaluations
  let : Finite (RationalPoint f E) := Finite.of_injective equiv equiv.injective
  let openPoint := rationalPointOpenEquiv f i E
  have le : Nat.card (RationalPoint g E) ≤ Nat.card (RationalPoint f E) :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective.comp openPoint.injective)
  have count := Nat.card_congr equiv
  exact Nat.add_le_add_right (Nat.add_le_add_right (le.trans count.le) _) _

end
end Fpt.Rosen
