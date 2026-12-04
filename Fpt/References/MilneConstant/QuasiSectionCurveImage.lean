import Fpt.References.MilneConstant.QuasiSectionConstantElliptic
import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A nontrivial homomorphism to a smooth elliptic curve is surjective,
over the ground field itself. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
universe u
noncomputable section

private theorem factor_through_section_of_range {X Y S : Scheme.{u}}
    (π : Y ⟶ S) (s : S ⟶ Y) [IsClosedImmersion s] (hs : s ≫ π = 𝟙 S)
    [IsReduced X] (q : X ⟶ Y) (hr : Set.range q ⊆ Set.range s) : q = (q ≫ π) ≫ s := by
  let a := pullback.fst q s
  let b := pullback.snd q s
  have : Surjective a := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall (fun x => hr ⟨x,rfl⟩)⟩
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  let r := inv a ≫ b
  have e : r ≫ s = q := by
    change (inv a ≫ b) ≫ s = q
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have rp : q ≫ π = r := by rw [← e,Category.assoc,hs,Category.comp_id]
  rw [rp,e]

/-- Only the target needs to be a curve. Its proper closed irreducible
image contains the rational origin, which determines the constant map. -/
theorem surjective_or_trivial_to_curve {k : Type u} [Field k]
    {A E : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
    [GrpObj E] [IsAbelianVariety E] [IsIntegral A.left] [IsIntegral E.left]
    [SmoothOfRelativeDimension 1 E.hom] (f : A ⟶ E) [IsMonHom f] :
    Surjective f.left ∨ f = 1 := by
  let ηA := genericPoint A.left
  let y := f.left ηA
  by_cases same : y = genericPoint E.left
  · left
    have : IsDominant f.left := by
      rw [isDominant_iff, denseRange_iff_closure_range, ← Set.univ_subset_iff]
      rw [← (show closure {genericPoint E.left} = Set.univ from genericPoint_spec E.left)]
      exact closure_mono (Set.singleton_subset_iff.mpr ⟨ηA,same⟩)
    have : IsProper (f.left ≫ E.hom) := f.w ▸ (inferInstance : IsProper A.hom)
    have := IsProper.of_comp f.left E.hom
    exact surjective_of_isDominant_of_isClosed_range f.left f.left.isClosedMap.isClosed_range
  · right
    have hy := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint E.hom y same
    have image (x : A.left) : f.left x = y := by
      have h := (genericPoint_specializes x).map f.left.continuous
      exact h.mem_closed hy (Set.mem_singleton y)
    have orig := congrArg (fun z : 𝟙_ (Over (Spec (.of k))) ⟶ E => z.left)
      (IsMonHom.one_hom (f := f))
    let t := IsLocalRing.closedPoint k
    have hr : Set.range f.left ⊆ Set.range η[E].left := by
      rintro _ ⟨x,rfl⟩
      refine ⟨t,?_⟩
      have h := congrArg (fun j : Spec (.of k) ⟶ E.left => j t) orig
      exact h.symm.trans ((image _).trans (image x).symm)
    apply Over.OverMorphism.ext
    have h := factor_through_section_of_range E.hom η[E].left (by simp) f.left hr
    rw [f.w] at h
    exact h

section Constant
open Fpt.CharThree Fpt.EllipticReduction ShaTate
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (ZMod 3) k]
set_option quotPrecheck false
local notation "E₀" => Over.mk (constantModel k).projModelOver
private local instance elliptic : (constantModel k).IsElliptic := shortModel_elliptic one_ne_zero
private local instance abelian : IsAbelianVariety E₀ := constantProjectiveIsAbelian

/-- Every nonzero algebraic row with elliptic target has an algebraic column
whose composite is a nonzero scalar, over the given finite field. -/
theorem exists_quasiSection_of_nontrivial (Z : Over (Spec (.of k)))
    [GrpObj Z] [IsAbelianVariety Z] (f : Z ⟶ E₀) [IsMonHom f] (hf : f ≠ 1) :
    ∃ (c : ℤ) (h : E₀ ⟶ Z), c ≠ 0 ∧ IsMonHom h ∧ h ≫ f = (𝟙 E₀)^c := by
  have : IsIntegral Z.left := GeometricallyIntegral.isIntegral_of_subsingleton Z.hom
  have : IsIntegral (E₀).left := inferInstanceAs (IsIntegral (constantModel k).projModel)
  have : SmoothOfRelativeDimension 1 (E₀).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (constantModel k).projModelOver)
  have : Surjective f.left := (surjective_or_trivial_to_curve f).resolve_right hf
  have : IsProper (f.left ≫ (E₀).hom) := f.w ▸ (inferInstance : IsProper Z.hom)
  have := IsProper.of_comp f.left (E₀).hom
  exact exists_quasiSection_constant_elliptic Z f

end Constant

end
end Fpt.MilneConstant.TateGraph
