import Fpt.References.MilneConstant.ShaCorrespondenceDegree
import Fpt.References.MilneConstant.ShaEllipticGenericSliceComparison

/-! A map from one pointed curve into the Jacobian of another induces a
map in the opposite direction. Its representing normalized family is the
transpose of the original family, divided by its restriction at the origin. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] (C E : Scheme.{u}) [C.Over (Spec (.of k))] [E.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    [GeometricallyIntegral (C ↘ Spec (.of k))] [PreconnectedSpace C]
    [SmoothOfRelativeDimension 1 (E ↘ Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    [GeometricallyIntegral (E ↘ Spec (.of k))]
    (s : Spec (.of k) ⟶ C) (hs : s ≫ C ↘ Spec (.of k) = 𝟙 _)
    (o : Spec (.of k) ⟶ E) (ho : o ≫ E ↘ Spec (.of k) = 𝟙 _)
    {J B : Over (Spec (.of k))}
    (repC : (picardFunctorDegree (C ↘ Spec (.of k)) 0).obj.RepresentableBy J)
    (repE : (picardFunctorDegree (E ↘ Spec (.of k)) 0).obj.RepresentableBy B)

theorem exists_transpose_jacobian_map (f : Over.mk (E ↘ Spec (.of k)) ⟶ J) :
    ∃! q : Over.mk (C ↘ Spec (.of k)) ⟶ B,
      jacobianCorrespondence E o ho repE q =
        normalizedTranspose (C ↘ Spec (.of k)) (E ↘ Spec (.of k)) o ho
          (jacobianCorrespondence C s hs repC f).val := by
  let c := C ↘ Spec (.of k)
  let e := E ↘ Spec (.of k)
  let L := jacobianCorrespondence C s hs repC f
  let L' := normalizedTranspose c e o ho L.val
  let U : (picardSubfunctorDegree e 0).toFunctor.obj (.op (Over.mk c)) :=
    ⟨L'.val,transposedCorrespondenceDegreeZero c e s hs o ho L⟩
  let z := (toSheafify (fppfTopology.over (Spec (.of k))) (picardSubfunctorDegree e 0).toFunctor).app _ U
  let q := repE.homEquiv.symm z
  have hq : jacobianCorrespondence E o ho repE q = L' := by
    apply (bijective_toPicardFunctor_picardFunctorNormalized e o ho
      (fun V => isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral V) (Over.mk c)).injective
    exact (jacobianCorrespondence_spec E o ho repE q).trans
      ((congrArg ((picardFunctorDegreeι e 0).hom.app _) (repE.homEquiv.apply_symm_apply z)).trans
        (picardFunctorDegreeι_app_toSheafify e 0 U))
  exact ⟨q,hq,fun a ha => jacobianCorrespondence_injective E o ho repE (ha.trans hq.symm)⟩

/-- Every difference of two evaluations of the original family is the
pullback by this one map of a line bundle on the second Jacobian. -/
theorem exists_transpose_pullback (f : Over.mk (E ↘ Spec (.of k)) ⟶ J) :
    ∃ q : Over.mk (C ↘ Spec (.of k)) ⟶ B,
      ∀ (t : Spec (.of k) ⟶ E) (ht : t ≫ E ↘ Spec (.of k) = 𝟙 _),
      correspondenceSlice (C ↘ Spec (.of k)) (E ↘ Spec (.of k)) t ht (jacobianCorrespondence C s hs repC f).val /
        correspondenceSlice (C ↘ Spec (.of k)) (E ↘ Spec (.of k)) o ho (jacobianCorrespondence C s hs repC f).val =
          Pic.map q.left (Pic.map (sectionBaseChange (E ↘ Spec (.of k)) t ht B)
            (jacobianCorrespondence E o ho repE (𝟙 B)).val) := by
  obtain ⟨q,hq,_⟩ := exists_transpose_jacobian_map C E s hs o ho repC repE f
  refine ⟨q,fun t ht => ?_⟩
  let e := E ↘ Spec (.of k)
  let U := (jacobianCorrespondence E o ho repE (𝟙 B)).val
  have universal := jacobianCorrespondence_natural E o ho repE (𝟙 B) q
  rw [Category.comp_id] at universal
  have u := congrArg Subtype.val universal
  change Pic.map (baseChangeMap e q) U = _ at u
  let c := C ↘ Spec (.of k)
  let i := sectionBaseChange e t ht (Over.mk c)
  have coordinates := normalizedTranspose_slice c e o t ho ht (jacobianCorrespondence C s hs repC f).val
  have identified := u.trans (congrArg Subtype.val hq)
  exact coordinates.symm.trans <| (congrArg (Pic.map i) identified.symm).trans <|
    (Pic.map_comp i (baseChangeMap e q) U).symm.trans <|
    (congrArg (fun m => Pic.map m U) (sectionBaseChange_comp_baseChangeMap e t ht q)).trans
      (Pic.map_comp q.left (sectionBaseChange e t ht B) U)

/-- Identifying the universal elliptic Jacobian classes with divisors on the elliptic
curve turns the transpose into a single curve map that realizes every slice difference. -/
theorem exists_curve_pullback_of_elliptic_jacobian (f : Over.mk (E ↘ Spec (.of k)) ⟶ J)
    (b : B ⟶ Over.mk (E ↘ Spec (.of k))) (D : (Spec (.of k) ⟶ E) → E.Pic)
    (hD : ∀ (t : Spec (.of k) ⟶ E) (ht : t ≫ E ↘ Spec (.of k) = 𝟙 _),
      Pic.map (sectionBaseChange (E ↘ Spec (.of k)) t ht B)
        (jacobianCorrespondence E o ho repE (𝟙 B)).val = Pic.map b.left (D t)) :
    ∃ a : Over.mk (C ↘ Spec (.of k)) ⟶ Over.mk (E ↘ Spec (.of k)),
      ∀ (t : Spec (.of k) ⟶ E) (ht : t ≫ E ↘ Spec (.of k) = 𝟙 _),
      correspondenceSlice (C ↘ Spec (.of k)) (E ↘ Spec (.of k)) t ht (jacobianCorrespondence C s hs repC f).val /
        correspondenceSlice (C ↘ Spec (.of k)) (E ↘ Spec (.of k)) o ho (jacobianCorrespondence C s hs repC f).val =
        Pic.map a.left (D t) := by
  obtain ⟨q,hq⟩ := exists_transpose_pullback C E s hs o ho repC repE f
  exact ⟨q ≫ b,fun t ht => (hq t ht).trans <| (congrArg (Pic.map q.left) (hD t ht)).trans
    (Pic.map_comp q.left b.left (D t)).symm⟩

end

noncomputable section
open AlgebraicCurve WeierstrassCurve
attribute [local instance] Classical.decEq

variable {k F : Type} [Field k] [Field F] [Algebra k F] (M : CurveModel k F)
    [GeometricallyIntegral M.toBase] (W : WeierstrassCurve k) [W.IsElliptic]

local instance : M.C.Over (Spec (.of k)) := ⟨M.toBase⟩
local instance : SmoothOfRelativeDimension 1 (M.C ↘ Spec (.of k)) := M.smooth
local instance : IsProper (M.C ↘ Spec (.of k)) := M.isProper
local instance : GeometricallyIntegral (M.C ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral M.toBase)
local instance : GeometricallyIntegral (W.projModel ↘ Spec (.of k)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

/-- A Jacobian correspondence from a projective elliptic curve to a pointed
curve model has a single curve map that realizes all its slice ratios. -/
theorem exists_curve_pullback_of_elliptic_jacobian_model
    (s : Spec (.of k) ⟶ M.C) (hs : s ≫ M.toBase = 𝟙 _)
    {J B : Over (Spec (.of k))} [IsSeparated B.hom]
    (repC : (picardFunctorDegree M.toBase 0).obj.RepresentableBy J)
    (repE : (picardFunctorDegree (W.projModel ↘ Spec (.of k)) 0).obj.RepresentableBy B)
    (f : Over.mk W.projModelOver ⟶ J) :
    ∃ a : Over.mk M.toBase ⟶ Over.mk W.projModelOver, ∀ P : W.toAffine.Point,
      correspondenceSlice M.toBase W.projModelOver (W.projModelPointsEquiv.symm P).val
        (W.projModelPointsEquiv.symm P).property (jacobianCorrespondence M.C s hs repC f).val /
      correspondenceSlice M.toBase W.projModelOver W.projModelZero (by simp)
        (jacobianCorrespondence M.C s hs repC f).val =
      Pic.map a.left
        (Pic.ofClosedPoint (C := W.projModel) k
          (ellipticClosedPoint W (projectiveWeierstrassModel W) P) /
         Pic.ofClosedPoint (C := W.projModel) k
          (ellipticClosedPoint W (projectiveWeierstrassModel W) 0)) := by
  obtain ⟨q, hq, _⟩ :=
    exists_transpose_jacobian_map M.C W.projModel s hs W.projModelZero (by simp) repC repE f
  obtain ⟨a, ha⟩ := exists_ellipticCorrespondence_curveMap_point_slice W M repE q
  refine ⟨a, fun P => ?_⟩
  let t := W.projModelPointsEquiv.symm P
  let i := sectionBaseChange W.projModelOver t.val t.property (Over.mk M.toBase)
  have slice := normalizedTranspose_slice M.toBase W.projModelOver W.projModelZero t.val
    (by simp) t.property (jacobianCorrespondence M.C s hs repC f).val
  exact slice.symm.trans <|
    (congrArg (Pic.map i) (congrArg Subtype.val hq.symm)).trans (ha P)

end
end Fpt.MilneConstant.ShaTate
