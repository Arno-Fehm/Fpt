import Fpt.References.MilneConstant.ShaArithmeticJacobian
import Fpt.References.MilneConstant.ShaJacobianSlicePullbackSpan
import Nyll.AlgebraicCurves.Models.Points.RationalPointExistence

/-! The normalized arithmetic point equivalence computes geometric Jacobian
slices, so its elliptic point maps have Tate images in the pullback span. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicCurve WeierstrassCurve AddCommGroup
open ShaExt
noncomputable section
attribute [local instance] Classical.decEq

variable {k K : Type} [Field k] [Field K] [Algebra k K]
local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "T" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

/-- Evaluate a morphism to the arithmetic Jacobian at a geometric point of
its parameter scheme, viewed over the arithmetic constants. -/
def descendedJacobianEvaluate {X : Over (Spec (.of K))} {J : Over (Spec (.of k))}
    (f : (Over.map b).obj X ⟶ J) (t : T ⟶ X) : Over.mk b ⟶ J :=
  Over.homMk (V := (Over.map b).obj X) t.left (by
    change t.left ≫ (X.hom ≫ b) = b
    have ht : t.left ≫ X.hom = 𝟙 _ := t.w
    rw [← Category.assoc, ht, Category.id_comp]) ≫ f

private theorem descendedJacobianEvaluate_geometric {X : Over (Spec (.of K))}
    {J : Over (Spec (.of k))} (f : (Over.map b).obj X ⟶ J) (t : T ⟶ X) :
    descendedJacobianGeometricPoint (descendedJacobianEvaluate f t) =
      t ≫ (Over.mapPullbackAdj b).homEquiv X J f := by
  rw [← Adjunction.homEquiv_naturality_left]
  unfold descendedJacobianGeometricPoint descendedJacobianEvaluate
  apply congrArg ((Over.mapPullbackAdj b).homEquiv T J)
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ (t.left ≫ f.left) = t.left ≫ f.left
  exact Category.id_comp _

variable [IsAlgClosed K]

section Normalization
variable {C₀ : Scheme} [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    {C : Scheme} [C.Over (Spec (.of K))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))] [IsProper (C ↘ Spec (.of K))]
    [GeometricallyIntegral (C ↘ Spec (.of K))]
    {p : C ⟶ C₀} {hC : IsPullback p (C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))}
    {J : Over (Spec (.of k))} [CommGrpObj J]
    {r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J}
    {e : picardZero K C ≃* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J)}
    (N : DescendedJacobianNormalization p hC r e)
    (s : Spec (.of K) ⟶ C) (hs : s ≫ C ↘ Spec (.of K) = 𝟙 _)

private theorem jacobianCorrespondence_descendedPoint_val (q : Over.mk b ⟶ J) :
    (jacobianCorrespondence C s hs N.rK (descendedJacobianGeometricPoint q)).val =
      Pic.map (pullback.fst (C ↘ Spec (.of K)) (𝟙 _)) (e.symm q).val := by
  let c := C ↘ Spec (.of K)
  obtain ⟨degree, point⟩ := N.geometricPoint (e.symm q)
  rw [e.apply_symm_apply] at point
  let L : (picardFunctorNormalized c s hs).toFunctor.obj (.op (T)) :=
    ⟨Pic.map (pullback.fst c (𝟙 _)) (e.symm q).val,
      Subsingleton.elim (h := Pic.subsingleton_spec_field K) _ _⟩
  let U : (picardSubfunctorDegree c 0).toFunctor.obj (.op (T)) := ⟨L.val, degree⟩
  suffices eq : jacobianCorrespondence C s hs N.rK (descendedJacobianGeometricPoint q) = L from
    congrArg Subtype.val eq
  apply (bijective_toPicardFunctor_picardFunctorNormalized c s hs
    (fun V => isIso_pushforwardUnitMap_pullback_snd_of_geometricallyIntegral V) (T)).injective
  exact (jacobianCorrespondence_spec C s hs N.rK (descendedJacobianGeometricPoint q)).trans <|
    (congrArg ((picardFunctorDegreeι c 0).hom.app _) point).trans
      (picardFunctorDegreeι_app_toSheafify c 0 U)

/-- A geometric slice of the Jacobian correspondence is the value of the
specific normalized arithmetic equivalence on the evaluated point. -/
theorem descendedJacobian_correspondenceSlice {X : Over (Spec (.of K))}
    (f : (Over.map b).obj X ⟶ J) (t : T ⟶ X) :
    correspondenceSlice (C ↘ Spec (.of K)) X.hom t.left t.w
      (jacobianCorrespondence C s hs N.rK ((Over.mapPullbackAdj b).homEquiv X J f)).val =
      (e.symm (descendedJacobianEvaluate f t)).val := by
  let c := C ↘ Spec (.of K)
  let fK := (Over.mapPullbackAdj b).homEquiv X J f
  let L := (jacobianCorrespondence C s hs N.rK fK).val
  let j := pullback.lift (𝟙 C) c (by simp : 𝟙 C ≫ c = c ≫ 𝟙 _)
  have square : j ≫ baseChangeMap c t =
      pullback.lift (𝟙 C) (c ≫ t.left) (by simp [t.w]) := by
    apply pullback.hom_ext <;> simp [j]
  have eval := congrArg Subtype.val (jacobianCorrespondence_natural C s hs N.rK fK t)
  change Pic.map (baseChangeMap c t) L = (jacobianCorrespondence C s hs N.rK (t ≫ fK)).val at eval
  have value : Pic.map (baseChangeMap c t) L =
      Pic.map (pullback.fst c (𝟙 _)) (e.symm (descendedJacobianEvaluate f t)).val :=
    eval.trans <| (congrArg (fun q => (jacobianCorrespondence C s hs N.rK q).val)
      (descendedJacobianEvaluate_geometric f t).symm).trans
        (jacobianCorrespondence_descendedPoint_val N s hs _)
  calc
    _ = Pic.map j (Pic.map (baseChangeMap c t) L) :=
      (congrArg (fun q => Pic.map q L) square.symm).trans (Pic.map_comp ..)
    _ = Pic.map j (Pic.map (pullback.fst c (𝟙 _)) (e.symm (descendedJacobianEvaluate f t)).val) :=
      congrArg (Pic.map j) value
    _ = _ := by rw [← Pic.map_comp]; simp [j]

end Normalization

section PullbackSpan
variable {F : Type} [Field F] [Algebra K F] (M : CurveModel K F)
    [GeometricallyIntegral M.toBase]
    (W : WeierstrassCurve K) [W.IsElliptic]

local instance descendedSliceModelOver : M.C.Over (Spec (.of K)) := ⟨M.toBase⟩
local instance descendedSliceModelSmooth : SmoothOfRelativeDimension 1 (M.C ↘ Spec (.of K)) := M.smooth
local instance descendedSliceModelProper : IsProper (M.C ↘ Spec (.of K)) := M.isProper
local instance descendedSliceModelIntegral : GeometricallyIntegral (M.C ↘ Spec (.of K)) :=
  inferInstanceAs (GeometricallyIntegral M.toBase)
local instance descendedSliceEllipticIntegral : GeometricallyIntegral (W.projModel ↘ Spec (.of K)) :=
  inferInstanceAs (GeometricallyIntegral W.projModelOver)

local notation "E" => Over.mk W.projModelOver

private abbrev ellipticSection (P : W.toAffine.Point) : T ⟶ (E) :=
  Over.homMk (W.projModelPointsEquiv.symm P).val (W.projModelPointsEquiv.symm P).property

/-- Normalizing evaluation of the descended Jacobian at the elliptic origin
gives an additive point map whose Tate map belongs to the pullback span. -/
theorem exists_tateMap_mem_pullbackSpan_of_descendedJacobian
    {C₀ : Scheme} [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    {p : M.C ⟶ C₀} {hC : IsPullback p (M.C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k)) b}
    {J : Over (Spec (.of k))} [CommGrpObj J]
    {r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J}
    {e : picardZero K M.C ≃* (Over.mk b ⟶ J)}
    (N : DescendedJacobianNormalization (k := k) (K := K) p hC r e)
    (f : (Over.map b).obj (E) ⟶ J) :
    ∃ g : W.toAffine.Point →+ Additive M.C.Pic,
      tateModule.map (ℓ:=2) g ∈ picardPullbackSpan W (projectiveWeierstrassModel W) M.C ∧
      ∀ P : W.toAffine.Point,
        (g P).toMul = (e.symm (descendedJacobianEvaluate f (ellipticSection W P))).val /
          (e.symm (descendedJacobianEvaluate (X := E) f
            (Over.homMk W.projModelZero (by simp)))).val := by
  obtain ⟨⟨s, hs⟩⟩ := M.nonempty_rationalPoint
  obtain ⟨B, _, repE, proper, _, _, _⟩ := exists_commGrpObj_representableBy_picardFunctorDegree
    (k := K) K W.projModel (Scheme.arithmeticGenus K W.projModel) rfl
  have : IsSeparated B.hom := inferInstance
  let fK := (Over.mapPullbackAdj b).homEquiv (E) J f
  obtain ⟨a, ha⟩ := exists_curve_pullback_of_elliptic_jacobian_model M W s hs N.rK repE fK
  let Y := projectiveWeierstrassModel W
  let L := (jacobianCorrespondence M.C s hs N.rK fK).val
  let g := curvePullbackPoint W Y M.C a.left
  have slice (P : W.toAffine.Point) :
      (g P).toMul = correspondenceSlice M.toBase W.projModelOver (ellipticSection W P).left
        (ellipticSection W P).w L /
        correspondenceSlice M.toBase W.projModelOver W.projModelZero (by simp) L := by
    refine (congrArg (Pic.map a.left) ?_).trans (ha P).symm
    have divisor := congrArg Additive.toMul (projectiveEllipticPointClass_toPic W P)
    have geometric := congrArg Additive.toMul (projectiveEllipticPointClass_eq_geometric W P)
    simp only [map_sub, Divisor.toPic_single, one_zsmul, toMul_sub, toMul_ofMul] at divisor
    exact geometric.symm.trans divisor
  refine ⟨g, tateMap_mem_pullbackSpan_of_jacobian_slices M W s hs N.rK repE fK g slice, ?_⟩
  intro P
  let o : T ⟶ (E) := Over.homMk W.projModelZero (by simp)
  exact (slice P).trans (congrArg₂ (· / ·)
    (descendedJacobian_correspondenceSlice N s hs f (ellipticSection W P))
    (descendedJacobian_correspondenceSlice N s hs f o))

/-- After applying the inverse arithmetic Tate comparison, the Tate map
of a point homomorphism realized by an actual elliptic morphism is in the
span of pullbacks on the geometric curve model. -/
theorem descendedJacobian_tateMap_mem_pullbackSpan
    {C₀ : Scheme} [C₀.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C₀ ↘ Spec (.of k))] [IsProper (C₀ ↘ Spec (.of k))]
    {p : M.C ⟶ C₀} {hC : IsPullback p (M.C ↘ Spec (.of K)) (C₀ ↘ Spec (.of k)) b}
    {J : Over (Spec (.of k))} [CommGrpObj J]
    {r : (picardFunctorDegree (C₀ ↘ Spec (.of k)) 0).obj.RepresentableBy J}
    {e : picardZero K M.C ≃* (Over.mk b ⟶ J)}
    (N : DescendedJacobianNormalization (k := k) (K := K) p hC r e)
    (f : (Over.map b).obj (E) ⟶ J)
    (φ : W.toAffine.Point →+ Additive (Over.mk b ⟶ J))
    (realized : ∀ P : W.toAffine.Point,
      (φ P).toMul = descendedJacobianEvaluate f (ellipticSection W P)) :
    (geometricPicardTateEquiv M.C e).symm.toLinearMap.comp (tateModule.map (ℓ:=2) φ) ∈
      picardPullbackSpan W (projectiveWeierstrassModel W) M.C := by
  obtain ⟨g, hg, classes⟩ := exists_tateMap_mem_pullbackSpan_of_descendedJacobian M W N f
  let o : T ⟶ (E) := Over.homMk W.projModelZero (by simp)
  have zeroSection : ellipticSection W 0 = o := by
    apply Over.OverMorphism.ext
    have eq : W.projModelPointsEquiv.symm (0 : W.toAffine.Point) =
        ⟨W.projModelZero, W.projModelZero_projModelOver⟩ :=
      W.projModelPointsEquiv.symm_apply_eq.mpr W.projModelPointsEquiv_projModelZero.symm
    exact congrArg Subtype.val eq
  have atZero : descendedJacobianEvaluate f o = 1 := by
    exact ((congrArg (descendedJacobianEvaluate f) zeroSection).symm.trans (realized 0).symm).trans
      (congrArg Additive.toMul (map_zero φ))
  have zeroValue : (e.symm (descendedJacobianEvaluate f o)).val = 1 :=
    (congrArg (fun z => (e.symm z).val) atZero).trans (congrArg Subtype.val e.symm.map_one)
  have classValue (P : W.toAffine.Point) : (g P).toMul = (e.symm (φ P).toMul).val := by
    have value := classes P
    change (g P).toMul = (e.symm (descendedJacobianEvaluate f (ellipticSection W P))).val /
      (e.symm (descendedJacobianEvaluate f o)).val at value
    exact (value.trans (congrArg₂ (· / ·)
      (congrArg (fun z => (e.symm z).val) (realized P).symm) zeroValue)).trans (div_one _)
  let A := geometricPicardTateEquiv M.C e
  have eq : A.symm.toLinearMap.comp (tateModule.map (ℓ:=2) φ) = tateModule.map (ℓ:=2) g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    let y := A.symm (tateModule.map (ℓ:=2) φ x)
    change y.val n = g (x.val n)
    let L : picardZero K M.C := ⟨(y.val n).toMul, tate_coord_degree_zero _ y n⟩
    have point : e L = (φ (x.val n)).toMul :=
      (geometricPicardTateEquiv_coord M.C e y n).symm.trans
        (congrArg (fun z => (z.val n).toMul) (A.apply_symm_apply (tateModule.map (ℓ:=2) φ x)))
    have inverse : L = e.symm (φ (x.val n)).toMul :=
      (e.symm_apply_apply L).symm.trans (congrArg e.symm point)
    exact Additive.toMul.injective ((congrArg Subtype.val inverse).trans (classValue _).symm)
  change A.symm.toLinearMap.comp (tateModule.map (ℓ:=2) φ) ∈ _
  rw [eq]
  exact hg

end PullbackSpan

section ConstantCurve
open Fpt.CharThree FunctionField

variable (k₀ D : Type) [Field k₀] [CharP k₀ 3] [Finite k₀] [Field D] [Algebra k₀ D]
    [Algebra (RatFunc k₀) D] [IsScalarTower k₀ (RatFunc k₀) D] [FunctionField k₀ D]
    [Algebra k₀ (SeparableClosure D)] [IsScalarTower k₀ D (SeparableClosure D)]

local notation "κ" => separableClosure k₀ (SeparableClosure D)
local notation "c₀" => algebraicClosure k₀ D
local notation "Δ" => geometricConstantExtension k₀ D (SeparableClosure D)
local notation "M" => geometricCurveModel k₀ D
local notation "M₀" => arithmeticFullConstantModel k₀ D
local notation "W₀" => constantModel (κ)

local instance arithmeticSliceConstantAlgebra : Algebra (κ) (Δ) := constantAlgebra (K := D) (κ)
local instance arithmeticSliceFullConstants : Algebra (c₀) (κ) := fullConstantsAlgebra k₀ D
local instance arithmeticSliceAlgClosed : IsAlgClosed (κ) := IsAlgClosure.isAlgClosed (R := k₀) (K := (κ))
local instance arithmeticSliceChar : CharP (κ) 3 := charP_of_injective_algebraMap (algebraMap k₀ (κ)).injective 3
local instance arithmeticSliceDecEq : DecidableEq (κ) := Classical.decEq (κ)
local instance arithmeticSliceElliptic : (W₀).IsElliptic := shortModel_elliptic one_ne_zero
local instance arithmeticSliceBaseOver : (M₀).C.Over (Spec (.of (c₀))) := ⟨(M₀).toBase⟩
local instance arithmeticSliceBaseSmooth : SmoothOfRelativeDimension 1 ((M₀).C ↘ Spec (.of (c₀))) :=
  (M₀).smooth
local instance arithmeticSliceBaseProper : IsProper ((M₀).C ↘ Spec (.of (c₀))) := (M₀).isProper
attribute [local instance] geometricModelOver geometricModelSmooth geometricModelProper

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap (c₀) (κ)))

/-- Pull back a genuinely realized arithmetic point homomorphism by the
normalized Tate equivalence for the constant elliptic curve. -/
theorem arithmeticJacobian_constantCurve_tateMap_mem_pullbackSpan
    {J : Over (Spec (.of (c₀)))} [CommGrpObj J]
    {r : (picardFunctorDegree (M₀).toBase 0).obj.RepresentableBy J}
    {e : picardZero (κ) (M).C ≃* (Over.mk (u) ⟶ J)}
    (N : DescendedJacobianNormalization (k := (c₀)) (K := (κ))
      (geometricModelProjection k₀ D) (geometricModel_isPullback k₀ D) r e)
    (f : (Over.map (u)).obj (Over.mk (W₀).projModelOver) ⟶ J)
    (φ : (W₀).toAffine.Point →+ Additive (Over.mk (u) ⟶ J))
    (realized : ∀ P : (W₀).toAffine.Point,
      (φ P).toMul = descendedJacobianEvaluate f (ellipticSection (W₀) P)) :
    (geometricPicardTateEquiv (M).C e).symm.toLinearMap.comp (tateModule.map (ℓ:=2) φ) ∈
      picardPullbackSpan (W₀) (projectiveWeierstrassModel (W₀)) (M).C := by
  have : GeometricallyIntegral (M₀).toBase := arithmeticModel_geometricallyIntegral k₀ D
  have : GeometricallyIntegral (M).toBase :=
    MorphismProperty.of_isPullback (geometricModel_isPullback k₀ D) ‹GeometricallyIntegral (M₀).toBase›
  exact descendedJacobian_tateMap_mem_pullbackSpan (M) (W₀) N f φ realized

end ConstantCurve

end
end Fpt.MilneConstant.ShaTate
