import Fpt.References.MilneConstant.ShaPicardSpanComparison
import Fpt.References.MilneConstant.ShaWeilArithmeticPullback
import Fpt.References.MilneConstant.ShaKummerPointSpan

/-! A finite family of elliptic curve maps which realizes the Picard
coordinates of a tower also realizes its geometric Kummer character. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField Fpt.MilneConstant.ShaExt
noncomputable section
attribute [local instance] Classical.decEq modelClassOver modelClassCurve modelClassSmooth modelClassProper modelClassNoetherian
variable {k D κ : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
    (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))] [Algebra κ C.functionField]
    [Algebra κ (SeparableClosure C.functionField)] [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]
attribute [local instance] modelArithmeticElliptic
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)
local notation "A" => GeometricPoints (constantModel D)
local notation "W" => constantModel κ

theorem zsmul_mem_point_span_of_picard_pullbacks (e : (Δ) ≃+* F)
    (hC : TauCeti.IsFunctionField κ F) (constants : algebraMap κ F = (C ↘ Spec (.of κ)).functionFieldConstants)
    (M : AlgebraicCurve.CurveModel κ (W).toAffine.FunctionField)
    {I : Type} [Fintype I] (q : I → (C ⟶ M.C)) [∀ i, IsFinite (q i)] [∀ i, Flat (q i)]
    [∀ i, (q i).IsOver (Spec (.of κ))]
    (x : (Δ).fixingSubgroup → tateModule 2 A) (d : ℤ) (c : I → ℤ_[2])
    (ζ : ℕ → κˣ) (hz : ∀ n, IsPrimitiveRoot (ζ n) (2^n)) (hn : ∀ n : ℕ, ((2^n:ℕ):κ) ≠ 0)
    (classes : ∀ n (T : Submodule.torsionBy ℤ (W).toAffine.Point ((2^n:ℕ):ℤ)),
      let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (Δ).fixingSubgroup)
      let test := levelTest r n (arithmeticWeilTest e n (hz n) (hn n) T)
      ∃ f : KummerFunction C.div (algebraMap κ Ω (ζ n:κ)) (test x),
        d • (geometricUnramifiedPowersEquivPic (K:=κ) C (2^n) (hn n) (QuotientAddGroup.mk' _ f.function)).val =
          ∑ i, (c i).appr n • (Pic.mapHom (q i)).toAdditive ((ellipticPointPicard W M T.val).val)) :
    d • x ∈ Submodule.span ℤ_[2] (Set.range (geometricPointCharacter k (D:=D))) := by
  let a (i : I) := arithmeticGenericPoint e (flatModelFunctionFieldMap M (q i) constants)
  let y (i : I) := geometricPointCharacter k (a i)
  have eq : d • x = ∑ i, c i • y i := by
    apply zsmul_eq_sum_of_picard_classes C e x y d c ζ hz hn
    intro n T
    have tower := IsScalarTower.algebraMap_apply κ F Ω (ζ n:κ)
    obtain ⟨f,hf⟩ := classes n T
    choose g hg using fun i => exists_arithmetic_flatModel_point_picard M (q i) constants e hC n (hz n) (hn n) T
    change ∃ (f' : KummerFunction C.div (algebraMap F Ω (algebraMap κ F (ζ n:κ))) _)
      (g' : ∀ i, KummerFunction C.div (algebraMap F Ω (algebraMap κ F (ζ n:κ))) _), _
    rw [← tower]
    exact ⟨f,g,hf.trans (Finset.sum_congr rfl fun i _ => congrArg ((c i).appr n • ·) (hg i).symm)⟩
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a i,rfl⟩)

end
end Fpt.MilneConstant.ShaTate
