import Fpt.References.MilneConstant.ShaArithmeticPointPicard

/-! A finite algebraic realization up to isogeny can be checked in the
ordinary Picard group of the geometric curve, using its Weil functions. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme AddCommGroup
open Fpt.CharThree Fpt.EllipticGalois FunctionField Fpt.MilneConstant.ShaExt
noncomputable section
attribute [local instance] Classical.decEq
variable {k D κ : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [IsAlgClosed κ]
    (C : Scheme.{0}) [C.Over (Spec (.of κ))] [IsIntegral C] [IsNoetherian C]
    [IsCurve (C ↘ Spec (.of κ))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))]
    [IsProper (C ↘ Spec (.of κ))] [Algebra κ C.functionField]
    [Algebra κ (SeparableClosure C.functionField)] [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)
local notation "A" => GeometricPoints (constantModel D)

theorem unramifiedCharacterPicard_spec {n : ℕ} [NeZero n] {ξ : F} (prim : IsPrimitiveRoot ξ n)
    (hn : (n:κ) ≠ 0) (u : unramifiedCharacters (S:=Ω) C.div prim)
    (f : KummerFunction C.div (algebraMap F Ω ξ) u.val) :
    unramifiedCharacterPicard C hn prim u =
      geometricUnramifiedPowersEquivPic (K:=κ) C n hn (QuotientAddGroup.mk' _ f.function) :=
  congrArg (geometricUnramifiedPowersEquivPic (K:=κ) C n hn) (unramifiedCharacterPowerClass_spec C.div prim u f)

theorem zsmul_eq_sum_of_picard_classes (e : (Δ) ≃+* F) {I : Type} [Fintype I]
    (x : (Δ).fixingSubgroup → tateModule 2 A) (y : I → (Δ).fixingSubgroup → tateModule 2 A)
    (d : ℤ) (c : I → ℤ_[2]) (ζ : ℕ → κˣ) (hz : ∀ n, IsPrimitiveRoot (ζ n) (2^n))
    (hn : ∀ n : ℕ, ((2^n:ℕ):κ) ≠ 0)
    (classes : ∀ (n : ℕ) (T : Submodule.torsionBy ℤ (constantModel κ).toAffine.Point ((2^n:ℕ):ℤ)),
      let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (Δ).fixingSubgroup)
      let test := levelTest r n (arithmeticWeilTest e n (hz n) (hn n) T)
      let ξ := algebraMap F Ω (algebraMap κ F (ζ n:κ))
      ∃ (f : KummerFunction C.div ξ (test x)) (g : ∀ i, KummerFunction C.div ξ (test (y i))),
        d • (geometricUnramifiedPowersEquivPic (K:=κ) C (2^n) (hn n) (QuotientAddGroup.mk' _ f.function)).val =
          ∑ i, (c i).appr n • (geometricUnramifiedPowersEquivPic (K:=κ) C (2^n) (hn n)
            (QuotientAddGroup.mk' _ (g i).function)).val) :
    d • x = ∑ i, c i • y i := by
  apply eq_sum_of_weil_picard_coordinates C e (d • x) y c ζ hz hn
  intro n T
  let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (Δ).fixingSubgroup)
  let test := levelTest r n (arithmeticWeilTest e n (hz n) (hn n) T)
  let hξ := (IsPrimitiveRoot.coe_units_iff.mpr (hz n)).map_of_injective (algebraMap κ F).injective
  obtain ⟨f,g,eq⟩ := classes n T
  let u : unramifiedCharacters (S:=Ω) C.div hξ := ⟨test x,⟨f⟩⟩
  let v (i : I) : unramifiedCharacters (S:=Ω) C.div hξ := ⟨test (y i),⟨g i⟩⟩
  refine ⟨d • u,v,(map_zsmul test d x).symm,fun _ => rfl,?_⟩
  rw [map_zsmul]
  apply Subtype.ext
  let inc := (AddSubgroup.torsionBy (Additive C.Pic) ((2^n:ℕ):ℤ)).subtype
  change inc (d • _) = inc (∑ i, _)
  rw [map_zsmul, map_sum]
  simp only [map_nsmul]
  rw [unramifiedCharacterPicard_spec C hξ (hn n) u f]
  exact eq.trans (Finset.sum_congr rfl fun i _ =>
    congrArg (fun a => (c i).appr n • inc a) (unramifiedCharacterPicard_spec C hξ (hn n) (v i) (g i)).symm)

end
end Fpt.MilneConstant.ShaTate
