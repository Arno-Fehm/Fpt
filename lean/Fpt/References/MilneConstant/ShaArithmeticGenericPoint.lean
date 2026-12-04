import Fpt.References.MilneConstant.ShaWeilArithmeticPoints
import Fpt.References.MilneConstant.ShaGeometricPointCharacter
import Fpt.References.MilneConstant.ShaAlgebraicPicard

/-! A geometric elliptic map gives an actual point over the arithmetic
separable closure. The Kummer character of this point is the one obtained
by lifting the generic point through multiplication on the elliptic curve. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

section Generic
variable {κ F B : Type} [Field κ] [Field F] [Field B] [Algebra κ F] [Algebra F B]
    [Algebra κ B] [IsScalarTower κ F B] (W : WeierstrassCurve κ) [W.IsElliptic]

def genericMapValue (j : W.toAffine.FunctionField →ₐ[κ] F) : (W⁄B).toAffine.Point :=
  Point.map ((IsScalarTower.toAlgHom κ F B).comp j) (genericPoint W.toAffine)

theorem genericMapValue_fixed (j : W.toAffine.FunctionField →ₐ[κ] F) (σ : Gal(B/F)) :
    pointsOverConstantsAction W σ (genericMapValue W j) = genericMapValue W j := by
  unfold pointsOverConstantsAction genericMapValue
  rw [Point.map_map]
  have eq : (σ.restrictScalars κ).toAlgHom.comp ((IsScalarTower.toAlgHom κ F B).comp j) =
      (IsScalarTower.toAlgHom κ F B).comp j := AlgHom.ext fun t => σ.commutes (j t)
  rw [eq]

theorem IsGenericDivision.multiple_eq [d : DecidableEq B] {m : ℤ}
    {j : W.toAffine.FunctionField →ₐ[κ] F} {p : (W⁄B).toAffine.Point}
    {χ : Gal(B/F) → Submodule.torsionBy ℤ W.toAffine.Point m}
    (rep : IsGenericDivision W m j p χ) : m • p = genericMapValue W j := by
  have hd : d = Classical.decEq B := Subsingleton.elim _ _
  subst d
  exact rep.1

theorem IsGenericDivision.action_eq [d : DecidableEq B] {N : ℕ} [NeZero N]
    {j : W.toAffine.FunctionField →ₐ[κ] F} {p : (W⁄B).toAffine.Point}
    {χ : Gal(B/F) → Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)}
    (rep : IsGenericDivision W (N:ℤ) j p χ) (σ : Gal(B/F)) :
    pointsOverConstantsAction W σ p - p = (torsionBaseChange W N B (χ σ)).val := by
  have hd : d = Classical.decEq B := Subsingleton.elim _ _
  subst d
  exact rep.2 σ
end Generic

variable {k D κ F : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [Field F]
    [Algebra κ F] [Algebra κ (SeparableClosure F)] [IsScalarTower κ F (SeparableClosure F)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "W" => constantModel κ
local notation "A" => GeometricPoints (constantModel D)
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)

def arithmeticGenericPoint (e : (Δ) ≃+* F) (j : (W).toAffine.FunctionField →ₐ[κ] F) :
    fixedGeometricPoints k (D:=D) := by
  let g := geometricPointsOverConstants (κ:=κ) e
  let a := g.symm (genericMapValue (B:=Ω) W j)
  refine ⟨a, fun h => ?_⟩
  have mem : h.val ∈ (geometricCurveMap e.toRingHom).res.toMonoidHom.range :=
    (geometricCurveMap_res_image e).symm ▸ h.property
  obtain ⟨σ,hs⟩ := mem
  change (geometricCurveMap e.toRingHom).res σ = h.val at hs
  apply g.injective
  change g (h.val • a) = g a
  rw [← hs, geometricPointsOverConstants_galois]
  change pointsOverConstantsAction W σ (g (g.symm _)) = g (g.symm _)
  rw [g.apply_symm_apply]
  exact genericMapValue_fixed W j σ

theorem arithmeticGenericPoint_character (e : (Δ) ≃+* F) (j : (W).toAffine.FunctionField →ₐ[κ] F)
    (n : ℕ) {p : ((W)⁄Ω).toAffine.Point}
    {χ : Galois F → Submodule.torsionBy ℤ (W).toAffine.Point ((2:ℤ)^n)}
    (rep : IsGenericDivision W ((2:ℤ)^n) j p χ) (σ : Galois F) :
    geometricPointsOverConstants (κ:=κ) e
        ((geometricPointCharacter k (arithmeticGenericPoint e j)
          ⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩).val n) =
      (torsionBaseChange W (2^n) Ω ⟨(χ σ).val,by simpa using (χ σ).property⟩).val := by
  let g := geometricPointsOverConstants (κ:=κ) e
  let b := g.symm p
  have mult : (2:ℤ)^n • b = (arithmeticGenericPoint e j).val := by
    change (2:ℤ)^n • g.symm p = g.symm _
    rw [← map_zsmul]
    exact congrArg g.symm (rep.multiple_eq W)
  rw [geometricPointCharacter_at k _ _ n b mult, map_sub, geometricPointsOverConstants_galois]
  change pointsOverConstantsAction W σ (g (g.symm p)) - g (g.symm p) = _
  rw [g.apply_symm_apply]
  have eq : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by norm_cast
  have adapt {m : ℤ} (hm : ((2^n:ℕ):ℤ) = m)
      (ψ : Galois F → Submodule.torsionBy ℤ (W).toAffine.Point m)
      (hr : IsGenericDivision W m j p ψ) :
      pointsOverConstantsAction W σ p - p =
        (torsionBaseChange W (2^n) Ω ⟨(ψ σ).val, hm.symm ▸ (ψ σ).property⟩).val := by
    subst m
    exact hr.action_eq W σ
  exact adapt eq χ rep

end
end Fpt.MilneConstant.ShaTate
