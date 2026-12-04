import Fpt.References.MilneConstant.ShaUnramifiedCharacterGroup
import Fpt.References.MilneConstant.ShaArithmeticWeilCoordinates

/-! Equality with a finite 2-adic linear combination of geometric
characters can be checked on the actual finite Picard coordinates. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.CharThree Fpt.EllipticGalois FunctionField
noncomputable section
attribute [local instance] Classical.decEq

section Coordinate
variable {H G A : Type*} [AddCommGroup A] (r : G → H) (n : ℕ)
    (φ : JacobianTate.torsion A n →+ ZMod (2^n))

def levelTest : (H → tateModule 2 A) →+ (G → ZMod (2^n)) where
  toFun x g := φ ⟨(x (r g)).val n,tateModule.pow_zsmul_coe _ n⟩
  map_zero' := funext fun _ => φ.map_zero
  map_add' x y := funext fun g => φ.map_add
    ⟨(x (r g)).val n,tateModule.pow_zsmul_coe _ n⟩ ⟨(y (r g)).val n,tateModule.pow_zsmul_coe _ n⟩

theorem levelTest_smul (c : ℤ_[2]) (x : H → tateModule 2 A) :
    levelTest r n φ (c • x) = (c.appr n : ℤ) • levelTest r n φ x := by
  funext g
  exact map_zsmul φ (c.appr n : ℤ) ⟨(x (r g)).val n,tateModule.pow_zsmul_coe _ n⟩
end Coordinate

variable {k D κ : Type} [Field k] [Field D] [Algebra k (SeparableClosure D)]
    [Field κ] [CharP κ 3] [IsAlgClosed κ] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
    [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]
    [Algebra κ C.functionField] [Algebra κ (SeparableClosure C.functionField)]
    [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)
local notation "A" => GeometricPoints (constantModel D)

theorem eq_sum_of_weil_picard_coordinates (e : (Δ) ≃+* F) {I : Type} [Fintype I]
    (x : (Δ).fixingSubgroup → tateModule 2 A) (y : I → (Δ).fixingSubgroup → tateModule 2 A)
    (c : I → ℤ_[2]) (ζ : ℕ → κˣ) (hz : ∀ n, IsPrimitiveRoot (ζ n) (2^n))
    (hn : ∀ n : ℕ, ((2^n:ℕ):κ) ≠ 0)
    (coordinates : ∀ (n : ℕ) (T : Submodule.torsionBy ℤ (constantModel κ).toAffine.Point ((2^n:ℕ):ℤ)),
      let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (Δ).fixingSubgroup)
      let b := arithmeticTorsionOverConstants (κ:=κ) e n
      let φ : JacobianTate.torsion A n →+ ZMod (2^n) :=
        (weilCoordinate (constantModel κ) (hn n) (hz n) T).comp
          ((torsionIndexCongr (by norm_cast : (2:ℤ)^n = ((2^n:ℕ):ℤ))).toAddMonoidHom.comp b.toAddMonoidHom)
      let hξ := (IsPrimitiveRoot.coe_units_iff.mpr (hz n)).map_of_injective (algebraMap κ F).injective
      ∃ (u : unramifiedCharacters (S:=Ω) C.div hξ) (v : I → unramifiedCharacters (S:=Ω) C.div hξ),
        u.val = levelTest r n φ x ∧ (∀ i, (v i).val = levelTest r n φ (y i)) ∧
        unramifiedCharacterPicard C (hn n) hξ u =
          ∑ i, (c i).appr n • unramifiedCharacterPicard C (hn n) hξ (v i)) :
    x = ∑ i, c i • y i := by
  funext h
  apply Subtype.ext
  funext n
  obtain ⟨σ,hs⟩ := (show h.val ∈ (geometricCurveMap e.toRingHom).res.toMonoidHom.range from
    (geometricCurveMap_res_image e).symm ▸ h.property)
  let r := fun σ => (⟨(geometricCurveMap e.toRingHom).res σ,geometricCurveMap_res_mem e.toRingHom σ⟩ : (Δ).fixingSubgroup)
  have hr : r σ = h := Subtype.ext hs
  let b := arithmeticTorsionOverConstants (κ:=κ) e n
  let a := b.trans (torsionIndexCongr (by norm_cast : (2:ℤ)^n = ((2^n:ℕ):ℤ)))
  let t (w : (Δ).fixingSubgroup → tateModule 2 A) : JacobianTate.torsion A n :=
    ⟨(w h).val n,tateModule.pow_zsmul_coe _ n⟩
  refine congrArg Subtype.val (a.injective
    (weilCoordinate_detect (constantModel κ) (hn n) (hz n) (x:=a (t x)) (y:=a (t _)) ?_))
  intro T
  obtain ⟨u,v,hu,hv,heq⟩ := coordinates n T
  let φ := (weilCoordinate (constantModel κ) (hn n) (hz n) T).comp a.toAddMonoidHom
  change u.val = levelTest r n φ x at hu
  change ∀ i, (v i).val = levelTest r n φ (y i) at hv
  have pair : u = ∑ i, (c i).appr n • v i := by
    apply unramifiedCharacterPicard_injective C (hn n) _
    simpa only [map_sum,map_nsmul] using heq
  let hξ := (IsPrimitiveRoot.coe_units_iff.mpr (hz n)).map_of_injective (algebraMap κ F).injective
  let inc := (unramifiedCharacters (S:=Ω) C.div hξ).subtype
  have val := congrArg inc pair
  rw [map_sum] at val
  simp only [map_nsmul] at val
  change u.val = ∑ i, (c i).appr n • (v i).val at val
  have same : levelTest r n φ x = levelTest r n φ (∑ i, c i • y i) := by
    rw [← hu, val, map_sum]
    simp only [levelTest_smul, natCast_zsmul]
    exact Finset.sum_congr rfl fun i _ => congrArg ((c i).appr n • ·) (hv i)
  have localEq (w : (Δ).fixingSubgroup → tateModule 2 A) :
      levelTest r n φ w σ = φ (t w) :=
    congrArg (fun h' : (Δ).fixingSubgroup =>
      φ ⟨(w h').val n,tateModule.pow_zsmul_coe _ n⟩) hr
  exact (localEq x).symm.trans ((congrFun same σ).trans (localEq _))

end
end Fpt.MilneConstant.ShaTate
