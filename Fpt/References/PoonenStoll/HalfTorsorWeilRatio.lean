import Fpt.References.MilneTate.WeilTwoSigns
import Fpt.References.PoonenStoll.AngularEvaluation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic

/-! The divisor-theoretic Weil pairing gives the translation ratio in the
angular coordinates used by the homogeneous-space construction. -/

namespace Fpt.PoonenStoll.EllipticFunction
open WeierstrassCurve WeierstrassCurve.Affine Fpt.MilneTate Fpt.Kummer
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type*} [Field K] [IsSepClosed K] [NeZero (2 : K)]
  (W : WeierstrassCurve K) [W.IsElliptic]
local notation "F" => W.toAffine.FunctionField
local notation "E₂" => torsionTwo W.toAffine.Point
local notation "T₂" => Submodule.torsionBy ℤ W.toAffine.Point (2 : ℤ)

/-- The two-torsion subgroups used by the Kummer and isogeny APIs have
the same points. -/
def divisionTwoTorsionEquiv : E₂ ≃+ T₂ where
  toFun x := ⟨x.val, (Submodule.mem_torsionBy_iff _ _).mpr (by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    exact x.property)⟩
  invFun x := ⟨x.val, by
    change (2 : ℕ) • x.val = 0
    have h := (Submodule.mem_torsionBy_iff _ _).mp x.property
    simpa only [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] using h⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

variable [IsAddKleinFour (torsionTwo W.toAffine.Point)]

/-- The divisor-theoretic pairing is the sign used by the cohomological cup. -/
theorem isogenyWeilPairing_eq_sign (S T : E₂) :
    TauCeti.Isogeny.weilPairing W 2 (NeZero.ne (2 : K))
      (divisionTwoTorsionEquiv W S) (divisionTwoTorsionEquiv W T) =
        muTwoRootsEquiv K (weilTwo E₂ S T) := by
  let e := divisionTwoTorsionEquiv W
  let p := TauCeti.Isogeny.weilPairing W 2 (NeZero.ne (2 : K))
  let s := muTwoRootsEquiv K
  let pairing : E₂ →+ E₂ →+ MuTwo :=
    AddMonoidHom.mk' (fun x => s.symm.toAddMonoidHom.comp ((p (e x)).comp e.toAddMonoidHom))
      (fun x y => AddMonoidHom.ext fun t => by
        change s.symm (p (e (x + y)) (e t)) = s.symm (p (e x) (e t)) + s.symm (p (e y) (e t))
        rw [map_add, map_add, AddMonoidHom.add_apply, map_add])
  have alt (x : E₂) : pairing x x = 0 := by
    change s.symm (p (e x) (e x)) = 0
    rw [TauCeti.Isogeny.weilPairing_self, map_zero]
  have nd (x : E₂) (hx : ∀ y, pairing x y = 0) : x = 0 := by
    apply (map_eq_zero_iff e e.injective).mp
    apply TauCeti.Isogeny.weilPairing_nondegenerate W 2 (NeZero.ne (2 : K))
    intro y
    obtain ⟨t, rfl⟩ := e.surjective y
    exact (map_eq_zero_iff s.symm s.symm.injective).mp (hx t)
  have h := DFunLike.congr_fun (DFunLike.congr_fun (weilTwo_unique pairing alt nd) S) T
  exact (s.apply_symm_apply _).symm.trans (congrArg s h)

/-- For a function with divisor `[2]^*([T]-[0])`, translation by `S`
multiplies the function by the cohomological Weil sign. -/
theorem translate_divisionWeil (S T : E₂) {f : Fˣ}
    {hψ : TauCeti.Isogeny.psiFunctionField W (2 : ℤ) ≠ 0}
    (hf : TauCeti.Divisor.principal W.toAffine.isFunctionField f =
      TauCeti.Isogeny.weilPairingDivisor W hψ T.val) :
    translateFunction W (Point.equivBaseChangeSelf _ S.val) f.val =
      algebraMap K F ((muTwoSign K (weilTwo E₂ S T)).toMul : K) * f.val := by
  have h := TauCeti.Isogeny.algebraMap_weilPairing W 2 (NeZero.ne (2 : K))
    (S := divisionTwoTorsionEquiv W S) (T := divisionTwoTorsionEquiv W T) (g := f) hf
  rw [isogenyWeilPairing_eq_sign, muTwoRootsEquiv_val] at h
  rw [translateFunction_eq_translation]
  exact ((eq_div_iff f.ne_zero).mp h).symm

/-- The sign on rational functions also governs angular evaluation,
including points where the function has a zero or pole. -/
theorem leading_translate_divisionWeil
    (Q : (W.toAffine⁄K).Point) (S T : E₂) {f : Fˣ}
    {hψ : TauCeti.Isogeny.psiFunctionField W (2 : ℤ) ≠ 0}
    (hf : TauCeti.Divisor.principal W.toAffine.isFunctionField f =
      TauCeti.Isogeny.weilPairingDivisor W hψ T.val) :
    AngularComponent.functionLeading W.toAffine
        (translateFunction W (Q + Point.equivBaseChangeSelf _ S.val) f.val) =
      ((muTwoSign K (weilTwo E₂ S T)).toMul : K) *
        AngularComponent.functionLeading W.toAffine (translateFunction W Q f.val) := by
  rw [translateFunction_add]
  change AngularComponent.functionLeading W.toAffine
      (translateFunction W Q (translateFunction W (Point.equivBaseChangeSelf _ S.val) f.val)) = _
  rw [translate_divisionWeil W S T hf, map_mul, AlgHom.commutes, map_mul,
    AngularComponent.functionLeading_scalar]

end
end Fpt.PoonenStoll.EllipticFunction
