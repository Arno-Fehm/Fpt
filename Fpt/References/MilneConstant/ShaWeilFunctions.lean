import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.TorsionDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus

/-! A Weil function downstairs and its root on the multiplication cover,
normalized so that the pullback equation holds exactly. -/
namespace Fpt.MilneConstant.ShaTate
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny AlgebraicGeometry IsDedekindDomain
noncomputable section
attribute [local instance] Classical.decEq

variable {k : Type*} [Field k] [IsSepClosed k] (W : WeierstrassCurve k) [W.IsElliptic]
local notation "L" => W.toAffine.FunctionField
private local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
attribute [local instance] isIntegrallyClosedIn_functionField

theorem exists_weil_functions (N : ℕ) [NeZero N] (hN : (N:k) ≠ 0)
    (T : Submodule.torsionBy ℤ W.toAffine.Point (N:ℤ)) :
    ∃ f g : (L)ˣ,
      Divisor.principal W.toAffine.isFunctionField f =
        (N:ℤ) • (WeilDivisor.ofPoint (W.toAffine.pointEquivDegreeOnePlace T.val).val -
          WeilDivisor.ofPoint (Place.infinity W.toAffine)) ∧
      ∀ hn : psiFunctionField W (N:ℤ) ≠ 0,
        (g : L)^N = (mulByIntIsogeny W hn).fieldPullback (f : L) ∧
        Divisor.principal W.toAffine.isFunctionField g = weilPairingDivisor W hn T.val := by
  have hNk : ((N:ℤ):k) ≠ 0 := by simpa using hN
  have tors := (Submodule.mem_torsionBy_iff _ _).mp T.property
  let hn := psiFunctionField_ne_zero W hNk
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor W hNk tors
  obtain ⟨f, hf⟩ := W.toAffine.exists_principal_eq_zsmul_ofPoint_sub_infinity tors
  let a := (mulByIntIsogeny W hn).fieldPullback
  letI : Algebra (L) (L) := a.toAlgebra
  have same : Divisor.principal W.toAffine.isFunctionField (g ^ (N:ℤ)) =
      Divisor.principal W.toAffine.isFunctionField (Units.map a.toMonoidHom f) := by
    change _ = Divisor.principal W.toAffine.isFunctionField
      (Units.map (algebraMap (L) (L) : (L) →* (L)) f)
    rw [← divisorPullback_principal _ (fun _ => rfl), hf, map_zsmul, map_sub,
      ← weilPairingDivisor_def W hn T.val, ← hg, Divisor.principal_zpow]
  obtain ⟨c, hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq _
    (isIntegrallyClosedIn_functionField W.toAffine) same
  let u := Units.map (algebraMap k (L)).toMonoidHom c
  have hu : Divisor.principal W.toAffine.isFunctionField u = 0 :=
    (Divisor.principal_eq_zero_iff _ (isIntegrallyClosedIn_functionField W.toAffine) _).2 ⟨c, rfl⟩
  refine ⟨u * f, g, by rwa [Divisor.principal_mul, hu, zero_add], fun _ => ⟨?_, hg⟩⟩
  change (g : L)^N = a ((u : L) * f)
  rw [map_mul, show a (u : L) = algebraMap k (L) c from a.commutes (c : k)]
  rw [zpow_natCast, Units.val_pow_eq_pow_val] at hc
  exact hc.trans (congrArg (fun t : L => algebraMap k (L) (c:k) * t)
    (show ((Units.map a.toMonoidHom f : (L)ˣ) : L) = a (f : L) from rfl))

end
end Fpt.MilneConstant.ShaTate
