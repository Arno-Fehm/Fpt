import Fpt.References.MilneConstant.ShaGenericDivision
import Fpt.References.MilneConstant.ShaWeilFunctions

/-! The functions of a nonconstant elliptic point and its division point
give the Kummer equations for every Weil coordinate at once. -/
namespace Fpt.MilneConstant.ShaTate
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny AlgebraicGeometry
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {k F Ω : Type*} [Field k] [IsSepClosed k] [Field F] [Field Ω] [IsSepClosed Ω]
  [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  (W : WeierstrassCurve k) [W.IsElliptic]
local notation "L" => W.toAffine.FunctionField
local notation "U" => Submodule.torsionBy ℤ W.toAffine.Point

theorem exists_generic_weil_division (N : ℕ) [NeZero N] (hN : (N:k) ≠ 0) (j : (L) →ₐ[k] F) :
    ∃ (P : (W⁄Ω).toAffine.Point) (δ : Gal(Ω/F) → U (N:ℤ)),
      (N:ℤ) • P = Point.map ((IsScalarTower.toAlgHom k F Ω).comp j) (genericPoint W.toAffine) ∧
      (∀ σ : Gal(Ω/F), Point.map (σ.restrictScalars k).toAlgHom P - P =
        Point.baseChange (W' := W.toAffine) k Ω (Point.equivBaseChangeSelf _ (δ σ).val)) ∧
      ∀ T : U (N:ℤ), ∃ (f : (L)ˣ) (u : Ωˣ),
        Divisor.principal W.toAffine.isFunctionField f =
          (N:ℤ) • (WeilDivisor.ofPoint (W.toAffine.pointEquivDegreeOnePlace T.val).val -
            WeilDivisor.ofPoint (Place.infinity W.toAffine)) ∧
        (u:Ω)^N = algebraMap F Ω (j (f:L)) ∧
        ∀ σ : Gal(Ω/F), σ (u:Ω) =
          algebraMap k Ω (((weilPairing W N hN (δ σ) T).toMul : kˣ) : k) * u := by
  have hNk : ((N:ℤ):k) ≠ 0 := by simpa using hN
  let hn := psiFunctionField_ne_zero W hNk
  obtain ⟨b, hb, mult, deck⟩ := exists_generic_division_lift (Ω:=Ω) W.toAffine (N:ℤ) hn hNk j
  choose t tors act points using deck
  let e := Point.equivBaseChangeSelf W.toAffine
  let δ (σ : Gal(Ω/F)) : U (N:ℤ) := ⟨e.symm (t σ), by
    change (N:ℤ) • e.symm (t σ) = 0
    rw [← map_zsmul, tors, map_zero]⟩
  have δval (σ : Gal(Ω/F)) : e (δ σ).val = t σ := e.apply_symm_apply _
  refine ⟨Point.map b (genericPoint W.toAffine), δ, mult, fun σ => ?_, fun T => ?_⟩
  · rw [points, ← δval σ]
  · obtain ⟨f,g,divf,root⟩ := exists_weil_functions W N hN T
    obtain ⟨power, divg⟩ := root hn
    refine ⟨f, Units.map b.toMonoidHom g, divf, ?_, fun σ => ?_⟩
    · change (b (g:L))^N = _
      rw [← map_pow, power, hb]
    · have ratio := algebraMap_weilPairing W N hN (S:=δ σ) (T:=T) divg
      have factor := (div_eq_iff g.ne_zero).mp ratio.symm
      change σ (b (g:L)) = _ * b (g:L)
      rw [← act σ, ← δval σ, factor, map_mul, b.commutes]

end
end Fpt.MilneConstant.ShaTate
