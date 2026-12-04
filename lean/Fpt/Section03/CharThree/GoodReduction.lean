import Fpt.Section03.General.DVRComparison
import Fpt.Section03.CharThree.WildCubic
import Fpt.Section03.CharThree.Isotrivial
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! At a simple sign prime the other quartic's Jacobian and its twists by
local units have good reduction in the usual Weierstrass sense. -/

namespace Fpt.CharThree
noncomputable section
open Polynomial CompletedPlace

theorem goodReduction_of_unit_discriminant {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]
    (hu : (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ=1) :
    W.HasGoodReduction R := by
  let : WeierstrassCurve.IsMinimal R W := by
    refine ⟨⟨by simpa using (inferInstance : WeierstrassCurve.IsIntegral R W),?_⟩⟩
    intro C _ _
    change (WeierstrassCurve.valuation_Δ_aux R (C • W)).val ≤ (WeierstrassCurve.valuation_Δ_aux R (1 • W)).val
    rw [one_smul,WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W,hu]
    exact (WeierstrassCurve.valuation_Δ_aux R (C • W)).property
  exact ⟨hu⟩

variable {k : Type} [Field k] [CharP k 3]

/-- Every unit twist of a unit-parameter short model retains its good
reduction over this completion. -/
theorem unit_twist_goodReduction (P : Place k) {a t : FieldAt P}
    (ha : Valued.v a=1) (ht : Valued.v t=1) :
    (shortModel (t^2*a) (t^3*a)).HasGoodReduction (integers (FieldAt P)) := by
  let K := FieldAt P
  let O := integers K
  let v : Valuation K Γ := Valued.v
  let : CharP K 3 := ((inclusion P).charP_iff_charP 3).mp inferInstance
  let W := shortModel (t^2*a) (t^3*a)
  have h₂ : v (t^2*a)=1 := by rw [map_mul,map_pow,ht,ha]; simp
  have h₃ : v (t^3*a)=1 := by rw [map_mul,map_pow,ht,ha]; simp
  let : WeierstrassCurve.IsIntegral O W := by
    apply WeierstrassCurve.isIntegral_of_exists_lift
    · exact ⟨0,map_zero _⟩
    · exact ⟨0,map_zero _⟩
    · exact ⟨0,map_zero _⟩
    · exact ⟨⟨-(t^2*a),by change v (-(t^2*a))≤1; rw [v.map_neg,h₂]⟩,rfl⟩
    · exact ⟨⟨t^3*a,h₃.le⟩,rfl⟩
  apply goodReduction_of_unit_discriminant W
  rw [dvr_valuation_eq,shortModel_discriminant,map_pow,h₂,one_pow]

/-- Polynomial sign primes away from the parameter and twisting multiplier
satisfy the hypotheses for good reduction, also after any further unit twist. -/
theorem goodReduction_off_sign_prime {P a t : k[X]} (hp : Irreducible P)
    (ha : ¬P∣a) (ht : ¬P∣t) (d : FieldAt (some (primePlace hp) : Place k)) (hd : Valued.v d=1) :
    let Q : Place k := some (primePlace hp)
    let j := polynomialMap Q
    (shortModel ((d*j t)^2*j a) ((d*j t)^3*j a)).HasGoodReduction (integers (FieldAt Q)) := by
  let ν := primePlace hp
  have hu (f : k[X]) (hf : ¬P∣f) : Valued.v (polynomialMap (some ν) f)=1 := by
    apply (value_poly_unit ν f).mpr
    change ¬Ideal.Quotient.mk ν.asIdeal f=0
    rwa [Ideal.Quotient.eq_zero_iff_mem,show ν.asIdeal=Ideal.span {P} from rfl,Ideal.mem_span_singleton]
  apply unit_twist_goodReduction _ (hu a ha)
  rw [map_mul,hd,hu t ht,one_mul]

end
end Fpt.CharThree
