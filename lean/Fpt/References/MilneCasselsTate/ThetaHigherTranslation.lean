import Fpt.References.MilneCasselsTate.ThetaHigherSections
import Fpt.References.PoonenStoll.OriginShortTranslation

/-! The higher theta factor for n-torsion is scalar. Translation by −P
sends the point Q in the support of a divisor to Q+P. -/
namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.CharThree Fpt.PoonenStoll Fpt.PoonenStoll.Divisor
open Fpt.PoonenStoll.EllipticFunction Fpt.PoonenStoll.PrincipalDivisors WeierstrassCurve
noncomputable section
set_option maxHeartbeats 600000
set_option quotPrecheck false
attribute [local instance] Classical.decEq

section Divisors
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : cocycles G A) (n : ℕ)

theorem divisionDivisor_support (P : A) (hp : n • P = 0) :
    (divisionDivisor z n P).val.val = n • (point z P - point z 0) := by
  change n • (point z P - point z 0) - (point z (n • P) - point z 0) = _
  rw [hp,sub_self,sub_zero]

theorem divisionDivisor_translate (P Q : A) (hp : n • P = 0) (hq : n • Q = 0) :
    divisionDivisor z n P + pullbackPrincipal z (-P) (divisionDivisor z n Q) = divisionDivisor z n (P+Q) := by
  have hs : n • (P+Q) = 0 := by rw [nsmul_add,hp,hq,add_zero]
  apply Subtype.ext; apply Subtype.ext
  change (divisionDivisor z n P).val.val + (pullbackTranslation z (-P)) (divisionDivisor z n Q).val.val = _
  rw [divisionDivisor_support z n P hp,divisionDivisor_support z n Q hq,divisionDivisor_support z n _ hs]
  simp only [map_nsmul,map_sub,pullbackTranslation_point,sub_neg_eq_add,zero_add]
  rw [add_comm Q P,← nsmul_add]
  congr 1
  abel

end Divisors

variable {K : Type} [Field K] [CharP K 3] [IsSepClosed K] {a b : K} [(shortModel a b).IsElliptic]
local notation "E" => shortModel a b
local notation "U" => (shortModel a b).toAffine
local notation "F" => (shortModel a b).toAffine.FunctionField
variable {G : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace (shortModel a b).toAffine.Point]
  [IsTopologicalAddGroup (shortModel a b).toAffine.Point] [DistribMulAction G (shortModel a b).toAffine.Point]
  (z : cocycles G (shortModel a b).toAffine.Point)

private theorem divisionClass (n : ℕ) (P : (U).Point) :
    Additive.ofMul (QuotientGroup.mk (divisionSection E z n P) : FunctionsModConstants U) =
      functionOfPrincipalDivisor U z (divisionDivisor z n P) :=
  congrArg Additive.ofMul (mk_rigidify U _)

/-- In the function field of the geometric short curve, the product of
the two translated n-division sections differs from the section of P+Q
by a ground-field scalar. -/
theorem divisionSection_factor_scalar (ha : a ≠ 0) (n : ℕ) (P Q : (U).Point)
    (hp : n • P = 0) (hq : n • Q = 0) :
    ∃ c : Kˣ, divisionSection E z n P * translateUnits E (-P) (divisionSection E z n Q) =
      Units.map (algebraMap K F).toMonoidHom c * divisionSection E z n (P+Q) := by
  let j := functionOfPrincipalDivisor U z
  have e := (j.map_add _ _).symm.trans <| congrArg j (divisionDivisor_translate z n P Q hp hq)
  change j (divisionDivisor z n P) + j (pullbackPrincipal z (-P) (divisionDivisor z n Q)) =
    j (divisionDivisor z n (P+Q)) at e
  dsimp only [j] at e
  rw [short_translation_equivariant ha z,← divisionClass z n P,← divisionClass z n Q,
    ← divisionClass z n (P+Q)] at e
  let u := divisionSection E z n P * translateUnits E (-P) (divisionSection E z n Q)
  let t := divisionSection E z n (P+Q)
  let π := QuotientGroup.mk' (Units.map (algebraMap K F).toMonoidHom).range
  have eq : π u = π t := congrArg Additive.toMul e
  have h : π (u/t) = 1 := by rw [map_div,eq,div_self']
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff _).mp h
  exact ⟨c,div_eq_iff_eq_mul.mp hc.symm⟩

end
end Fpt.MilneCasselsTate.Theta
