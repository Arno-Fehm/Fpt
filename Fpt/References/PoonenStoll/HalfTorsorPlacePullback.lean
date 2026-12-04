import Fpt.References.PoonenStoll.HalfTorsorPlaceDivisor
import Fpt.References.PoonenStoll.HalfTorsorWeilRatio
import Fpt.References.PoonenStoll.AngularDivisionFiber

/-! The two division fibres in the homogeneous-space chart lift give the
divisor used by the isogeny Weil pairing. -/

namespace Fpt.PoonenStoll.PrincipalDivisors
open Fpt.Kummer Fpt.MilneTate WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {K : Type*} [Field K] [IsSepClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "A" => W.toAffine.Point
local instance : IsDedekindDomain W.toAffine.CoordinateRing :=
  have := WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing W.toAffine
  W.toAffine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed

variable {G : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace W.toAffine.Point] [IsTopologicalAddGroup W.toAffine.Point]
  [DistribMulAction G W.toAffine.Point]
  (twice : Function.Surjective (nsmulAddMonoidHom (α := W.toAffine.Point) 2))
  (four : Nat.card (torsionTwo W.toAffine.Point) = 4) (z : cocycles G W.toAffine.Point)

omit [IsSepClosed K] in
private theorem asPlaceDivisor_divisionPullback_point (h2 : ((2 : ℤ) : K) ≠ 0) (P : A) :
    asPlaceDivisor W.toAffine (Divisor.divisionPullback twice four z (Divisor.point (2 • z) P)) =
      ∑ R ∈ (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W h2) P).toFinset,
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine R).val := by
  let s := (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W h2) P).toFinset
  have hs : ∀ R, R ∈ s ↔ (2 : ℕ) • R = P := by
    intro R
    change R ∈ (finite_setOf_zsmul_eq W (psiFunctionField_ne_zero W h2) P).toFinset ↔ _
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
  rw [Divisor.divisionPullback_point_eq_sum twice four z P s hs]
  change asPlaceDivisor W.toAffine (∑ R ∈ s, FreeAbelianGroup.of R) =
    ∑ R ∈ s, WeilDivisor.ofPoint (pointEquivDegreeOnePlace W.toAffine R).val
  simp only [map_sum, asPlaceDivisor_of]

/-- Replacing geometric points by their places commutes with the
division pullback on any point-supported divisor. -/
theorem asPlaceDivisor_divisionPullback (h2 : ((2 : ℤ) : K) ≠ 0)
    (D : Divisor.Divisors (2 • z)) :
    letI := (mulByIntIsogeny W (psiFunctionField_ne_zero W h2)).fieldPullback.toAlgebra
    asPlaceDivisor W.toAffine (Divisor.divisionPullback twice four z D) =
      (mulByIntIsogeny W (psiFunctionField_ne_zero W h2)).divisorPullback (fun _ => rfl)
        (asPlaceDivisor W.toAffine D) := by
  let ψ := mulByIntIsogeny W (psiFunctionField_ne_zero W h2)
  let _ := ψ.fieldPullback.toAlgebra
  let p : FreeAbelianGroup A →+ FreeAbelianGroup A := Divisor.divisionPullback twice four z
  have h : (asPlaceDivisor W.toAffine).comp p =
      (ψ.divisorPullback (fun _ => rfl)).comp (asPlaceDivisor W.toAffine) := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change asPlaceDivisor W.toAffine (Divisor.divisionPullback twice four z
      (Divisor.point (2 • z) P)) = ψ.divisorPullback (fun _ => rfl)
        (asPlaceDivisor W.toAffine (FreeAbelianGroup.of P))
    rw [asPlaceDivisor_of]
    exact (asPlaceDivisor_divisionPullback_point W twice four z h2 P).trans
      (divisorPullback_mulByIntIsogeny_ofPoint W h2 P).symm
  exact DFunLike.congr_fun h D

/-- In the place-divisor model the pulled chart divisor is exactly the
divisor defining the Weil pairing. -/
theorem asPlaceDivisor_divisionPullback_chart (h2 : ((2 : ℤ) : K) ≠ 0) (T : A) :
    asPlaceDivisor W.toAffine (Divisor.divisionPullback twice four z
      (Divisor.point (2 • z) T - Divisor.point (2 • z) 0)) =
        weilPairingDivisor W (psiFunctionField_ne_zero W h2) T := by
  rw [map_sub]
  refine (map_sub (asPlaceDivisor W.toAffine)
    (Divisor.divisionPullback twice four z (Divisor.point (2 • z) T))
    (Divisor.divisionPullback twice four z (Divisor.point (2 • z) 0))).trans ?_
  refine (congrArg₂ (· - ·)
    (asPlaceDivisor_divisionPullback_point W twice four z h2 T)
    (asPlaceDivisor_divisionPullback_point W twice four z h2 0)).trans ?_
  rw [weilPairingDivisor_def,
    ← coe_pointEquivDegreeOnePlace_zero,
    divisorPullback_mulByIntIsogeny_ofPoint W h2 T,
    divisorPullback_mulByIntIsogeny_ofPoint W h2 .zero]

/-- A generator of the affine ideal of the chart primitive has the full
Weil-pairing divisor, including the coefficient at the origin. -/
theorem principal_eq_weilPairingDivisor_of_chartGenerator (h2 : ((2 : ℤ) : K) ≠ 0)
    (T : torsionTwo A) {f : W.toAffine.FunctionFieldˣ}
    (hf : (divisorIdeal W.toAffine (Divisor.divisionPullback twice four z
        (Divisor.point (2 • z) T.val - Divisor.point (2 • z) 0))).toMul =
          toPrincipalIdeal W.toAffine.CoordinateRing W.toAffine.FunctionField f) :
    TauCeti.Divisor.principal W.toAffine.isFunctionField f =
      weilPairingDivisor W (psiFunctionField_ne_zero W h2) T.val := by
  have hT : (2 : ℤ) • T.val = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    exact T.property
  obtain ⟨g, hg⟩ := exists_principal_eq_weilPairingDivisor W h2 hT
  have hg' := divisorIdeal_eq_toPrincipalIdeal_of_placeDivisor W.toAffine
    (hg.trans (asPlaceDivisor_divisionPullback_chart W twice four z h2 T.val).symm)
  let F := W.toAffine.FunctionField
  have hclass : (QuotientGroup.mk f : FunctionsModConstants W.toAffine) = QuotientGroup.mk g := by
    apply (principalIdealEquiv W.toAffine).injective
    apply Subtype.ext
    rw [principalIdealEquiv_mk, principalIdealEquiv_mk]
    exact hf.symm.trans hg'
  obtain ⟨c, hc⟩ := QuotientGroup.eq_iff_div_mem.mp hclass
  have hconstant : IsAlgebraic K ((f / g : Fˣ) : F) := by
    rw [← hc]
    exact isAlgebraic_algebraMap (c : K)
  have heq := TauCeti.Divisor.principal_eq_zero_of_isAlgebraic W.toAffine.isFunctionField hconstant
  rw [TauCeti.Divisor.principal_div, sub_eq_zero] at heq
  exact heq.trans hg

variable [NeZero (2 : K)] [IsAddKleinFour (torsionTwo W.toAffine.Point)]

/-- The angular translation law for any function representing the
homogeneous-space chart primitive. -/
theorem leading_translate_chartGenerator (Q : (W.toAffine⁄K).Point) (S T : torsionTwo A)
    {f : W.toAffine.FunctionFieldˣ}
    (hf : (divisorIdeal W.toAffine (Divisor.divisionPullback twice four z
        (Divisor.point (2 • z) T.val - Divisor.point (2 • z) 0))).toMul =
          toPrincipalIdeal W.toAffine.CoordinateRing W.toAffine.FunctionField f) :
    AngularComponent.functionLeading W.toAffine
        (EllipticFunction.translateFunction W (Q + Point.equivBaseChangeSelf _ S.val) f.val) =
      ((muTwoSign K (weilTwo (torsionTwo A) S T)).toMul : K) *
        AngularComponent.functionLeading W.toAffine
          (EllipticFunction.translateFunction W Q f.val) := by
  have h2 : ((2 : ℤ) : K) ≠ 0 := by exact_mod_cast (NeZero.ne (2 : K))
  exact EllipticFunction.leading_translate_divisionWeil W Q S T
    (principal_eq_weilPairingDivisor_of_chartGenerator W twice four z h2 T hf)

/-- The sign depends only on the Abel sum of the downstairs divisor.
A change by a downstairs principal divisor pulls back to a function
fixed by every two-torsion translation. -/
theorem translate_divisionPullback (D : Divisor.degreeZero (2 • z))
    (S T : torsionTwo A) (hT : Divisor.abelMap (2 • z) D = T.val)
    {f : W.toAffine.FunctionFieldˣ}
    (hf : (divisorIdeal W.toAffine (Divisor.divisionPullback twice four z D.val)).toMul =
      toPrincipalIdeal W.toAffine.CoordinateRing W.toAffine.FunctionField f) :
    EllipticFunction.translateFunction W (Point.equivBaseChangeSelf _ S.val) f.val =
      algebraMap K W.toAffine.FunctionField ((muTwoSign K (weilTwo (torsionTwo A) S T)).toMul : K) *
        f.val := by
  have h2 : ((2 : ℤ) : K) ≠ 0 := by exact_mod_cast (NeZero.ne (2 : K))
  let ψ := mulByIntIsogeny W (psiFunctionField_ne_zero W h2)
  let _ := ψ.fieldPullback.toAlgebra
  let u : Divisor.Divisors (2 • z) := Divisor.point (2 • z) T.val - Divisor.point (2 • z) 0
  let C := D.val - u
  have hC : Divisor.abelSum (2 • z) C = 0 := by
    change Divisor.abelSum (2 • z) (D.val - (Divisor.point (2 • z) T.val - Divisor.point (2 • z) 0)) = 0
    rw [map_sub, map_sub, Divisor.abelSum_point, Divisor.abelSum_point, sub_zero]
    exact sub_eq_zero.mpr hT
  have degC : Divisor.degree (2 • z) C = 0 := by
    change Divisor.degree (2 • z) (D.val - (Divisor.point (2 • z) T.val - Divisor.point (2 • z) 0)) = 0
    simp only [map_sub, Divisor.degree_point, sub_self, sub_zero]
    exact D.property
  obtain ⟨g, hg⟩ := (abelSum_eq_zero_iff W.toAffine C).mp hC
  have hdivG := principal_eq_asPlaceDivisor_of_ideal W.toAffine degC hg.symm
  let g' := Units.map ψ.fieldPullback.toMonoidHom g
  have hdivG' : TauCeti.Divisor.principal W.toAffine.isFunctionField g' =
      asPlaceDivisor W.toAffine (Divisor.divisionPullback twice four z C) := by
    rw [asPlaceDivisor_divisionPullback W twice four z h2 C, ← hdivG]
    exact (divisorPullback_principal ψ (fun _ => rfl) g).symm
  have hdivF := principal_eq_asPlaceDivisor_of_ideal W.toAffine
    (show Divisor.degree z (Divisor.divisionPullback twice four z D.val) = 0 by
      rw [Divisor.divisionPullback_degree, D.property, mul_zero]) hf
  have hdiv : TauCeti.Divisor.principal W.toAffine.isFunctionField (f / g') =
      weilPairingDivisor W (psiFunctionField_ne_zero W h2) T.val := by
    rw [TauCeti.Divisor.principal_div, hdivF, hdivG',
      ← asPlaceDivisor_divisionPullback_chart W twice four z h2]
    let p : Divisor.Divisors (2 • z) →+ TauCeti.Divisor K W.toAffine.FunctionField :=
      (asPlaceDivisor W.toAffine).comp (Divisor.divisionPullback twice four z)
    change p D.val - p (D.val - u) = p u
    rw [map_sub]
    abel
  have hker : Point.equivBaseChangeSelf W.toAffine S.val ∈ ψ.ker := by
    apply (mem_ker_mulByIntIsogeny_iff _ _).mpr
    rw [← map_zsmul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul,
      show (2 : ℕ) • S.val = 0 from S.property, map_zero]
  have hfixed : EllipticFunction.translateFunction W (Point.equivBaseChangeSelf _ S.val) g'.val =
      g'.val := by
    rw [EllipticFunction.translateFunction_eq_translation]
    exact (Isogeny.mem_ker_iff.mp hker) _ ⟨g.val, rfl⟩
  have h := EllipticFunction.translate_divisionWeil W S T hdiv
  rw [Units.val_div_eq_div_val, map_div₀, hfixed] at h
  exact (div_left_inj' g'.ne_zero).mp (h.trans (mul_div_assoc _ _ _).symm)

end
end Fpt.PoonenStoll.PrincipalDivisors

namespace Fpt.PoonenStoll.PrincipalDivisors
open Fpt.Kummer Fpt.MilneTate WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] [IsSepClosed K] [dec : DecidableEq K] [NeZero (2 : K)]
  (W : WeierstrassCurve K) [W.IsElliptic]
local notation "A" => W.toAffine.Point
variable {G : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace W.toAffine.Point] [IsTopologicalAddGroup W.toAffine.Point]
  [DistribMulAction G W.toAffine.Point] [IsAddKleinFour (torsionTwo W.toAffine.Point)]
  (twice : Function.Surjective (nsmulAddMonoidHom (α := W.toAffine.Point) 2))
  (four : Nat.card (torsionTwo W.toAffine.Point) = 4) (z : cocycles G W.toAffine.Point)

/-- The deck character for the point group with its chosen equality decision. -/
theorem translate_divisionPullback_of_decidableEq (D : Divisor.degreeZero (2 • z))
    (S T : torsionTwo A) (hT : Divisor.abelMap (2 • z) D = T.val)
    {f : W.toAffine.FunctionFieldˣ}
    (hf : (divisorIdeal W.toAffine (Divisor.divisionPullback twice four z D.val)).toMul =
      toPrincipalIdeal W.toAffine.CoordinateRing W.toAffine.FunctionField f) :
    EllipticFunction.translateFunction W (Point.equivBaseChangeSelf _ S.val) f.val =
      algebraMap K W.toAffine.FunctionField ((muTwoSign K (weilTwo (torsionTwo A) S T)).toMul : K) *
        f.val := by
  obtain rfl : dec = Classical.decEq K := Subsingleton.elim _ _
  exact translate_divisionPullback W twice four z D S T hT hf

end
end Fpt.PoonenStoll.PrincipalDivisors
