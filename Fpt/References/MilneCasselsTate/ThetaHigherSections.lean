import Fpt.References.MilneCasselsTate.ThetaMillerBoundary

/-! Normalized division functions at arbitrary level. For a point killed
by two, the level 2n section is the nth power of the actual vertical
section of the two-theta group. -/
namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.PoonenStoll Fpt.PoonenStoll.Divisor
open Fpt.PoonenStoll.PrincipalDivisors WeierstrassCurve
noncomputable section
set_option maxHeartbeats 850000
set_option quotPrecheck false
attribute [local instance] Classical.decEq

section Divisors
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : cocycles G A)

private theorem abel_chart (P : A) : abelMap z (chartLift z P) = P := by
  change abelSum z (point z P - point z 0) = P
  simp

private theorem chart_zero : chartLift z 0 = 0 := Subtype.ext (sub_self _)

/-- Its divisor is n([P]−[O])−([nP]−[O]). -/
def divisionDivisor (n : ℕ) (P : A) : (abelMap z).ker :=
  ⟨n • chartLift z P - chartLift z (n • P), by
    change abelMap z (_-_) = 0
    rw [map_sub,map_nsmul,abel_chart,abel_chart,sub_self]⟩

theorem divisionDivisor_mul (m n : ℕ) (P : A) :
    divisionDivisor z (m*n) P = m • divisionDivisor z n P + divisionDivisor z m (n • P) := by
  apply Subtype.ext
  change (m*n) • chartLift z P - chartLift z ((m*n) • P) =
    m • (n • chartLift z P - chartLift z (n • P)) +
      (m • chartLift z (n • P) - chartLift z (m • (n • P)))
  rw [nsmul_sub,mul_smul,mul_smul]
  abel

theorem divisionDivisor_origin (n : ℕ) : divisionDivisor z n 0 = 0 := by
  apply Subtype.ext
  change n • chartLift z 0 - chartLift z (n • 0) = 0
  rw [nsmul_zero,chart_zero,nsmul_zero,sub_zero]

theorem divisionDivisor_two (P : torsionTwo A) :
    divisionDivisor z 2 P.val = chord z P.val P.val := by
  apply Subtype.ext
  change 2 • chartLift z P.val - chartLift z (2 • P.val) = _
  rw [show 2 • P.val = 0 from P.property,chart_zero,sub_zero]
  have hp : P.val+P.val=0 := by
    simpa only [two_nsmul] using (show 2 • P.val=0 from P.property)
  apply Subtype.ext
  change 2 • (point z P.val-point z 0) = point z P.val+point z P.val-point z (P.val+P.val)-point z 0
  rw [hp,two_nsmul]
  abel

end Divisors

variable {K : Type} [Field K] (W : WeierstrassCurve K)
  {G : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace W.toAffine.Point] [IsTopologicalAddGroup W.toAffine.Point]
  [DistribMulAction G W.toAffine.Point] (z : cocycles G W.toAffine.Point)

def divisionSection (n : ℕ) (P : W.toAffine.Point) : W.toAffine.FunctionFieldˣ :=
  rigidify W.toAffine (functionOfPrincipalDivisor W.toAffine z (divisionDivisor z n P)).toMul

/-- Restriction of the normalized 2n-division section to the subgroup
E[2], as an exact equality of rational functions. -/
theorem divisionSection_even (n : ℕ) (P : torsionTwo W.toAffine.Point) :
    divisionSection W z (n*2) P.val = (sectionUnit W P.val)^n := by
  let j := (rigidify W.toAffine).toAdditive.comp (functionOfPrincipalDivisor W.toAffine z)
  have d : divisionDivisor z (n*2) P.val = n • chord z P.val P.val := by
    rw [divisionDivisor_mul,show 2 • P.val = 0 from P.property,divisionDivisor_origin,
      add_zero,divisionDivisor_two]
  have e := (congrArg j d).trans (j.map_nsmul n (chord z P.val P.val))
  exact (congrArg Additive.toMul e).trans <| congrArg (·^n)
    ((millerFunction_eq W.toAffine z P.val P.val).symm.trans (miller_diagonal W P))

section Short
open Fpt.CharThree Fpt.PoonenStoll.EllipticFunction
variable [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "E" => shortModel a b
local notation "U" => (shortModel a b).toAffine
variable [TopologicalSpace (shortModel a b).toAffine.Point]
  [IsTopologicalAddGroup (shortModel a b).toAffine.Point] [DistribMulAction G (shortModel a b).toAffine.Point]
  (v : cocycles G (shortModel a b).toAffine.Point)

/-- The actual scalar of the level 2n multiplication law on E[2] is
the nth power of the level-two factor. -/
theorem divisionSection_even_translation (ha : a ≠ 0) (n : ℕ) (P Q : torsionTwo (U).Point) :
    divisionSection E v (n*2) P.val *
      Units.map (translateFunction E P.val).toRingHom.toMonoidHom (divisionSection E v (n*2) Q.val) =
    (Units.map (algebraMap K (U).FunctionField).toMonoidHom (factorUnit ha P.val Q.val))^n *
      divisionSection E v (n*2) (P+Q).val := by
  have h : sectionUnit E P.val *
      Units.map (translateFunction E P.val).toRingHom.toMonoidHom (sectionUnit E Q.val) =
      Units.map (algebraMap K (U).FunctionField).toMonoidHom (factorUnit ha P.val Q.val) * sectionUnit E (P+Q).val :=
    Units.ext (section_mul_translation P Q)
  rw [divisionSection_even E v n P,divisionSection_even E v n Q,divisionSection_even E v n (P+Q),map_pow,
    ← mul_pow,← mul_pow,h]

end Short

end
end Fpt.MilneCasselsTate.Theta
