import Fpt.References.FermatsLastTheorem.AddReduction

/-! The good reduction map on the group of actual Weierstrass points. -/
namespace Fpt.EllipticReduction
noncomputable section

open WeierstrassCurve IsLocalRing
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Reduction modulo the maximal ideal as an additive homomorphism.
Additivity uses the good-reduction theorem of the FLT formalization. -/
def reductionHom [DecidableEq K] [DecidableEq (ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] :
    W.toAffine.Point →+ (W.reduction R).toAffine.Point where
  toFun := WeierstrassCurve.reducePoint_alt R W
  map_zero' := rfl
  map_add' := WeierstrassCurve.reducePoint_add R W

theorem reductionHom_apply [DecidableEq K] [DecidableEq (ResidueField R)]
    (W : WeierstrassCurve K) [W.HasGoodReduction R] (P : W.toAffine.Point) :
    reductionHom R W P=WeierstrassCurve.reducePoint_alt R W P := rfl

end
end Fpt.EllipticReduction
