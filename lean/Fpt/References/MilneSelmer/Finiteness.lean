import Fpt.References.MilneSelmer.GlobalRoot
import Fpt.References.MilneSelmer.RootValuations

/-! Finiteness of the actual two-Selmer group of the short elliptic
curve over a rational function field in characteristic three. -/
namespace Fpt.MilneSelmer
noncomputable section
open Fpt.CharThree Fpt.MilneLocalEuler Fpt.CompletedPlace IsDedekindDomain Polynomial
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k
local notation "Sg" => SeparableClosure F

private local instance polyAlgebra (L : IntermediateField F Sg) : Algebra k[X] L :=
  ((algebraMap F L).comp (algebraMap k[X] F)).toAlgebra
private local instance polyTower (L : IntermediateField F Sg) : IsScalarTower k[X] F L :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem finite_bad_above (L : IntermediateField F Sg) [FiniteDimensional F L]
    (B : Set (FinitePlace k)) (h : B.Finite) :
    (HeightOneSpectrum.under k[X] ⁻¹' B :
      Set (HeightOneSpectrum (FunctionField.ringOfIntegers k L))).Finite := by
  let O := FunctionField.ringOfIntegers k L
  let : FaithfulSMul k[X] O := (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
    intro r s eqn
    apply (IsFractionRing.injective k[X] F)
    apply (algebraMap F L).injective
    exact congrArg (fun z : O => (z : L)) eqn)
  exact finite_primes_above B h

/-- Every Selmer class yields, in each point-stabilizer field, a square
class whose order is even at every prime above a good place. The finite
class group and finitely generated affine units bound all three sets. -/
theorem finite_global_selmer (a b : F) (ha : a ≠ 0) : Finite (selmerGroup a b ha) := by
  let W := shortModel a b
  let : W.IsElliptic := shortModel_elliptic ha
  let : NeZero (2:Sg) := ⟨fun h => by have := (CharP.cast_eq_zero_iff Sg 3 2).mp h; omega⟩
  let X := NonzeroPoints (GeometricTwo W)
  let : Finite X := Nat.finite_of_card_ne_zero ((three_geometric_nonzero W) ▸ (by decide : (3:ℕ) ≠ 0))
  let L (x : X) := rootField W x
  let : ∀ x : X, FiniteDimensional F (L x) := fun x => Shapiro.finite_fixedField _
    (stabilizer_isOpen _ x)
  let B (x : X) : Set (HeightOneSpectrum (FunctionField.ringOfIntegers k (L x))) :=
    HeightOneSpectrum.under k[X] ⁻¹' badPlaces a b
  let : ∀ x : X, Finite (evenOutside (L x) (B x)) := fun x =>
    finite_affine_evenOutside k (L x) (B x) (finite_bad_above (L x) _ (finite_badPlaces a b))
  have bounded (c : selmerGroup a b ha) (x : X) : globalRootClasses ha c x ∈ evenOutside (L x) (B x) := by
    obtain ⟨u,hu⟩ := QuotientGroup.mk_surjective (globalRootClasses ha c x)
    obtain ⟨t,ht,hfix⟩ := exists_unramified_root ha c x u hu
    rw [← hu]
    exact evenOutside_of_inertia_fixes_conjugates (L x) (badPlaces a b) u t ht
      hfix
  let f (c : selmerGroup a b ha) (x : X) : evenOutside (L x) (B x) := ⟨_,bounded c x⟩
  exact Finite.of_injective f (fun _ _ h => globalRootClasses_injective ha
    (funext fun x => congrArg Subtype.val (congrFun h x)))

end
end Fpt.MilneSelmer
