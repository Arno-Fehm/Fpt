import Fpt.References.MilneSelmer.StabilizerCharacters
import Fpt.References.MilneLocalEuler.ShapiroSquareClasses
import Fpt.References.MilneLocalEuler.EllipticFixed
import Fpt.Section03.CharThree.ArithmeticCohomology

/-! Embed elliptic H¹ into the square classes of the fields of definition
of individual nonzero two-torsion points. The stabilizer's action on a
square root reads off the corresponding character. -/

namespace Fpt.MilneSelmer
noncomputable section
open Fpt.Kummer Fpt.CharThree Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.EllipticGalois MulAction
attribute [local instance] Classical.decEq

section Characters
variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
  [IsSepClosed S] [NeZero (2:S)]

private theorem squareClassCharacter_mk (a : Kˣ) :
    squareClassCharacterEquiv (S := S) (QuotientGroup.mk a) = quadraticCharacterMap (S:=S) a := by
  simp only [squareClassCharacterEquiv,MulEquiv.trans_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- If a square class belongs to a stabilizer character, every element of
its character kernel fixes either choice of square root. -/
theorem stabilizer_fixes_square_root (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K)))
    (χ : Character H) (a : (IntermediateField.fixedField H)ˣ)
    (ha : QuotientGroup.mk a = openSubgroupSquareClassEquiv H ho χ)
    (t : S) (ht : t^2 = algebraMap (IntermediateField.fixedField H) S (a : IntermediateField.fixedField H))
    (g : H) (hχ : χ.toMul g = 1) : g.val t = t := by
  let e := openSubgroupGaloisEquiv H ho
  let q := squareClassCharacterEquiv (K:=IntermediateField.fixedField H) (S:=S)
  have hm : q (QuotientGroup.mk a) = quadraticCharacterMap (S:=S) a :=
    squareClassCharacter_mk a
  change QuotientGroup.mk a = q.symm (characterCongr e χ).toMul at ha
  have hc := (q.eq_symm_apply.mp ha)
  have hσ : quadraticCharacterMap (S:=S) a (e g) = 1 := by
    rw [← hm,hc]
    change χ.toMul (e.symm (e g)) = 1
    rw [e.symm_apply_apply,hχ]
  have h := quadraticCharacterMap_on_root a t ht (e g)
  rw [hσ,map_one,Units.val_one,one_mul] at h
  exact (openSubgroupGaloisEquiv_apply H ho g t).symm.trans h
end Characters

section Elliptic
variable {K : Type} [Field K] [CharP K 3] (W : WeierstrassCurve K)
local notation "G" => Gal(SeparableClosure K/K)

/-- The field of definition of one nonidentity geometric two-torsion point. -/
abbrev rootField (x : NonzeroPoints (GeometricTwo W)) : IntermediateField K (SeparableClosure K) :=
  IntermediateField.fixedField (stabilizer G x)

private local instance : NeZero (2 : SeparableClosure K) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure K) 3 2).mp h; omega⟩

variable [W.IsElliptic]
private local instance : Finite (NonzeroPoints (GeometricTwo W)) :=
  Nat.finite_of_card_ne_zero ((three_geometric_nonzero W) ▸ (by decide : (3:ℕ) ≠ 0))
private local instance : Fintype (NonzeroPoints (GeometricTwo W)) := Fintype.ofFinite _

def ellipticRootClasses (c : HOneTwo (geometricCoboundary W)) (x : NonzeroPoints (GeometricTwo W)) :
    squareClasses (rootField W x) :=
  openSubgroupSquareClassEquiv _ (stabilizer_isOpen G x)
    (stabilizerCharacters (three_geometric_nonzero W)
      ((hOneTwoEquivContinuous G (Points W (SeparableClosure K))) c) x)

theorem ellipticRootClasses_injective : Function.Injective (ellipticRootClasses W) := by
  intro c d h
  apply (hOneTwoEquivContinuous G (Points W (SeparableClosure K))).injective
  apply stabilizerCharacters_injective (three_geometric_nonzero W)
  funext x
  exact (openSubgroupSquareClassEquiv _ (stabilizer_isOpen G x)).injective (congrFun h x)

theorem elliptic_root_fixed_of_zero (z : cocycles G (GeometricTwo W))
    (c : HOneTwo (geometricCoboundary W))
    (hc : hOneTwoEquivContinuous G (Points W (SeparableClosure K)) c = QuotientAddGroup.mk' _ z)
    (x : NonzeroPoints (GeometricTwo W)) (a : (rootField W x)ˣ)
    (ha : QuotientGroup.mk a = ellipticRootClasses W c x)
    (t : SeparableClosure K) (ht : t^2 = (a.val : SeparableClosure K)) (g : stabilizer G x)
    (hz : z.val g.val = 0) : g.val t = t := by
  apply stabilizer_fixes_square_root _ (stabilizer_isOpen G x) _ a ha t ht g
  rw [hc]
  exact stabilizerCharacters_eq_one _ z x g hz
end Elliptic

end
end Fpt.MilneSelmer
