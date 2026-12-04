import Fpt.References.MilneConstant.ShaGeometricPointCharacter

/-! Additivity of the geometric Kummer character, including its
vanishing on subgroups divisible by two. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
variable (k : Type) {D : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)]
local notation "A" => GeometricPoints (constantModel D)
local notation "H" => geometricSubgroup k (E:=D)

def geometricPointCharacterHom : fixedGeometricPoints k (D:=D) →+ (H → tateModule 2 A) where
  toFun := geometricPointCharacter k
  map_zero' := by
    funext h
    apply Subtype.ext
    funext n
    rw [geometricPointCharacter_at k 0 h n 0 (smul_zero _), smul_zero, sub_zero]
    rfl
  map_add' p q := by
    funext h
    apply Subtype.ext
    funext n
    obtain ⟨a,ha⟩ := exists_geometricPoint_division p.val n
    obtain ⟨b,hb⟩ := exists_geometricPoint_division q.val n
    change (geometricPointCharacter k (p+q) h).val n =
      (geometricPointCharacter k p h).val n + (geometricPointCharacter k q h).val n
    rw [geometricPointCharacter_at k (p+q) h n (a+b) (by rw [smul_add, ha, hb]; rfl),
      geometricPointCharacter_at k p h n a ha, geometricPointCharacter_at k q h n b hb, smul_add]
    abel

theorem geometricPointCharacterHom_zero_of_divisible {J : Type*} [AddCommGroup J]
    (f : J →+ fixedGeometricPoints k (D:=D)) (p : J)
    (div : ∀ n : ℕ, ∃ b : J, (2:ℤ)^n • b = p) :
    geometricPointCharacterHom k (f p) = 0 := by
  funext h
  apply Subtype.ext
  funext n
  obtain ⟨b,hb⟩ := div n
  have mult : (2:ℤ)^n • (f b).val = (f p).val := congrArg Subtype.val ((map_zsmul f _ _).symm.trans (congrArg f hb))
  change (geometricPointCharacter k (f p) h).val n = 0
  rw [geometricPointCharacter_at k _ h n (f b).val mult, (f b).property h, sub_self]

end
end Fpt.MilneConstant.ShaTate
