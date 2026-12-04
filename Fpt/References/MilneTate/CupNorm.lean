import Fpt.References.MilneTate.CupProjection
import Fpt.References.MilneTate.TransferNormOrbits
import Fpt.References.MilneLocalEuler.ShapiroSquareClasses
import Fpt.References.MilneTate.WeilTwoSigns

/-! The transfer on quadratic stabilizer characters is the norm on
square classes. The product of conjugates of a square root gives
an explicit square root of the norm. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro MulAction
noncomputable section
variable {K S X : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S] [IsSepClosed S]
  [NeZero (2:S)] [MulAction Gal(S/K) X] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul Gal(S/K) X] [IsPretransitive Gal(S/K) X] [Fintype X] (r : X)
local notation "G" => Gal(S/K)
local notation "H" => stabilizer G r
local notation "L" => IntermediateField.fixedField H

def stabilizerUnitCharacter (a : Lˣ) : Character H :=
  (characterCongr (openSubgroupGaloisEquiv H (stabilizer_isOpen G r))).symm
    (Additive.ofMul (quadraticCharacterMap (S:=S) a))

private theorem stabilizerUnitCharacter_root (a : Lˣ) (y : S) (hy : y^2 = (a.val:S)) (g : H) :
    g.val y = (signUnit S ((stabilizerUnitCharacter r a).toMul g) : S) * y := by
  let e := openSubgroupGaloisEquiv H (stabilizer_isOpen G r)
  exact (openSubgroupGaloisEquiv_apply H (stabilizer_isOpen G r) g y).symm.trans
    (quadraticCharacterMap_on_root a y hy (e g))

theorem transferCharacter_norm (a : Lˣ) :
    transferCharacter r (stabilizerUnitCharacter r a) =
      Additive.ofMul (quadraticCharacterMap (S:=S) (Units.map (Algebra.norm K) a)) := by
  classical
  let ψ := stabilizerUnitCharacter r a
  obtain ⟨t,ht,edges⟩ := exists_transversal («G»:=Gal(S/K)) r
  obtain ⟨y,hy⟩ := IsSepClosed.exists_pow_nat_eq (a.val:S) 2
  let Y := ∏ x, t x y
  have root : Y^2 = algebraMap K S (Algebra.norm K a.val) := by
    rw [norm_eq_prod_orbit r t ht]
    change (∏ x, t x y)^2 = _
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun x _ => by rw [← map_pow,hy])
  have yne : y ≠ 0 := by
    intro hn
    have eqn : (a.val : S) = 0 := by simpa [hn] using hy.symm
    exact a.ne_zero (Subtype.ext eqn)
  have nonzero : Y ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => (map_ne_zero (t x)).mpr yne)
  apply ContinuousMonoidHom.ext
  intro g
  have single (x : X) : g (t (g⁻¹ • x) y) =
      (signUnit S (ψ.toMul (transfer r g x)) : S) * t x y := by
    change (g*t (g⁻¹ • x)) y = _
    rw [edges]
    change t x ((transfer r g x).val y) = _
    rw [stabilizerUnitCharacter_root r a y hy, map_mul]
    exact congrArg (fun z : S => z * t x y) (signUnit_map (t x).toRingHom _)
  have he : g Y = (∏ x, (signUnit S (ψ.toMul (transfer r g x)) : S)) * Y := by
    change g (∏ x, t x y) = _
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm g⁻¹) (fun x => g (t x y))]
    simp only [MulAction.toPerm_apply, single, Finset.prod_mul_distrib,Y]
  have hψ : (transferCharacter r ψ).toMul g = ∏ x, ψ.toMul (transfer r g x) := rfl
  have hsign : (signUnit S ((transferCharacter r ψ).toMul g) : S) =
      (signUnit S (quadraticCharacterMap (S:=S) (Units.map (Algebra.norm K) a) g) : S) := by
    apply mul_right_cancel₀ nonzero
    rw [← quadraticCharacterMap_on_root (Units.map (Algebra.norm K) a) Y root g, he,hψ,map_prod]
    simp
  exact (signToRoots_bijective S).1 (Subtype.ext (Units.ext hsign))

end
end Fpt.MilneTate
