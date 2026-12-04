import Fpt.References.MilneConstant.TateBoundedEffectivity
import Fpt.References.MilneConstant.TateCoherentVanishing
import Fpt.References.MilneConstant.TateFiniteTraceSplit

/-! Uniform effectivity for symmetric ample modules in characteristic three. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules

universe u

/-- Positive powers of a symmetric ample module on a characteristic-three abelian variety
have vanishing higher coherent cohomology. Use multiplication by integers congruent to one
modulo three, so the coherent trace degree is a unit. -/
theorem subsingleton_H_symmetric_ample_tensorPow_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) :
    ∀ n : ℕ, 0 < n → ∀ q : ℕ, 0 < q → Subsingleton ((L.tensorPow n).H q) := by
  apply subsingleton_H_tensorPow_of_unbounded_unit_retract A L hL hsymm
  intro r
  let m := 3 * r + 1
  have hm : 0 < m := by dsimp [m]; omega
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  let d := m ^ (2 * IsAbelianVariety.dim A)
  have : (𝟙 A ^ m).left.IsFiniteLocallyFreeOfDegree d := isFiniteLocallyFreeOfDegree_npow_id m hm
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hm₁ : (m : k) = 1 := by
    simp [m, Nat.cast_add, Nat.cast_mul, h3]
  have hd₁ : (d : k) = 1 := by simp [d, hm₁]
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have hd : (d : Γ(A.left, ⊤)) = 1 := by
    simpa only [map_natCast, map_one] using congrArg (globalSectionsRingHom k (X := A.left)) hd₁
  exact exists_coherent_unit_retract_of_degree_unit (𝟙 A ^ m).left d (hd.symm ▸ isUnit_one)

/-- A symmetric ample module on an abelian variety in characteristic three has a nonzero
section in an exponent between one and one more than the dimension. -/
theorem exists_symmetric_ample_effective_pow_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ IsAbelianVariety.dim A + 1 ∧
      ∃ s : 𝟙_ A.left.Modules ⟶ L.tensorPow n, s ≠ 0 := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : Nonempty A.left := ⟨η[A].left.base (IsLocalRing.closedPoint k)⟩
  exact exists_pos_tensorPow_section_of_higher_vanishing L hL
    (subsingleton_H_symmetric_ample_tensorPow_char_three A L hL hsymm)

end Fpt.MilneConstant
