import Fpt.References.PoonenStoll.OriginVerticalReduction
import Fpt.References.PoonenStoll.OriginClassTranslation
import Fpt.References.PoonenStoll.DivisorFunctions
import Fpt.Section03.CharThree.GeometricPoints

/-! Reduction of the characteristic-three translation theorem to its
three affine coordinate computations. -/
namespace Fpt.PoonenStoll.EllipticFunction
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Divisor PrincipalDivisors
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "V" => WeierstrassCurve.toAffine (shortModel a b)

def VerticalCompatible {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (V).Point] [IsTopologicalAddGroup (V).Point] [DistribMulAction G (V).Point]
    (z : cocycles G (V).Point) (T P : (V).Point) : Prop :=
  functionOfPrincipalDivisor V z (pullbackPrincipal z T (verticalDivisor z P)) =
    translateClasses W T (functionOfPrincipalDivisor V z (verticalDivisor z P))

theorem short_translation_of_affine_cases {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace (V).Point] [IsTopologicalAddGroup (V).Point] [DistribMulAction G (V).Point]
    (z : cocycles G (V).Point) [IsSepClosed K] (ha : a ≠ 0)
    (sec : ∀ {r s p q} (ht : (V).Nonsingular r s) (hp : (V).Nonsingular p q),
      p ≠ r → VerticalCompatible z (.some r s ht) (.some p q hp))
    (tan : ∀ {r s} (ht : (V).Nonsingular r s), s ≠ 0 →
      VerticalCompatible z (.some r s ht) (.some r s ht))
    (two : ∀ {r} (ht : (V).Nonsingular r 0), VerticalCompatible z (.some r 0 ht) (.some r 0 ht))
    (T : (V).Point) (D : (abelMap z).ker) :
    functionOfPrincipalDivisor V z (pullbackPrincipal z T D) =
      translateClasses W T (functionOfPrincipalDivisor V z D) := by
  let t : (V).Point → Additive (FunctionsModConstants V) →+ Additive (FunctionsModConstants V) :=
    fun P => translateClasses W P
  have comp (P Q : (V).Point) : t (P + Q) = (t P).comp (t Q) := by
    have cmp : (P + Q : (V).Point) = (P : ((W).toAffine⁄K).Point) + (Q : ((W).toAffine⁄K).Point) := by
      cases P <;> cases Q <;> rfl
    exact (congrArg (fun X : (V).Point => t X) cmp).trans (translateClasses_add W P Q)
  refine translation_equivariant_of_vertical z (B := Additive (FunctionsModConstants V))
    (functionOfPrincipalDivisor V z) t comp ?_ ?_ T D
  · intro X
    obtain ⟨S,h⟩ := double_surjective a b ha X
    exact ⟨S, (two_nsmul S).symm.trans h⟩
  · rintro (_ | ⟨r,s,ht⟩) P
    · have hpb : pullbackPrincipal z 0 (verticalDivisor z P) = verticalDivisor z P := by
        have h : (pullbackTranslation z 0).toAddMonoidHom = AddMonoidHom.id _ :=
          FreeAbelianGroup.lift_ext _ _ fun Q => congrArg (point z) (sub_zero Q)
        exact Subtype.ext (Subtype.ext (DFunLike.congr_fun h _))
      rw [← Point.zero_def, hpb]
      let c := functionOfPrincipalDivisor V z (verticalDivisor z P)
      obtain ⟨f, hf⟩ := QuotientGroup.mk'_surjective (Units.map (algebraMap K F).toMonoidHom).range c.toMul
      change c = translateClasses W 0 c
      rw [show c = Additive.ofMul (QuotientGroup.mk f) from congrArg Additive.ofMul hf.symm]
      exact congrArg (fun u : Fˣ => Additive.ofMul (QuotientGroup.mk u : FunctionsModConstants V))
        (Units.ext (DFunLike.congr_fun (translateFunction_zero W) f.val).symm)
    · cases P with
      | zero =>
        have h0 : verticalDivisor z 0 = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          change point z 0 + point z (-0) - point z (0 + -0) - point z 0 = 0
          simp
        rw [← Point.zero_def, h0, map_zero, map_zero, map_zero]
      | some p q hp =>
        by_cases dx : p = r
        · subst p
          have hself : VerticalCompatible z (.some r s ht) (.some r s ht) := by
            by_cases hs : s = 0
            · subst s; exact two ht
            · exact tan ht hs
          have he : Point.some r q hp = Point.some r s ht ∨ Point.some r q hp = -Point.some r s ht :=
            Point.eq_or_eq_neg_of_xRep_eq_xRep rfl
          rcases he with he | he
          · rw [he]; exact hself
          · have hv (P : (V).Point) : verticalDivisor z (-P) = verticalDivisor z P := by
              apply Subtype.ext
              apply Subtype.ext
              change point z (-P) + point z (- -P) - point z (-P + - -P) - point z 0 =
                point z P + point z (-P) - point z (P + -P) - point z 0
              simp only [neg_neg, neg_add_cancel, add_neg_cancel]
              rw [add_comm]
            rw [he, hv]; exact hself
        · exact sec ht hp dx

end
end Fpt.PoonenStoll.EllipticFunction
