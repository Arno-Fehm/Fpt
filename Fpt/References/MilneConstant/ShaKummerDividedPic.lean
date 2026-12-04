import Fpt.References.MilneConstant.ShaExtDivisorFunctions

/-! The Picard class of a geometric Kummer function is the line bundle of its
divided divisor. The resulting formula commutes with the transition in the tower. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme DivisorClasses
universe u
variable {κ : Type u} [Field κ] [IsAlgClosed κ] (C : Scheme.{u}) [C.Over (Spec (.of κ))]
  [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
  [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]

/-- In the geometric Picard isomorphism, the class of `f` is exactly
`𝒪(div(f)/m)`. In particular the choice of isomorphism in the Picard theorem
is characterized on these representatives. -/
theorem geometricKummerPic_divisor (m : ℕ) (hm : (m:κ) ≠ 0)
    (f : divisibleDivisor C.div m) (D : C.Divisor) (hd : m • D = C.div f.1) :
    ((geometricUnramifiedPowersEquivPic C m hm) (QuotientAddGroup.mk' _ f)).1 = Divisor.toPic κ C D := by
  let e := (Scheme.exists_divisorClassGroup_addEquiv_pic (k:=κ) (C:=C)).choose
  have hn : m ≠ 0 := fun h => hm (by simp [h])
  let inj := nsmul_right_injective (M:=C.Divisor) hn
  have divided_eq : divided C.div m inj f = D := inj ((multiple_divided C.div m inj f).trans hd.symm)
  change e (QuotientAddGroup.mk (divided C.div m inj f)) = _
  rw [divided_eq]
  exact (Scheme.exists_divisorClassGroup_addEquiv_pic (k:=κ) (C:=C)).choose_spec D

/-- Passing the same function from level `md` to level `m` multiplies its
geometric Picard class by `d`. -/
theorem geometricKummerPic_transition (m d : ℕ) (hm : (m:κ) ≠ 0) (hmd : ((m*d:ℕ):κ) ≠ 0)
    (f : divisibleDivisor C.div (m*d)) (g : divisibleDivisor C.div m) (same : f.1 = g.1) :
    d • ((geometricUnramifiedPowersEquivPic C (m*d) hmd) (QuotientAddGroup.mk' _ f)).1 =
      ((geometricUnramifiedPowersEquivPic C m hm) (QuotientAddGroup.mk' _ g)).1 := by
  obtain ⟨D,hd⟩ := (mem_divisibleDivisor C.div (m*d) f.1).1 f.2
  have hD : m • (d • D) = C.div g.1 := (mul_smul m d D).symm.trans (hd.trans (congrArg C.div same))
  rw [geometricKummerPic_divisor C (m*d) hmd f D hd, geometricKummerPic_divisor C m hm g (d • D) hD,
    map_nsmul]

end
end Fpt.MilneConstant.ShaExt
