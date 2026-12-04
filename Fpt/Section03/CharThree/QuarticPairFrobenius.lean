import Fpt.Section03.CharThree.QuarticPairSigns
import Fpt.Section03.CharThree.CubicTorsionDescent
import Fpt.Section03.General.MultiquadraticField
import Fpt.Section03.General.PrescribedFrobenius

/-! A simultaneously prescribed absolute Galois element for the two
concrete resolvents, the two cocycles and the auxiliary multiquadratic field. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.Multiquadratic Fpt.JointImage Fpt.CompletedPlace
attribute [local instance] Classical.decEq
variable {F : Type} [Field F] [CharP F 3]

private theorem finite_of_labels {G V : Type*} [Group G] [AddCommGroup V] [DistribMulAction G V]
    (action : ThreePointAction G V) : Finite V := by
  let : Finite {q : V // q≠0} := Finite.of_equiv (Fin 3) action.labels.symm
  exact Finite.of_equiv _ (Equiv.optionSubtypeNe (0:V))

/-- For two independent cohomology representatives, the marked cocycle
vanishes at the selected Galois element, the other has nonzero coinvariant
class, the second curve has no fixed two-torsion, and every auxiliary radical
is fixed. -/
theorem SeparatedCubicParameters.prescribed {a b t s : F} {v w : Valuation F Γ}
    (D : SeparatedCubicParameters a b v w) (ht : t≠0) (hs : s≠0)
    (l : List (F×SeparableClosure F))
    (rad : ∀z∈l, v z.1=1 ∧ w z.1=1 ∧ z.2^2=algebraMap F (SeparableClosure F) z.1)
    (i j : Gal(SeparableClosure F/F) → GeometricTwoTorsion a t (cubicResolvent a).SplittingField)
    (ic : Crossed (cubicRestriction a D.first_ne) i) (jc : Crossed (cubicRestriction a D.first_ne) j)
    (inz : ¬Principal (cubicRestriction a D.first_ne) i)
    (jnz : ¬Principal (cubicRestriction a D.first_ne) j)
    (ij : ¬Principal (cubicRestriction a D.first_ne) (fun g => i g-j g)) :
    let V := GeometricTwoTorsion a t (cubicResolvent a).SplittingField
    let W := GeometricTwoTorsion b s (cubicResolvent b).SplittingField
    let ρ := cubicRestriction a D.first_ne
    let π := cubicRestriction b D.second_ne
    ∃ g : Gal(SeparableClosure F/F), i g=0 ∧ j g∉(ThreePointAction.difference (V:=V) (ρ g)).range ∧
      Nat.card (V ⧸ (ThreePointAction.difference (V:=V) (ρ g)).range)=2 ∧
      (∀ z : W, π g • z=z → z=0) ∧ Function.Surjective (fun z : W => π g • z-z) ∧
      restriction l (fun z hz => (rad z hz).2.2) g=1 := by
  let V := GeometricTwoTorsion a t (cubicResolvent a).SplittingField
  let W := GeometricTwoTorsion b s (cubicResolvent b).SplittingField
  let E := threePointAction D.first_ne ht D.first_full
  let J := threePointAction D.second_ne hs D.second_full
  let ρ := cubicRestriction a D.first_ne
  let π := cubicRestriction b D.second_ne
  let sqrtProof := fun z hz => (rad z hz).2.2
  let : Finite V := finite_of_labels E
  let : Finite W := finite_of_labels J
  let := galoisCommGroup l sqrtProof
  obtain ⟨τ,hτ,σ,hσ,p₁,q₁,p₂,q₂⟩ := D.mixedSigns ht hs l rad
  exact prescribed_in_compositum E J ρ π (restriction l sqrtProof)
    (cubicRestriction_surjective D.first_ne) (cubicRestriction_surjective D.second_ne)
    (restriction_surjective l sqrtProof) (fun z => Subtype.ext z.property)
    i j ic jc inz jnz ij τ σ ((restriction_eq_one l sqrtProof τ).mpr hτ)
    ((restriction_eq_one l sqrtProof σ).mpr hσ) p₁ q₁ p₂ q₂

end
end Fpt.CharThree
