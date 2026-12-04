import Fpt.Section03.CharThree.QuarticPairFrobenius

/-! Native continuous Galois-cohomology representatives in the cubic
splitting field. Principal cocycles correspond exactly to the zero
two-torsion cohomology class. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer Fpt.JointImage
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [CharP F 3] {a t : F} (ha : a≠0) (ht : t≠0)
local notation "S" => SeparableClosure F
local notation "G" => Gal(S/F)
local notation "V" => GeometricTwoTorsion a t S
local notation "U" => GeometricTwoTorsion a t (Polynomial.SplittingField (cubicResolvent a))
local notation "W" => shortModel (t^2*a) (t^3*a)

def cubicCocycle (z : cocycles G V) : G → U := fun g => (cubicTorsionEquiv ha ht).symm (z.val g)

theorem cubicCocycle_crossed (z : cocycles G V) : Crossed (cubicRestriction a ha) (cubicCocycle ha ht z) := by
  let e := cubicTorsionEquiv ha ht
  intro g h
  apply e.injective
  change e (e.symm (z.val (g*h)))=e (e.symm (z.val g)+(cubicRestriction a ha g) • e.symm (z.val h))
  rw [e.apply_symm_apply,map_add,e.apply_symm_apply,cubicTorsionEquiv_equivariant,e.apply_symm_apply,z.property.2]

theorem cubicCocycle_zero_open (z : cocycles G V) :
    IsOpen {g | cubicCocycle ha ht z g=0} := by
  have eq : {g | cubicCocycle ha ht z g=0} = z.val ⁻¹' {0} := by
    ext g
    change (cubicTorsionEquiv ha ht).symm (z.val g)=0 ↔ z.val g=0
    exact (cubicTorsionEquiv ha ht).symm.map_eq_zero_iff
  rw [eq]
  exact z.property.1.isOpen_preimage _ (isOpen_discrete _)

theorem cubicCocycle_principal (z : cocycles G V) :
    Principal (cubicRestriction a ha) (cubicCocycle ha ht z) ↔
      QuotientAddGroup.mk' (coboundary G V).range z=0 := by
  let e := cubicTorsionEquiv ha ht
  rw [show (QuotientAddGroup.mk' (coboundary G V).range z=0) ↔ z∈(coboundary G V).range from
    QuotientAddGroup.eq_zero_iff z]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨e u,Subtype.ext (funext fun g => ?_)⟩
    have h := congrArg e (hu g)
    change g • e u-e u=z.val g
    simpa only [cubicCocycle,e,AddEquiv.apply_symm_apply,map_sub,cubicTorsionEquiv_equivariant] using h.symm
  · rintro ⟨u,hu⟩
    refine ⟨e.symm u,fun g => ?_⟩
    apply e.injective
    change e (e.symm (z.val g))=e (cubicRestriction a ha g • e.symm u-e.symm u)
    rw [e.apply_symm_apply,map_sub,cubicTorsionEquiv_equivariant,e.apply_symm_apply]
    exact (congrArg (fun c : cocycles G V => c.val g) hu).symm

/-- Choosing representatives of the marked class and an independent
class produces all three nonprincipality hypotheses of the joint
affine-image calculation. -/
theorem cubic_independent_representatives (x y : HOneTwo (geometricCoboundary W))
    (hx : x≠0) (hy : y≠0) (hne : x≠y) :
    ∃ z w : cocycles G V,
      QuotientAddGroup.mk' (coboundary G V).range z=hOneTwoEquivContinuous G (Points W S) x ∧
      QuotientAddGroup.mk' (coboundary G V).range w=hOneTwoEquivContinuous G (Points W S) y ∧
      ¬Principal (cubicRestriction a ha) (cubicCocycle ha ht z) ∧
      ¬Principal (cubicRestriction a ha) (cubicCocycle ha ht w) ∧
      ¬Principal (cubicRestriction a ha) (fun g => cubicCocycle ha ht z g-cubicCocycle ha ht w g) := by
  let e := hOneTwoEquivContinuous G (Points W S)

  obtain ⟨z,hz⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range (e x)
  obtain ⟨w,hw⟩ := QuotientAddGroup.mk'_surjective (coboundary G V).range (e y)
  refine ⟨z,w,hz,hw,?_,?_,?_⟩
  · exact fun h => hx (e.map_eq_zero_iff.mp (hz ▸ (cubicCocycle_principal ha ht z).mp h))
  · exact fun h => hy (e.map_eq_zero_iff.mp (hw ▸ (cubicCocycle_principal ha ht w).mp h))
  · intro h
    have hp : Principal (cubicRestriction a ha) (cubicCocycle ha ht (z-w)) := by
      obtain ⟨u,hu⟩ := h
      refine ⟨u,fun g => ?_⟩
      change (cubicTorsionEquiv ha ht).symm (z.val g-w.val g)=_
      rw [map_sub]
      exact hu g
    have hz' := (cubicCocycle_principal ha ht (z-w)).mp hp
    rw [map_sub,hz,hw] at hz'
    exact hne (e.injective (sub_eq_zero.mp hz'))

end
end Fpt.CharThree
