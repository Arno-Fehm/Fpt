/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
import Fpt.References.MilneConstant.ShaKummerDividedPic
import WeilConjectures.AlgebraicGeometry.Morphisms.FiberDegree

/-! The finite-map divisor constructions of
`WeilConjectures.AlgebraicGeometry.Curve.DivisorPullback` used here, with
distinct names so that Nyll's dense-map function-field API can be imported. -/
namespace AlgebraicGeometry.Scheme
open CategoryTheory Limits IsLocalRing
universe u
variable {X Y : Scheme.{u}}

/-- A flat morphism of integral schemes maps the generic point to the generic point: the generic
point of the target generalizes the image of the generic point of the source, and generizations
lift along flat morphisms. -/
theorem Hom.divisor_genericPoint_of_flat [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [Flat f] :
    f (genericPoint X) = genericPoint Y := by
  obtain ⟨x, hx, hfx⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint X)))
  obtain rfl : x = genericPoint X := (hx.antisymm (genericPoint_specializes x)).eq
  exact hfx

/-- The map of function fields `k(Y) → k(X)` induced by a morphism `f : X ⟶ Y` of integral
schemes mapping the generic point to the generic point, e.g. a flat morphism: the map of stalks
at the generic point. -/
noncomputable def Hom.divisorFunctionFieldMap [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y)
    (hf : f (genericPoint X) = genericPoint Y) : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq hf) ≫ f.stalkMap (genericPoint X)


/-- A finite morphism maps closed points to closed points. -/
theorem Hom.divisor_isClosed_image (f : X ⟶ Y) [IsFinite f] {x : X} (hx : IsClosed {x}) :
    IsClosed {f x} := by
  simpa using f.isClosedMap _ hx


variable [IsIntegral X] [IsLocallyNoetherian X]

/-- The **ramification index** `e_x = v_x(π^♯ t)` of a morphism `π : X ⟶ Y` at a point `x`: the
order of vanishing at `x` of the image of a chosen generator `t` of the maximal ideal of
`𝒪_{Y, π(x)}` (a uniformizer, when `𝒪_{Y, π(x)}` is a discrete valuation ring). -/
noncomputable def Hom.divisorRamificationIndex (π : X ⟶ Y) (x : X) : ℤ :=
  X.ord (algebraMap (X.presheaf.stalk x) X.functionField (π.stalkMap x
    (Classical.epsilon fun t ↦ maximalIdeal (Y.presheaf.stalk (π x)) = Ideal.span {t}))) x


variable (π : X ⟶ Y) [IsFinite π]

/-- The pullback `π^* D = ∑_x n_{π(x)} e_x [x]` of a divisor `D = ∑_y n_y [y]` along a finite
morphism `π`, where `e_x` is the ramification index
(`AlgebraicGeometry.Scheme.Hom.divisorRamificationIndex`).
It has finite support since the fibres of `π` are finite. -/
noncomputable def Divisor.flatPullback : Y.Divisor →+ X.Divisor where
  toFun D := Finsupp.ofSupportFinite
    (fun P ↦ D ⟨π P.1, π.divisor_isClosed_image P.2⟩ * π.divisorRamificationIndex P.1) <| by
      refine ((π.finite_preimage (D.support.finite_toSet.image Subtype.val)).preimage
        Subtype.val_injective.injOn).subset fun P hP ↦ ?_
      exact ⟨_, Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hP), rfl⟩
  map_zero' := by
    ext P
    simp [Finsupp.ofSupportFinite_coe]
  map_add' D D' := by
    ext P
    simp [Finsupp.ofSupportFinite_coe, add_mul]

lemma Divisor.flatPullback_apply (D : Y.Divisor) (P : closedPoints X) :
    Divisor.flatPullback π D P =
      D ⟨π P.1, π.divisor_isClosed_image P.2⟩ * π.divisorRamificationIndex P.1 := by
  simp [Divisor.flatPullback, Finsupp.ofSupportFinite_coe]


end AlgebraicGeometry.Scheme
