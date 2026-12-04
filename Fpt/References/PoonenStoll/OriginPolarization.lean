import Fpt.References.PoonenStoll.OriginDivisor

/-! The origin divisor and the sign of the principal polarization in
Poonen–Stoll, §2 and Theorem 5. For a point-supported divisor the pullback
under translation by `Q` moves its support by `−Q`. Consequently the map of
degree-zero divisor classes associated with `[O]` has Abel sum `−Q`. -/

namespace Fpt.PoonenStoll.Divisor
noncomputable section
open Fpt.Kummer

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : cocycles G A)

/-- Pull back a point-supported divisor under translation by `Q` on its torsor. -/
def pullbackTranslation (Q : A) : Divisors z ≃+ Divisors z :=
  FreeAbelianGroup.equivOfEquiv (Equiv.subRight Q)

@[simp] theorem pullbackTranslation_point (Q P : A) :
    pullbackTranslation z Q (point z P) = point z (P - Q) := rfl

@[simp] theorem degree_pullbackTranslation (Q : A) (D : Divisors z) :
    degree z (pullbackTranslation z Q D) = degree z D := by
  have h : (degree z).comp (pullbackTranslation z Q).toAddMonoidHom = degree z :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change degree z (pullbackTranslation z Q (point z P)) = degree z (point z P)
      simp
  exact DFunLike.congr_fun h D

/-- Translating the support changes the Abel sum by minus the degree times the translation. -/
theorem abelSum_pullbackTranslation (Q : A) (D : Divisors z) :
    abelSum z (pullbackTranslation z Q D) = abelSum z D - degree z D • Q := by
  have h : (abelSum z).comp (pullbackTranslation z Q).toAddMonoidHom =
      abelSum z - (zmultiplesHom A Q).comp (degree z) :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change abelSum z (pullbackTranslation z Q (point z P)) =
        abelSum z (point z P) - degree z (point z P) • Q
      simp
  exact DFunLike.congr_fun h D

/-- Translated geometric trivializations induce the same Abel map on degree zero. -/
theorem abelSum_pullbackTranslation_degreeZero (Q : A) (D : degreeZero z) :
    abelSum z (pullbackTranslation z Q D.val) = abelMap z D := by
  rw [abelSum_pullbackTranslation, show degree z D.val = 0 from D.property]
  simp [abelMap]

/-- The divisor difference defining the homomorphism associated to a divisor. -/
def polarizationDifference (D : Divisors z) (Q : A) : degreeZero z :=
  ⟨pullbackTranslation z Q D - D, by change degree z (_ - _) = 0; simp⟩

theorem abelMap_polarizationDifference (D : Divisors z) (Q : A) :
    abelMap z (polarizationDifference z D Q) = -(degree z D • Q) := by
  change abelSum z (pullbackTranslation z Q D - D) = _
  rw [map_sub, abelSum_pullbackTranslation]
  abel

/-- For the origin divisor this is inversion on the geometric elliptic point
group, with the pullback convention of Poonen–Stoll. -/
theorem abelMap_originPolarization (Q : A) :
    abelMap z (polarizationDifference z (point z 0) Q) = -Q := by simp [abelMap_polarizationDifference]

variable [ContinuousSMul G A] [DiscreteTopology A]

/-- On the elliptic curve itself the origin is a rational divisor; its
`σ[O] − [O]` obstruction cochain vanishes before taking divisor classes. -/
theorem ordinary_origin_boundary :
    coboundary G (Divisors (0 : cocycles G A)) (point 0 0) = 0 := by
  apply Subtype.ext
  funext σ
  change σ • point (0 : cocycles G A) 0 - point (0 : cocycles G A) 0 = 0
  simp

/-- The divisor cocycle with the sign giving the canonical origin polarization
is `[0] − σ[0]`. It maps to `−z`, the cocycle obtained by applying that
polarization in the Abel coordinates. -/
theorem signed_lift_polarization (σ : G) :
    abelMap z ((-lift z).val σ) =
      abelMap z (polarizationDifference z (point z 0) (z.val σ)) := by
  change abelMap z (-((lift z).val σ)) = _
  rw [map_neg, abelMap_lift, abelMap_originPolarization]

end
end Fpt.PoonenStoll.Divisor
