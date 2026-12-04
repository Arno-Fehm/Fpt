import Fpt.References.PoonenStoll.Alternation
import Fpt.References.PoonenStoll.BoundaryNaturality
import Fpt.References.PoonenStoll.OriginPolarization

/-! Changing the geometric base point used to write the first argument of the
Cassels–Tate pairing as a cocycle. Translation identifies the twisted divisor
presentations, including their connecting classes. -/

namespace Fpt.PoonenStoll
open Fpt.Kummer Divisor
noncomputable section

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z w : cocycles G A) (Q : A)

/-- In the two geometric trivializations a point P has coordinates P and P−Q. -/
def changeDivisors : Divisors z ≃+ Divisors w := pullbackTranslation z Q

private theorem point_change (P : A) :
    changeDivisors z w Q (point z P) = point w (P-Q) := rfl

private theorem degree_change (D : Divisors z) : degree w (changeDivisors z w Q D) = degree z D :=
  degree_pullbackTranslation z Q D

/-- Change of trivialization on divisors of degree zero. -/
def changeDegreeZero : degreeZero z →+ degreeZero w :=
  ((changeDivisors z w Q).toAddMonoidHom.comp (degreeZero z).subtype).codRestrict _ (fun D =>
    (degree_change z w Q D.val).trans D.property)

variable (hQ : ∀ g : G, w.val g = z.val g + (g • Q - Q))

include hQ in
private theorem change_equivariant (g : G) (D : Divisors z) :
    changeDivisors z w Q (g • D) = g • changeDivisors z w Q D := by
  have h : (changeDivisors z w Q).toAddMonoidHom.comp (transport z g) =
      (transport w g).comp (changeDivisors z w Q).toAddMonoidHom := by
    apply FreeAbelianGroup.lift_ext
    intro P
    change changeDivisors z w Q (transport z g (point z P)) =
      transport w g (changeDivisors z w Q (point z P))
    rw [transport_point, point_change, point_change, transport_point, smul_sub, hQ]
    congr 1
    abel
  exact DFunLike.congr_fun h D

variable [DiscreteTopology A] [ContinuousSMul G A]

/-- The two divisor presentations are mapped into one another with the identity
map on Picard degree-zero classes. -/
def changePresentation :
    Connecting.PresentationMap G G (abelMap z) (abelMap w) where
  group := MonoidHom.id G
  group_continuous := continuous_id
  divisors := changeDegreeZero z w Q
  divisors_continuous := continuous_of_discreteTopology
  divisors_equivariant g d := Subtype.ext (change_equivariant z w Q hQ g d.val)
  classes := AddMonoidHom.id A
  classes_continuous := continuous_id
  classes_equivariant _ _ := rfl
  commutes d := abelSum_pullbackTranslation_degreeZero z Q d

variable [ContinuousMul G]

theorem changePresentation_onHOne (x : continuousHOne G A) :
    (changePresentation z w Q hQ).onHOne x = x := by
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G A).range x
  rfl

/-- The connecting classes computed in two geometric coordinates agree under
transport. This holds for every second argument. -/
theorem ellipticBoundary_change (x : continuousHOne G A) :
    (changePresentation z w Q hQ).onKernelHTwo (abelMap_equivariant z) (abelMap_equivariant w)
      (ellipticBoundary z x) = ellipticBoundary w x := by
  exact ((changePresentation z w Q hQ).connecting_natural _ _ _ _ x).trans
    (congrArg (ellipticBoundary w) (changePresentation_onHOne z w Q hQ x))

omit [DiscreteTopology A] [ContinuousMul G] in
private theorem exists_changePoint
    (h : QuotientAddGroup.mk' (coboundary G A).range z = QuotientAddGroup.mk' _ w) :
    ∃ Q : A, ∀ g, w.val g = z.val g + (g • Q - Q) := by
  have hzero : QuotientAddGroup.mk' (coboundary G A).range (w-z) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨Q,hQ⟩ := (QuotientAddGroup.eq_zero_iff (w-z)).mp hzero
  refine ⟨Q, fun g => ?_⟩
  have e := congrArg (fun c : cocycles G A => c.val g) hQ
  change g • Q - Q = w.val g - z.val g at e
  rw [e]
  abel

/-- Vanishing of a Picard obstruction depends only on the two classes, including
the first class that determines the twisted divisor module. -/
theorem ellipticBoundary_zero_iff_of_same_class
    (h : QuotientAddGroup.mk' (coboundary G A).range z = QuotientAddGroup.mk' _ w)
    (x : continuousHOne G A) : ellipticBoundary z x = 0 ↔ ellipticBoundary w x = 0 := by
  constructor
  · intro hx
    obtain ⟨Q,hQ⟩ := exists_changePoint z w h
    rw [← ellipticBoundary_change z w Q hQ, hx, map_zero]
  · intro hx
    obtain ⟨Q,hQ⟩ := exists_changePoint w z h.symm
    rw [← ellipticBoundary_change w z Q hQ, hx, map_zero]

end
end Fpt.PoonenStoll
