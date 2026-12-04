import Fpt.References.PoonenStoll.OriginDivisor
import Fpt.Section03.CharThree.ArithmeticCohomology

/-! Local trivializations of the elliptic torsor in the homogeneous-space
definition of the Cassels–Tate pairing. A rational point on the torsor gives
a fixed divisor of degree one. Subtracting it from the chosen geometric
origin gives a local primitive of the degree-zero divisor cocycle. -/

namespace Fpt.PoonenStoll.Divisor
noncomputable section
open Fpt.Kummer

variable {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction Γ A]
  [ContinuousSMul Γ A] [DiscreteTopology A] (a : cocycles Γ A)

/-- In the chosen geometric coordinates, a rational point on the twisted
torsor is a point fixed by its affine Galois action. -/
def IsFixedPoint (P : A) := ∀ σ : Γ, a.val σ + σ • P = P

omit [DiscreteTopology A] in
theorem class_zero_iff_fixed_point :
    QuotientAddGroup.mk' (coboundary Γ A).range a = 0 ↔ ∃ P, IsFixedPoint a P := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨-Q, fun σ => ?_⟩
    change (σ • Q - Q) + σ • -Q = -Q
    rw [smul_neg]
    abel
  · rintro ⟨P, hP⟩
    refine ⟨-P, Subtype.ext (funext fun σ => ?_)⟩
    change σ • -P - -P = a.val σ
    calc
      σ • -P - -P = P - σ • P := by rw [smul_neg]; abel
      _ = a.val σ := (eq_sub_of_add_eq (hP σ)).symm

omit [ContinuousSMul Γ A] [DiscreteTopology A] in
/-- The divisor of a rational point is fixed and has degree one. -/
theorem fixed_point_divisor {P : A} (hP : IsFixedPoint a P) :
    degree a (point a P) = 1 ∧ ∀ σ : Γ, σ • point a P = point a P :=
  ⟨degree_point a P, fun σ => (smul_point a σ P).trans (congrArg (point a) (hP σ))⟩

omit [ContinuousSMul Γ A] [DiscreteTopology A] in
/-- The sum of a rational divisor of degree one is a fixed point in the twisted coordinates. -/
theorem fixed_point_of_degree_one {D : Divisors a} (hd : degree a D = 1)
    (hD : ∀ σ : Γ, σ • D = D) : IsFixedPoint a (abelSum a D) := by
  intro σ
  simpa only [hd, one_zsmul, hD] using (abelSum_smul a σ D).symm

theorem class_zero_iff_fixed_degree_one :
    QuotientAddGroup.mk' (coboundary Γ A).range a = 0 ↔
      ∃ D : Divisors a, degree a D = 1 ∧ ∀ σ : Γ, σ • D = D := by
  rw [class_zero_iff_fixed_point]
  exact ⟨fun ⟨P, hP⟩ => ⟨point a P, fixed_point_divisor a hP⟩,
    fun ⟨D, hd, hD⟩ => ⟨abelSum a D, fixed_point_of_degree_one a hd hD⟩⟩

/-- If the torsor has a rational point `P`, the divisor `[0] − [P]` is a
primitive of the lifted cocycle already within degree-zero divisors. -/
theorem lift_eq_boundary_of_fixed_point {P : A} (hP : IsFixedPoint a P) :
    lift a = coboundary Γ (degreeZero a)
      ⟨point a 0 - point a P, by change degree a (point a 0 - point a P) = 0; simp⟩ := by
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  change ((lift a).val σ).val = σ • (point a 0 - point a P) - (point a 0 - point a P)
  rw [lift_apply, smul_sub, (fixed_point_divisor a hP).2, smul_point, smul_zero, add_zero]
  abel

theorem lift_class_zero_iff :
    QuotientAddGroup.mk' (coboundary Γ (degreeZero a)).range (lift a) = 0 ↔
      QuotientAddGroup.mk' (coboundary Γ A).range a = 0 := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, class_zero_iff_fixed_point]
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨-abelMap a D, fun σ => ?_⟩
    have h := congrArg (fun z : cocycles Γ (degreeZero a) => abelMap a (z.val σ)) hD
    change abelMap a (σ • D - D) = abelMap a ((lift a).val σ) at h
    rw [map_sub, abelMap_equivariant, abelMap_lift] at h
    rw [← h, smul_neg]
    abel
  · rintro ⟨P, hP⟩
    exact ⟨_, (lift_eq_boundary_of_fixed_point a hP).symm⟩

section Restriction
variable {H B : Type*} [Group H] [TopologicalSpace H]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribMulAction H B]
  [ContinuousSMul H B] [DiscreteTopology B]
  (r : H →ₜ* Γ) (j : A →+ B)
  (hj : ∀ (h : H) (P : A), j (r h • P) = h • j P)

/-- The local cocycle is obtained by restricting the Galois automorphism and
extending point coordinates, exactly as in the elliptic cochain map. -/
abbrev restrictCocycle := (localisation r j continuous_of_discreteTopology hj).cocycles a

/-- Extend the points supporting a divisor to the larger coefficient field. -/
def mapDivisors : Divisors a →+ Divisors (restrictCocycle a r j hj) := FreeAbelianGroup.map j

omit [DiscreteTopology B] in
@[simp] theorem mapDivisors_point (P : A) :
    mapDivisors a r j hj (point a P) = point (restrictCocycle a r j hj) (j P) :=
  FreeAbelianGroup.map_of_apply P

omit [DiscreteTopology B] in
theorem mapDivisors_smul (h : H) (D : Divisors a) :
    mapDivisors a r j hj (r h • D) = h • mapDivisors a r j hj D := by
  have he : (mapDivisors a r j hj).comp (transport a (r h)) =
      (transport (restrictCocycle a r j hj) h).comp (mapDivisors a r j hj) :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change mapDivisors a r j hj (transport a (r h) (point a P)) =
        transport (restrictCocycle a r j hj) h (mapDivisors a r j hj (point a P))
      simp only [transport_point, mapDivisors_point, map_add, hj]
      rfl
  exact DFunLike.congr_fun he D

omit [DiscreteTopology B] in
@[simp] theorem degree_mapDivisors (D : Divisors a) :
    degree (restrictCocycle a r j hj) (mapDivisors a r j hj D) = degree a D := by
  have he : (degree (restrictCocycle a r j hj)).comp (mapDivisors a r j hj) = degree a :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change degree _ (mapDivisors a r j hj (point a P)) = degree a (point a P)
      simp
  exact DFunLike.congr_fun he D

def mapDegreeZero : degreeZero a →+ degreeZero (restrictCocycle a r j hj) :=
  ((mapDivisors a r j hj).comp (degreeZero a).subtype).codRestrict _ fun D =>
    (degree_mapDivisors a r j hj D.val).trans D.property

theorem mapDegreeZero_smul (h : H) (D : degreeZero a) :
    mapDegreeZero a r j hj (r h • D) = h • mapDegreeZero a r j hj D :=
  Subtype.ext (mapDivisors_smul a r j hj h D.val)

theorem abelMap_mapDegreeZero (D : degreeZero a) :
    abelMap (restrictCocycle a r j hj) (mapDegreeZero a r j hj D) = j (abelMap a D) := by
  have he : (abelSum (restrictCocycle a r j hj)).comp (mapDivisors a r j hj) = j.comp (abelSum a) :=
    FreeAbelianGroup.lift_ext _ _ fun P => by
      change abelSum _ (mapDivisors a r j hj (point a P)) = j (abelSum a (point a P))
      simp
  exact DFunLike.congr_fun he D.val

theorem map_lift (h : H) :
    mapDegreeZero a r j hj ((lift a).val (r h)) = (lift (restrictCocycle a r j hj)).val h := by
  apply Subtype.ext
  change mapDivisors a r j hj ((lift a).val (r h)).val = _
  simp only [lift_apply, map_sub, mapDivisors_point, map_zero]
  rfl

end Restriction

section EllipticCurve
open Fpt.EllipticGalois Fpt.CharThree Fpt.CompletedPlace
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] (u v : RatFunc k)
  (z : cocycles Gal(SeparableClosure (RatFunc k)/RatFunc k)
    (Points (shortModel u v) (SeparableClosure (RatFunc k))))

/-- Localize the geometric-point cocycle using the same separable closure maps
as in the definition of the manuscript's Tate–Shafarevich group. -/
abbrev localPointCocycle (ν : Place k) := (fieldLocalisation (shortModel u v) (inclusion ν)).cocycles z

/-- A representative of a Sha class has a rational point in the twisted
coordinates at every completion, including the place at infinity. -/
theorem mem_sha_iff_local_fixed_point :
    QuotientAddGroup.mk' (geometricCoboundary (shortModel u v)).range z ∈ shaGroup u v ↔
      ∀ ν : Place k, ∃ P, IsFixedPoint (localPointCocycle u v z ν) P := by
  change _ ∈ ⨅ ν : Place k, (fieldLocalisation (shortModel u v) (inclusion ν)).hOne.ker ↔ _
  simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  apply forall_congr'
  intro ν
  exact class_zero_iff_fixed_point _

/-- The lift of a local representative of a Sha class is a coboundary. Its
explicit primitive is given by `lift_eq_boundary_of_fixed_point` above. -/
theorem local_lift_boundary_of_mem_sha
    (hz : QuotientAddGroup.mk' (geometricCoboundary (shortModel u v)).range z ∈ shaGroup u v)
    (ν : Place k) :
    QuotientAddGroup.mk' (coboundary _ _).range (lift (localPointCocycle u v z ν)) = 0 := by
  apply (lift_class_zero_iff (localPointCocycle u v z ν)).2
  exact (AddSubgroup.mem_iInf.mp hz ν : (fieldLocalisation (shortModel u v) (inclusion ν)).hOne
    (QuotientAddGroup.mk' (geometricCoboundary (shortModel u v)).range z) = 0)

end EllipticCurve
end
end Fpt.PoonenStoll.Divisor
