import Fpt.References.MilneConstant.PrimaryTate
import Fpt.Section03.CharThree.ConstantDescent

/-! Only the two-primary part of the Milne constant-curve result enters the
Selmer-line argument. After restriction to a trivializing extension it
suffices that a single positive integer annihilates the image of this part.
Equivalently, one can apply a vanishing result for its two-adic Tate module.

The restriction here is computed on the project's actual continuous
cohomology, with the original separable closure kept as the splitting field. -/

namespace Fpt.MilneConstant
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

private theorem finite_two_of_selmer {H T : Type*} [AddCommGroup H] [AddCommGroup T]
    [Finite T] (S : AddSubgroup H) (q : T →+ (S ⊓ torsionTwo H : AddSubgroup H))
    (onto : Function.Surjective q) : Finite (torsionTwo (primaryComponent S 2)) :=
  Finite.of_surjective _ ((twoPrimaryTorsionEquiv S).surjective.comp onto)

private theorem is_primary {A : Type*} [AddCommGroup A] (x : primaryComponent A 2) :
    ∃ n : ℕ, (2^n : ℕ) • x = 0 := by
  obtain ⟨n,hn⟩ := x.2
  exact ⟨n,Subtype.ext hn⟩

private theorem finite_of_image_bound {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite (torsionTwo A)] (primary : ∀ a : A, ∃ n : ℕ, (2^n : ℕ) • a = 0)
    (f : A →+ B) {i m : ℕ} (hi : 0 < i) (hm : 0 < m)
    (ker : ∀ a, f a = 0 → i • a = 0) (image : ∀ a, m • f a = 0) : Finite A := by
  apply finite_of_primary_bounded primary (Nat.mul_pos hm hi)
  intro a
  rw [mul_nsmul]
  exact ker (m • a) (by rw [map_nsmul]; exact image a)

private theorem finite_of_target_tate {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite (torsionTwo A)] (primary : ∀ a : A, ∃ n : ℕ, (2^n : ℕ) • a = 0)
    (f : A →+ B) {i : ℕ} (hi : 0 < i) (ker : ∀ a, f a = 0 → i • a = 0)
    (U : AddSubgroup B) (hU : ∀ a, f a ∈ U) [Subsingleton (tateModule 2 U)] : Finite A := by
  let g := f.codRestrict U hU
  have inj := injective_tate_of_bounded_kernel g hi (fun a ha =>
    ker a (congrArg (fun u : U => u.1) ha))
  have := inj.subsingleton
  have := finite_primary_of_subsingleton_tate (A := A)
  exact Finite.of_injective (fun a : A => (⟨a, primary a⟩ : primaryComponent A 2))
    (fun _ _ h => congrArg Subtype.val h)

variable {k : Type} [Field k] [CharP k 3]
local notation "F" => RatFunc k
local notation "Sg" => SeparableClosure F

omit [CharP k 3] in
private theorem finite_cosets (L : FiniteGaloisIntermediateField F Sg) :
    Finite (Gal(Sg/F) ⧸ L.fixingSubgroup) := by
  let r : Gal(Sg/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hr : L.fixingSubgroup = r.ker := Subgroup.ext (fun g => L.mem_fixingSubgroup_iff g)
  rw [hr]
  exact Finite.of_equiv r.range (QuotientGroup.quotientKerEquivRange r).symm.toEquiv

private theorem primary_two_finite (a b : F) (ha : a ≠ 0) [Finite (selmerGroup a b ha)] :
    Finite (torsionTwo (primarySha a b)) := by
  obtain ⟨_,obs,_,_,sur⟩ := elliptic_descent_exact a b ha
  exact finite_two_of_selmer (shaGroup a b) obs sur

/-- Restriction on the two-primary locally trivial classes. Its range is a
subgroup of the elliptic cohomology over the splitting field. -/
def primaryRestriction (a b : F) (L : FiniteGaloisIntermediateField F Sg) :
    primarySha a b →+ continuousHOne L.fixingSubgroup (Points (shortModel a b) Sg) :=
  (restrictHOne L.fixingSubgroup).comp ((shaGroup a b).subtype.comp (primarySha a b).subtype)

omit [CharP k 3] in
theorem index_kills_primary_restriction_kernel (a b : F) (L : FiniteGaloisIntermediateField F Sg)
    (x : primarySha a b) (hx : primaryRestriction a b L x = 0) :
    L.fixingSubgroup.index • x = 0 := by
  have := finite_cosets L
  exact Subtype.ext (Subtype.ext (index_nsmul_eq_zero_of_restrict L.fixingSubgroup x.1.1 hx))

/-- A bound for the restrictions of the two-primary classes alone suffices.
There is no finiteness hypothesis on the other primary components upstairs. -/
theorem finite_primarySha_of_bounded_restriction (a b : F) (ha : a ≠ 0) [Finite (selmerGroup a b ha)]
    (L : FiniteGaloisIntermediateField F Sg) {m : ℕ} (hm : 0 < m)
    (bound : ∀ x : primarySha a b, m • primaryRestriction a b L x = 0) :
    Finite (primarySha a b) := by
  have := primary_two_finite a b ha
  have := finite_cosets L
  have hi : 0 < L.fixingSubgroup.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  exact finite_of_image_bound is_primary (primaryRestriction a b L) hi hm
    (index_kills_primary_restriction_kernel a b L) bound

/-- More intrinsically, it suffices to embed the restricted classes into any
upstairs group of locally trivial classes whose two-adic Tate module vanishes. -/
theorem finite_primarySha_of_upstairs_tate (a b : F) (ha : a ≠ 0) [Finite (selmerGroup a b ha)]
    (L : FiniteGaloisIntermediateField F Sg)
    (U : AddSubgroup (continuousHOne L.fixingSubgroup (Points (shortModel a b) Sg)))
    (locally_trivial : ∀ x : primarySha a b, primaryRestriction a b L x ∈ U)
    [Subsingleton (tateModule 2 U)] : Finite (primarySha a b) := by
  have := finite_cosets L
  have := primary_two_finite a b ha
  have hi : 0 < L.fixingSubgroup.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  exact finite_of_target_tate is_primary (primaryRestriction a b L) hi
    (index_kills_primary_restriction_kernel a b L) U locally_trivial

/-- For the characteristic-three application a bound on the exponent of the
restricted primary classes is both sufficient and necessary. -/
theorem finite_primarySha_iff_bounded_restriction (a b : F) (ha : a ≠ 0) [Finite (selmerGroup a b ha)]
    (L : FiniteGaloisIntermediateField F Sg) : Finite (primarySha a b) ↔
      ∃ m : ℕ, 0 < m ∧ ∀ x : primarySha a b, m • primaryRestriction a b L x = 0 := by
  constructor
  · intro h
    refine ⟨Nat.card (primarySha a b),Nat.card_pos,fun x => ?_⟩
    rw [← map_nsmul,card_nsmul_eq_zero',map_zero]
  · rintro ⟨m,hm,h⟩
    exact finite_primarySha_of_bounded_restriction a b ha L hm h

/-- In particular, vanishing on just the Tate module of the restriction
image of primary classes is equivalent to the required finiteness. -/
theorem finite_primarySha_iff_subsingleton_restricted_tate (a b : F) (ha : a ≠ 0)
    [Finite (selmerGroup a b ha)] (L : FiniteGaloisIntermediateField F Sg) :
    Finite (primarySha a b) ↔ Subsingleton (tateModule 2 (primaryRestriction a b L).range) := by
  constructor
  · intro h
    let R := (primaryRestriction a b L).range
    have : Finite R := Set.finite_range (primaryRestriction a b L)
    exact subsingleton_tate_of_finite_primary
  · intro h
    exact finite_primarySha_of_upstairs_tate a b ha L (primaryRestriction a b L).range (fun x => ⟨x,rfl⟩)

end
end Fpt.MilneConstant
