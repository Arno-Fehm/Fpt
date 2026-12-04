import Fpt.Section03.CharThree.NativeSurgery
import Fpt.Section03.CharThree.GoodTwistKummer
import Fpt.Section03.CharThree.LocalDuality

/-! The local conditions in the one-prime descent, expressed by unit
valuations away from the chosen prime and rational two-torsion at it. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.CompletedPlace Fpt.MilneDuality Fpt.Kummer Fpt.EllipticGalois Polynomial
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [Finite k] [CharP k 3]
local notation "F" => RatFunc k
local notation "ι" => algebraMap k[X] (RatFunc k)

omit [Finite k] [CharP k 3] in
/-- A polynomial whose monic prime factor is absent is a unit in this
completion, in the valuation convention used for the Kummer tests. -/
theorem val_at_prime_of_not_dvd {R f : k[X]} (hR : Irreducible R) (hf : ¬R∣f) :
    Place.val (some (primePlace hR) : Place k) (ι f)=1 := by
  let ν := primePlace hR
  let P : Place k := some ν
  have h : Valued.v (polynomialMap P f)=1 := (value_poly_unit ν f).mpr (by
    change ¬Ideal.Quotient.mk ν.asIdeal f=0
    rwa [Ideal.Quotient.eq_zero_iff_mem,show ν.asIdeal=Ideal.span {R} from rfl,Ideal.mem_span_singleton])
  exact (value_inclusion P (ι f)).symm.trans h

/-- At a finite prime of good reduction common to both unit twists, the
pullback of the new Kummer condition is the old Kummer condition. -/
theorem pulledKummer_of_units (ν : FinitePlace k) {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0)
    (ua : Place.val (some ν : Place k) a=1) (ut : Place.val (some ν : Place k) t=1) (us : Place.val (some ν : Place k) s=1) :
    pulledKummer ha ht hs (some ν)=twistKummer a t (some ν) := by
  apply Submodule.ext
  exact fun x => mappedTwist_good_kummer_iff ν ha ht hs ua ut us x

omit [Finite k] in
/-- At its own simple sign prime a curve has vanishing ambient local H¹
for every quadratic twist. -/
theorem SignPlaceConditions.pulledKummer_own {ν : FinitePlace k} {a B m : k[X]}
    (h : SignPlaceConditions ν a B m) {t s : F} (ha : ι a≠0) (ht : t≠0) (hs : s≠0) :
    pulledKummer ha ht hs (some ν)=twistKummer (ι a) t (some ν) := by
  let P : Place k := some ν
  let : Subsingleton (twistLocalH (ι a) t P) := by
    change Subsingleton (curveH ((shortModel (t^2*ι a) (t^3*ι a)).map (inclusion P)))
    rw [shortTwist_map]
    exact h.vanishing (inclusion P t) ((_root_.map_ne_zero (inclusion P)).2 ht)
  exact pulledKummer_of_vanishing ha ht hs P

/-- At the other sign prime, both unit twists of the companion have good
reduction. Their Kummer images are identified even for a nonsquare unit. -/
theorem SignPlaceConditions.pulledKummer_companion {ν : FinitePlace k} {a B m : k[X]}
    (h : SignPlaceConditions ν a B m) {t s : F} (hB : ι B≠0) (hm : ι m≠0) (ht : t≠0) (hs : s≠0)
    (ut : Place.val (some ν : Place k) t=1) (us : Place.val (some ν : Place k) s=1) :
    pulledKummer hB (mul_ne_zero ht hm) (mul_ne_zero hs hm) (some ν)=twistKummer (ι B) (t*ι m) (some ν) := by
  let P : Place k := some ν
  have good (r : F) (ur : P.val r=1) :
      ((shortModel ((r*ι m)^2*ι B) ((r*ι m)^3*ι B)).map (inclusion P)).HasGoodReduction
        (integers (FieldAt P)) := by
    rw [shortTwist_map,map_mul]
    exact h.companion_good (inclusion P r) ((value_inclusion P r).trans ur)
  apply Submodule.ext
  exact fun x => mappedTwist_kummer_iff_of_good ν hB (mul_ne_zero ht hm) (mul_ne_zero hs hm)
    (good t ut) (good s us) x

/-- The old bad primes and infinity admit a square scale. At every other
prime besides the one selected for the descent, all three parameters are units. -/
theorem pulledKummer_away {a t s : F} (ha : a≠0) (ht : t≠0) (hs : s≠0) (v : Place k)
    (sqInf : IsSquare (inclusion (none : Place k) s/inclusion (none : Place k) t))
    (effects : ∀ ν : FinitePlace k, some ν≠v →
      IsSquare (inclusion (some ν) s/inclusion (some ν) t) ∨
      (Place.val (some ν : Place k) a=1 ∧ Place.val (some ν : Place k) t=1 ∧ Place.val (some ν : Place k) s=1)) :
    ∀ P≠v, pulledKummer ha ht hs P=twistKummer a t P := by
  intro P ne
  cases P with
  | none => exact pulledKummer_of_square ha ht hs _ sqInf
  | some ν =>
    rcases effects ν ne with sq | ⟨ua,ut,us⟩
    · exact pulledKummer_of_square ha ht hs _ sq
    · exact pulledKummer_of_units ν ha ht hs ua ut us

omit [Finite k] in
private theorem mapped_elliptic (P : Place k) {a t : F} (ha : a≠0) (ht : t≠0) :
    ((shortModel (t^2*a) (t^3*a)).map (inclusion P)).IsElliptic := by
  let : (shortModel (t^2*a) (t^3*a)).IsElliptic := shortModel_elliptic (mul_ne_zero (pow_ne_zero 2 ht) ha)
  infer_instance

omit [Finite k] [CharP k 3] in
theorem card_mapped_torsion (P : Place k) (a t : F) :
    Nat.card (torsionTwo (Points ((shortModel (t^2*a) (t^3*a)).map (inclusion P)) (FieldAt P)))=
      Nat.card (GeometricTwoTorsion (inclusion P a) (inclusion P t) (FieldAt P)) :=
  congrArg (fun E : WeierstrassCurve (FieldAt P) => Nat.card (torsionTwo (Points E (FieldAt P))))
    (shortTwist_map (inclusion P) a t)

theorem twistKummer_card (P : Place k) {a t : F} (ha : a≠0) (ht : t≠0) :
    Nat.card (twistKummer a t P)=Nat.card (GeometricTwoTorsion (inclusion P a) (inclusion P t) (FieldAt P)) :=
  (card_localKummer P ((shortModel (t^2*a) (t^3*a)).map (inclusion P)) (mapped_elliptic P ha ht)).trans
    (card_mapped_torsion P a t)

theorem twistLocalH_subsingleton (P : Place k) {a t : F} (ha : a≠0) (ht : t≠0)
    (one : Nat.card (GeometricTwoTorsion (inclusion P a) (inclusion P t) (FieldAt P))=1) :
    Subsingleton (twistLocalH a t P) :=
  localH_subsingleton P ((shortModel (t^2*a) (t^3*a)).map (inclusion P)) (mapped_elliptic P ha ht)
    ((card_mapped_torsion P a t).trans one)

end
end Fpt.CharThree
