import Fpt.Section03.CharThree.GoodReduction
import Fpt.Section03.CharThree.LocalTorsion

/-! The local assertions at the two sign places of the quartic construction. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
attribute [local instance] Classical.decEq

variable {k : Type} [Field k]

/-- At this place the first sign parameter has order one, the first
two-torsion cohomology vanishes on all twists, and the companion has good
reduction on all twists by a unit. -/
structure SignPlaceConditions (ν : FinitePlace k) (a companion multiplier : k[X]) : Prop where
  signValue : Valued.v (polynomialMap (some ν) a)=WithZero.exp (-1:ℤ)
  vanishing : ∀ t : FieldAt (some ν : Place k), t≠0 →
    let A := polynomialMap (some ν) a
    Subsingleton (HOneTwo (geometricCoboundary (shortModel (t^2*A) (t^3*A))))
  companion_good : ∀ d : FieldAt (some ν : Place k), Valued.v d=1 →
    let j := polynomialMap (some ν)
    (shortModel ((d*j multiplier)^2*j companion) ((d*j multiplier)^3*j companion)).HasGoodReduction
      (integers (FieldAt (some ν : Place k)))

/-- In every normalized prolongation containing the quadratic sign field the
relative ramification index at this place is even. -/
theorem SignPlaceConditions.even_sign_index {ν : FinitePlace k} {a B m : k[X]}
    (h : SignPlaceConditions ν a B m) {L : Type*} [Field L]
    (ι : FieldAt (some ν : Place k) →+* L) (v : Valuation L Γ) {e : ℕ}
    (restrict : ∀ x, v (ι x)=(Valued.v x)^e) {s : L}
    (hs : s^2=ι (polynomialMap (some ν) a)) : 2∣e := by
  have he := congrArg v hs
  rw [map_pow,restrict,h.signValue,← WithZero.exp_nsmul,nsmul_eq_mul] at he
  have hn : v s≠0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2≠0)] at he
    exact WithZero.exp_ne_zero he.symm
  rw [← WithZero.exp_log hn,←WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul] at he
  omega

theorem signPlaceConditions_of_simple [Finite k] [CharP k 3] {P a B m : k[X]} (hp : Irreducible P)
    (hd : P∣a) (hs : ¬P^2∣a) (hB : ¬P∣B) (hm : ¬P∣m) :
    SignPlaceConditions (primePlace hp) a B m :=
  ⟨value_of_simple_prime hp hd hs,fun _ ht => simple_sign_hOneTwo hp hd hs ht,
    fun d hd' => goodReduction_off_sign_prime hp hB hm d hd'⟩

end
end Fpt.CharThree
