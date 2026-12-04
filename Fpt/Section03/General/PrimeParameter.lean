import Fpt.Section01.Consequences

/-! Passing witnesses over the prime rational function field to an arbitrary
nonconstant parameter. This is the final specialization used in Section 3. -/
namespace Fpt.SectionThree
noncomputable section
open Polynomial

/-- Uniform completeness for an existential pole formula can be tested at the
single generator of the prime rational function field. -/
theorem primeParameter_iff {p : ℕ} [Fact p.Prime] (ψ : BinaryFormula) :
    (∀ f : Polynomial (ZMod p), ψ.Holds (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) RatFunc.X) ↔
    (∀ (k : Type) [Field k] [Finite k] [CharP k p] (b u : RatFunc k),
      ¬IsConstant u → InPrimePolyRing p b u → ψ.Holds b u) := by
  constructor
  · intro hall k _ _ _ b u hu hb
    obtain ⟨f,rfl⟩ := hb
    let j := ZMod.castHom (dvd_refl p) k
    let ev := (aeval u : Polynomial k →ₐ[k] RatFunc k).toRingHom.comp (mapRingHom j)
    have he : Function.Injective ev :=
      (transcendental_iff_injective.mp (transcendental_of_nonconstant hu)).comp (map_injective j j.injective)
    let ι : RatFunc (ZMod p) →+* RatFunc k := IsFractionRing.lift he
    have hpoly (f : Polynomial (ZMod p)) :
        ι (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) f) =
          f.eval₂ (ZMod.castHom (dvd_refl p) (RatFunc k)) u := by
      rw [show ι (algebraMap (Polynomial (ZMod p)) _ f) = ev f from IsFractionRing.lift_algebraMap he f]
      change (aeval u) (f.map j) = _
      rw [aeval_def,eval₂_map]
      have e : (algebraMap k (RatFunc k)).comp j = ZMod.castHom (dvd_refl p) (RatFunc k) :=
        Subsingleton.elim _ _
      rw [e]
    have hX : ι RatFunc.X = u := (hpoly Polynomial.X).trans (eval₂_X ..)
    simpa only [hpoly,hX] using BinaryFormula.map_holds ι (hall f)
  · intro hon f
    apply hon (ZMod p)
    · rintro ⟨a,ha⟩
      exact Polynomial.X_ne_C a (by simpa using congrArg RatFunc.num ha)
    · refine ⟨f,?_⟩
      have e : ZMod.castHom (dvd_refl p) (RatFunc (ZMod p)) = algebraMap (ZMod p) (RatFunc (ZMod p)) :=
        Subsingleton.elim _ _
      rw [e,← aeval_def,RatFunc.aeval_X_left_eq_algebraMap]

end
end Fpt.SectionThree
