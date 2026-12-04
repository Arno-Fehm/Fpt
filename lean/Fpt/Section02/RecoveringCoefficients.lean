import Fpt.Section01.Statements
import Fpt.Section02.CoefficientExpansion
import Fpt.Section02.PoleComparison
import Fpt.Section02.RecoveryFormula
import Fpt.References.DaansOrbit
import Fpt.Section02.Depth

/-! Section 2.7. The final reduction uses the two Artin–Schreier classes from
Lemma 2.28 and the single, common polynomial supplied by Lemma 2.29. -/
namespace Fpt
open Polynomial
noncomputable section
variable {k : Type} [Field k]

theorem IsConstant.inPolyRing {x : RatFunc k} (hx : IsConstant x) (u : RatFunc k) : InPolyRing x u := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨C a, by simp⟩

theorem IsConstant.of_mem_poly {x u : RatFunc k} (hu : IsConstant u) (hx : InPolyRing x u) :
    IsConstant x := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨f,rfl⟩ := hx
  exact ⟨f.eval a, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval a f⟩

theorem IsConstant.of_pow {x : RatFunc k} {m : ℕ} (hm : 0 < m) (hx : IsConstant (x^m)) :
    IsConstant x := by
  by_contra hn
  obtain ⟨a,ha⟩ := hx
  have he : aeval x (X^m : Polynomial k) = aeval x (C a) := by simpa using ha
  have hp := (transcendental_iff_injective.mp (transcendental_of_nonconstant hn)) he
  have hd := congrArg Polynomial.natDegree hp
  simp at hd
  omega

theorem InPolyRing.of_pow_eq {x y u : RatFunc k} {m : ℕ} (hm : 0 < m) (hy : InPolyRing y u)
    (he : x^m = y^m) : InPolyRing x u := by
  by_cases hz : y = 0
  · have hx : x = 0 := by simpa [hz, hm.ne'] using he
    exact (show IsConstant x from ⟨0, by simp [hx]⟩).inPolyRing u
  · have hquot : (x/y)^m = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hz)]
    obtain ⟨c,hc⟩ := IsConstant.of_pow hm (show IsConstant ((x/y)^m) from ⟨1, by simp [hquot]⟩)
    obtain ⟨f,hf⟩ := hy
    exact ⟨C c * f, by simpa [hf] using ((div_eq_iff hz).mp hc).symm⟩

theorem nonconstant_at_pole [Finite k] {P : Place k} {x : RatFunc k} (hx : 1 < P.val x) :
    ¬IsConstant x := by
  rintro ⟨c,rfl⟩
  exact hx.not_ge (P.regular_constant ⟨c,rfl⟩)

/-- The three earlier geometric inputs, recorded as statements about the field
itself. All Frobenius orbits use nonnegative exponents. -/
structure RecoveryGeometry (p Q : ℕ) (k : Type) [Field k] : Prop where
  pole : ∀ u : RatFunc k, ¬IsConstant u → ∃ (P : Place k) (d : ℕ),
    P.Regular u ∧ P.PoleOfOrder (asH0 Q u) (p^d)
  orbit : ∀ v w : RatFunc k, ¬IsConstant v → ¬IsConstant w →
    asEquivalent p (asH0 Q v) (asH0 Q w) → asEquivalent p (asH1 Q v) (asH1 Q w) →
    FrobOrbit p v w ∨ FrobOrbit p w v
  nonconstant_class : ∀ v : RatFunc k, ¬IsConstant v → ∀ c : k,
    ¬asEquivalent p (asH0 Q v) (RatFunc.C c)

theorem recoveryGeometry {p Q : ℕ} [Fact p.Prime] [CharP k p] [Finite k]
    (hpQ : IsPower p Q) (hQ : 25 ≤ Q) : RecoveryGeometry p Q k where
  pole u hu := by
    obtain ⟨d,y,hy,_,hs⟩ := separating_root (p := p) hu
    obtain ⟨P,hP,hR⟩ := exists_regular_pole_asH0 hpQ (by omega) hy hs
    exact ⟨P,d,hP,hR⟩
  orbit _ _ hv hw := asTests_imply_orbit hv hw hpQ hQ
  nonconstant_class _ hv c := asH0_not_constant_class hv ⟨c,rfl⟩ hpQ (by omega)

/-- The specialization of Lemma 2.29 to the two rational expressions used
in the last proposition, together with its constant-parameter soundness. -/
structure RecoveryClasses (p Q : ℕ) (Ψ : EFormula (Fin 3)) (k : Type) [Field k] : Prop where
  nonconstant : ∀ u z₀ z₁ : RatFunc k, ¬IsConstant u →
    (Ψ.Realize ![u,z₀,z₁] ↔ ∃ f : Polynomial k,
      let w := (aeval u f)^(p+1) + asH0 Q u
      g Q u ≠ 0 ∧ g Q w ≠ 0 ∧ asEquivalent p z₀ (asH0 Q w) ∧ asEquivalent p z₁ (asH1 Q w))
  constant : ∀ u z₀ z₁ : RatFunc k, IsConstant u → Ψ.Realize ![u,z₀,z₁] →
    ∃ c : k, asEquivalent p z₀ (RatFunc.C c)

/-- Proposition 2.30 from the conclusions of the two preceding lemmas and
the simple-place estimate. In particular, the same formula handles constant u. -/
theorem recovery_correct {p Q : ℕ} [Fact p.Prime] [CharP k p] [Finite k]
    (hpQ : IsPower p Q) (hQ : 25 ≤ Q)
    {C : EFormula (Fin 1)} {Ψ : EFormula (Fin 3)}
    (hC : ∀ a : RatFunc k, C.Realize ![a] ↔ IsConstant a)
    (classes : RecoveryClasses p Q Ψ k) (x u : RatFunc k) :
    (recoveryFormula p Q C Ψ).Holds x u ↔ InPolyRing x u := by
  rw [recoveryFormula_iff, hC]
  have geom : RecoveryGeometry p Q k := recoveryGeometry hpQ hQ
  let R := asH0 Q u
  let v := x^(p+1) + R
  by_cases hu : IsConstant u
  · constructor
    · rintro (hx|⟨_,_,hΨ⟩)
      · exact hx.inPolyRing u
      · obtain ⟨c,hc⟩ := classes.constant _ _ _ hu hΨ
        have hv : IsConstant v := by
          by_contra hn
          exact geom.nonconstant_class v hn c hc
        have hR : IsConstant R := by
          obtain ⟨b,rfl⟩ := hu
          exact ⟨asH0 Q b, by simp [R, asH0, g]⟩
        obtain ⟨a,ha⟩ := hv
        obtain ⟨b,hb⟩ := hR
        have hx : IsConstant (x^(p+1)) := ⟨a-b, by
          have hh : x^(p+1) = RatFunc.C a - R := eq_sub_of_add_eq ha
          rw [hh, hb, map_sub]⟩
        exact (IsConstant.of_pow (Nat.succ_pos _) hx).inPolyRing u
    · exact fun hx => Or.inl (hu.of_mem_poly hx)
  · obtain ⟨P,d,hureg,hpole⟩ := geom.pole u hu
    have hgu := g_ne_zero_of_nonconstant hu (by omega : 1 < Q)
    have hv := nonconstant_at_pole (Place.one_lt_power_add hpole x)
    have hgv := g_ne_zero_of_nonconstant hv (by omega : 1 < Q)
    constructor
    · rintro (hx|⟨_,_,hΨ⟩)
      · exact hx.inPolyRing u
      · obtain ⟨f,_,_,h₀,h₁⟩ := (classes.nonconstant _ _ _ hu).mp hΨ
        have hw := nonconstant_at_pole (Place.one_lt_power_add hpole (aeval u f))
        have horbit := geom.orbit _ _ hv hw h₀ h₁
        exact InPolyRing.of_pow_eq (Nat.succ_pos _) ⟨f,rfl⟩ (rigidity_at_pole hureg hpole x f horbit)
    · rintro ⟨f,hf⟩
      refine Or.inr ⟨hgu,hgv,(classes.nonconstant _ _ _ hu).mpr ⟨f,?_,?_,?_,?_⟩⟩
      · exact hgu
      · simpa [hf] using hgv
      · simp only [hf]
        exact asEquivalent_refl _
      · simp only [hf]
        exact asEquivalent_refl _

end
end Fpt
