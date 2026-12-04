import Fpt.Section03.CharThree.SpecialPrimes
import Fpt.Section03.CharThree.QuarticGroup
import Fpt.Section03.CharThree.QuarticSplitting
import Mathlib.FieldTheory.KummerPolynomial

/-! Arithmetic specialization for the characteristic-three quartics. The
actual root permutation action is surjective, and the two distinguished
quadratic extensions have distinct square classes. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial
open scoped IntermediateField

variable {k : Type} [Field k]

theorem nonsquare_at_simple_prime {a P : k[X]} (hP : Irreducible P) (hd : P∣a) (hs : ¬P^2∣a) :
    ¬ IsSquare (algebraMap k[X] (RatFunc k) a) := by
  rintro ⟨z,hz⟩
  have hint : IsIntegral k[X] z := ⟨X^2-C a,monic_X_pow_sub_C a two_ne_zero,by simp [hz,pow_two]⟩
  obtain ⟨s,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have he : a=s^2 := (IsFractionRing.injective k[X] (RatFunc k)) (by simpa [pow_two] using hz)
  obtain ⟨t,ht⟩ := hP.prime.dvd_of_dvd_pow (he ▸ hd)
  exact hs ⟨t^2,by rw [he,ht]; ring⟩

theorem nonsquare_product_at_simple_prime {a b P : k[X]} (hP : Irreducible P) (hd : P∣a)
    (hs : ¬P^2∣a) (hb : ¬P∣b) :
    ¬IsSquare (algebraMap k[X] (RatFunc k) (a*b)) := by
  apply nonsquare_at_simple_prime hP (dvd_mul_of_dvd_left hd b)
  obtain ⟨s,rfl⟩ := hd
  intro h
  have hprod : P ∣ s*b := (mul_dvd_mul_iff_left hP.ne_zero).1 (by simpa only [mul_assoc,pow_two] using h)
  obtain ⟨t,ht⟩ := (hP.prime.dvd_mul.mp hprod).resolve_right hb
  exact hs ⟨t,by rw [ht]; ring⟩

/-- The faithful action of the Galois group on the actual roots, in its
own splitting field. -/
def FullRootAction {F : Type} [Field F] (f : F[X]) : Prop :=
  letI : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  Function.Bijective (Polynomial.Gal.galActionHom f f.SplittingField)

theorem sqrt_fixing_index {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] {a : F} (hn : ¬IsSquare a) {s : E} (hs : s^2=algebraMap F E a) :
    F⟮s⟯.fixingSubgroup.index=2 := by
  have hiq : Irreducible ((X:F[X])^2-C a) :=
    (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).2 (fun b h => hn ⟨b,by rw [← h,pow_two]⟩)
  have hqs : aeval s ((X:F[X])^2-C a)=0 := by simp [hs]
  have hminq := minpoly.eq_of_irreducible_of_monic hiq hqs (monic_X_pow_sub_C a two_ne_zero)
  rw [← IntermediateField.finrank_eq_fixingSubgroup_index,IntermediateField.adjoin.finrank (IsIntegral.of_finite F s),
    ← hminq,natDegree_X_pow_sub_C]

private theorem full_quartic_of_irreducible {F : Type} [Field F] [CharP F 3] {a : F} (ha : a≠0)
    (hn : ¬IsSquare a) (hirr : Irreducible (reciprocalPolynomial a))
    (hres : Irreducible (cubicResolvent a)) : FullRootAction (reciprocalPolynomial a) := by
  classical
  let f := reciprocalPolynomial a
  let E := f.SplittingField
  have hsep : f.Separable := reciprocal_separable ha
  let : IsGalois F E := IsGalois.of_separable_splitting_field hsep
  let : Fact ((f.map (algebraMap F E)).Splits) := ⟨SplittingField.splits f⟩
  let ρ := Polynomial.Gal.galActionHom f E
  have hρ : Function.Injective ρ := Polynomial.Gal.galActionHom_injective f E
  let e : f.Gal ≃* ρ.range := MonoidHom.ofInjective hρ
  let a' := algebraMap F E a
  have ha' : a'≠0 := by simpa [a'] using (algebraMap F E).injective.ne ha
  have hsplit : (reciprocalPolynomial a').Splits := by
    have h := SplittingField.splits f
    change (Polynomial.map (algebraMap F E) (X^4+X^3+C a)).Splits at h
    simpa only [reciprocalPolynomial,a',Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C] using h
  obtain ⟨⟨u,_,hu,_,_⟩,s,hs⟩ := resolvent_roots_and_square_of_split ha' hsplit
  have hcu : (cubicResolvent a).aeval u=0 := by
    simpa [cubicResolvent,a',IsRoot.def] using hu
  have hmin := minpoly.eq_of_irreducible_of_monic hres hcu (cubicResolvent_monic a)
  have h3 : 3 ∣ Module.finrank F E := by
    have hdvd := minpoly.degree_dvd (IsIntegral.of_finite F u)
    rw [← hmin,cubicResolvent_degree] at hdvd
    exact hdvd
  have h4 : 4 ∣ Module.finrank F E := by
    have hdvd := hirr.natDegree_dvd_finrank (SplittingField.splits f)
    simpa only [reciprocal_natDegree] using hdvd
  let T := F⟮s⟯
  have hind : T.fixingSubgroup.index=2 := sqrt_fixing_index hn (by simpa only [pow_two] using hs.symm)
  have hec : Nat.card ρ.range=Module.finrank F E :=
    (Nat.card_congr e.toEquiv).symm.trans (Polynomial.Gal.card_of_separable hsep)
  have hcard : Fintype.card (f.rootSet E)=4 :=
    (card_rootSet_eq_natDegree hsep (SplittingField.splits f)).trans (reciprocal_natDegree a)
  have hfull := quartic_subgroup_eq_top hcard ρ.range (hec ▸ h3) (hec ▸ h4)
    ⟨T.fixingSubgroup.map e.toMonoidHom,(T.fixingSubgroup.index_map_equiv e).trans hind⟩
  exact ⟨hρ,MonoidHom.range_eq_top.1 hfull⟩

/-- A single simple sign prime already forces the full S₄ action. -/
theorem full_quartic_at_sign_prime [CharP k 3] {l P : k[X]} (hP : Irreducible P) (hsep : P.Separable)
    (hd : P ∣ A l) (hs : ¬P^2 ∣ A l) :
    FullRootAction (reciprocalPolynomial (algebraMap k[X] (RatFunc k) (A l))) := by
  have ha : A l≠0 := fun h => hs (h ▸ dvd_zero _)
  apply full_quartic_of_irreducible (by simpa using (IsFractionRing.injective k[X] (RatFunc k)).ne ha)
    (nonsquare_at_simple_prime hP hd hs)
  · exact reciprocal_irreducible hP hsep hd hs
  · exact resolvent_irreducible hP hd hs

end
end Fpt.CharThree
