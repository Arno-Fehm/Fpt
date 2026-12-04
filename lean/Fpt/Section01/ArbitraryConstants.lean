import Fpt.Section01.Relativization
import Fpt.Section01.NamedParameter
import Fpt.References.RationalSpecialization

/-! The passage in Corollary 1.6 from all finite constant fields to every
positive-characteristic field. The formula may mention the generator t.
The backward implication uses specialization of rational-function witnesses. -/
namespace Fpt
open MvPolynomial
noncomputable section

private def generatorNorm : SingleEquation.Norm (Fin 1) :=
  X (.inl 0)^2 - X (.inr 0)*X (.inl 1)^2

private theorem generatorNorm_ok (k : Type) [Field k] :
    SingleEquation.Anisotropic generatorNorm (fun _ => RatFunc.X : Fin 1 → RatFunc k) := by
  intro a b
  convert (quadraticNorm_anisotropic (0 : RatFunc k) a b) using 1
  simp [generatorNorm,quadraticNorm]

theorem specialize_named_sentence {p : ℕ} [Fact p.Prime] (F : Type) [Field F] [CharP F p]
    [Algebra (ZMod p) F] (ψ : EFormula (Fin 1))
    (h : ψ.Realize (fun _ => RatFunc.X : Fin 1 → RatFunc F)) :
    ∃ K : Specialization.FiniteFieldModel p, ψ.Realize (fun _ => RatFunc.X : Fin 1 → RatFunc K.carrier) := by
  let e := SingleEquation.compress generatorNorm ψ
  have he : e.Holds (fun _ => RatFunc.X : Fin 1 → RatFunc F) :=
    (SingleEquation.compress_iff generatorNorm ψ _ (generatorNorm_ok F)).mpr h
  obtain ⟨K,hK⟩ := Specialization.equation (p := p) F e he
  exact ⟨K,(SingleEquation.compress_iff generatorNorm ψ _ (generatorNorm_ok K.carrier)).mp hK⟩

/-- Any fixed existential sentence true or false uniformly over all finite
constant fields has the same truth value over arbitrary extensions. -/
theorem transfer_named_sentence {p : ℕ} [Fact p.Prime] (ψ : EFormula (Fin 1)) (s : Prop)
    (hfin : ∀ (k : Type) [Field k] [Finite k] [CharP k p],
      ψ.Realize (fun _ => RatFunc.X : Fin 1 → RatFunc k) ↔ s)
    (F : Type) [Field F] [CharP F p] [Algebra (ZMod p) F] :
    ψ.Realize (fun _ => RatFunc.X : Fin 1 → RatFunc F) ↔ s := by
  constructor
  · intro h
    obtain ⟨K,hK⟩ := specialize_named_sentence F ψ h
    exact (hfin K.carrier).mp hK
  · intro h
    let s := liftConstants (algebraMap (ZMod p) F)
    have hh := ψ.map_realize s s.injective ((hfin (ZMod p)).mpr h)
    simpa [s,Function.comp_def] using hh

/-- The paper's relativized interpretation works in every positive
characteristic field as soon as its polynomial-ring version works uniformly
in the finite constant fields. -/
theorem transfer_polynomial_interpretation {p : ℕ} [Fact p.Prime] {φ : BinaryFormula}
    (hmain : DefinesPolyRing p φ) (ψ : EFormula (Fin 1)) (s : Prop)
    (hfin : ∀ (k : Type) [Field k] [Finite k] [CharP k p],
      ψ.Realize (fun _ => Polynomial.X : Fin 1 → Polynomial k) ↔ s)
    (F : Type) [Field F] [CharP F p] [Algebra (ZMod p) F] :
    (Relativization.named φ ψ).Realize (fun _ => RatFunc.X : Fin 1 → RatFunc F) ↔ s := by
  apply transfer_named_sentence _ s _ F
  intro k _ _ _
  exact (Relativization.polynomial_image φ ψ RatFunc.X RatFunc.transcendental_X
    (fun z => hmain k z RatFunc.X)).trans (hfin k)

end
end Fpt
