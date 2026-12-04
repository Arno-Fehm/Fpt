import Fpt.Section01.ExistentialRank
import Fpt.Section01.FrobeniusConsequences
import Fpt.Section01.NamedParameter
import Fpt.Section01.PolynomialTheoryReduction
import Fpt.References.DemeyerTheorem
import Fpt.References.Denef
import Fpt.References.PastenListability
import Mathlib.FieldTheory.PrimitiveElement

/-! Section 1.1. Consequences of the uniform polynomial-ring definition.
The polynomial-ring DPRM theorem used here is proved independently in the
Demeyer reference modules. -/
namespace Fpt
noncomputable section

/-- Corollary 1.3. Given a field generator α, the named language has exactly
the computably enumerable sets, and the pure language additionally requires
preservation by every field endomorphism. -/
theorem finite_field_dprm {p n : ℕ} [Fact p.Prime] {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Finite k] [CharP k p] [Algebra (ZMod p) k] [Primcodable k]
    (a : k) (ha : IntermediateField.adjoin (ZMod p) ({a} : Set k) = ⊤)
    (s : (Fin n → RatFunc k) → Prop) :
    (NamedDef (ParameterElimination.params a) s ↔ RationalCodes.presentation.CE s) ∧
    (ExDef s ↔ RationalCodes.presentation.CE s ∧ EndInvariant s) := by
  let := Fintype.ofFinite k
  let hd := Demeyer.polynomialDPRM p
  exact ⟨dprm_with_names h hd a ha s,dprm_without_names h hd a ha s⟩

/-- The presentation-independent version of Corollary 1.3. Generating κ
as a field is expressed by subfield closure. The conclusion quantifies over
Pasten's listable presentations and requires no coding structure on κ. -/
theorem finite_field_dprm_intrinsic {p n : ℕ} [Fact p.Prime] {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Finite k] [CharP k p] (a : k) (gen : Subfield.closure ({a} : Set k) = ⊤)
    (s : (Fin n → RatFunc k) → Prop) :
    (NamedDef (ParameterElimination.params a) s ↔ Pasten.TotallyListable s) ∧
    (ExDef s ↔ Pasten.TotallyListable s ∧ EndInvariant s) := by
  let := Fintype.ofFinite k
  let : Primcodable k := Primcodable.ofEquiv _ (Fintype.equivFin k)
  let : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  let E := IntermediateField.adjoin (ZMod p) ({a} : Set k)
  have he : Subfield.closure ({a} : Set k) ≤ E.toSubfield := Subfield.closure_le.mpr (IntermediateField.subset_adjoin _ _)
  have hgen : E = ⊤ := by
    rw [gen] at he
    exact top_le_iff.mp (fun x _ => he (show x ∈ (⊤ : Subfield k) from trivial))
  rw [Pasten.totallyListable_iff]
  exact finite_field_dprm h k a hgen s

/-- Corollary 1.4. The bound is chosen before the arity and the set. -/
theorem finite_field_existential_rank {p : ℕ} [Fact p.Prime] {φ : BinaryFormula} (h : DefinesPolyRing p φ)
    (k : Type) [Field k] [Finite k] [CharP k p] :
    ∃ N : ℕ, ∀ n : ℕ, ∀ s : (Fin n → RatFunc k) → Prop,
      NamedDef (id : RatFunc k → RatFunc k) s → RankAtMost N s := by
  let := Fintype.ofFinite k
  let : Primcodable k := Primcodable.ofEquiv _ (Fintype.equivFin k)
  let : Algebra (ZMod p) k := (ZMod.castHom (dvd_refl p) k).toAlgebra
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) k
  exact finite_existential_rank h (Demeyer.polynomialDPRM p) k a ha

end
end Fpt
