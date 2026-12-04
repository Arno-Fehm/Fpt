import Fpt.References.PPVPolynomial
import Fpt.References.FractionInterpretation
import Fpt.References.DDFRank
import Fpt.Section02.Frobenius

/-! The directed Frobenius relation used by the polynomial-ring
interpretation of Pasten–Pheidas–Vidaux, Theorem 4.2, in the finite-field
case. A separating parameter selects the forward direction of its own
Artin–Schreier orbit. The simultaneous tests then select the forward
direction for arbitrary field inputs, including constants. -/
namespace Fpt.PPV
noncomputable section
variable {p Q : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]

/-- A separating element cannot have a nontrivial Frobenius predecessor. -/
theorem separating_symFrob_iff (hQp : IsPower p Q) (hQ : 25≤Q)
    {u : RatFunc k} (hu : ¬HasRootAtDepth p u 1) (w : RatFunc k) :
    (symFrobFormula p Q).Holds u w ↔ FrobOrbit p u w := by
  rw [symFrobFormula_realize]
  refine ⟨fun h => ?_,fun h => h.asTests Q⟩
  have hun := separating_nonconstant hu
  have hwn : ¬IsConstant w := fun hw => hun ((symFrobTests_mixed hQp (by omega) h).mpr hw)
  rcases asTests_imply_orbit hun hwn hQp hQ h.1 h.2 with h | ⟨j,he⟩
  · exact h
  · cases j with
    | zero => simp only [pow_zero,pow_one] at he; exact he ▸ FrobOrbit.refl p u
    | succ j =>
      exact False.elim (hu ⟨w^(p^j),by rw [pow_one,←pow_mul,←pow_succ,←he]⟩)

def namedFieldFrobenius (p : ℕ) : EFormula (Fin 3) :=
  let S := symFrobFormula p (p^25)
  orientFormula S S

theorem namedFieldFrobenius_separating {u : RatFunc k} (hu : ¬HasRootAtDepth p u 1) (a b : RatFunc k) :
    (namedFieldFrobenius p).Realize ![a,b,u] ↔ FrobOrbit p a b := by
  have hQp : IsPower p (p^25) := ⟨25,rfl⟩
  have hQ : 25≤p^25 := (Nat.lt_pow_self hp.out.one_lt).le
  exact orientFormula_orbit _ hQp hQ (separating_nonconstant hu)
    (separating_symFrob_iff hQp hQ hu) a b

/-- The formula is chosen before the finite field of constants. -/
def DefinesNamedFieldFrobenius (p : ℕ) (F : EFormula (Fin 3)) : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (a b : RatFunc k),
    F.Realize ![a,b,RatFunc.X] ↔ FrobOrbit p a b

theorem namedFieldFrobenius_correct (p : ℕ) [hp : Fact p.Prime] :
    DefinesNamedFieldFrobenius p (namedFieldFrobenius p) := by
  intro k _ _ _ a b
  apply namedFieldFrobenius_separating _ a b
  rintro ⟨w,hw⟩
  exact DDFRank.X_not_power w hp.out.one_lt (by simpa using hw)

namespace PolynomialRing
open MvPolynomial

/-- Directed graph on the polynomial ring, with its indeterminate named
and no restrictions on the two polynomial inputs. -/
def DefinesFrobGraph (p : ℕ) (F : EFormula (Fin 3)) : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (a b : Polynomial k),
    F.Realize ![a,b,Polynomial.X] ↔ ∃ j : ℕ, b=a^(p^j)

omit hp in
theorem ringify_graph {F : EFormula (Fin 3)} (hF : DefinesNamedFieldFrobenius p F) :
    DefinesFrobGraph p (FractionInterpretation.ringify F) := by
  intro k _ _ _ a b
  let i := algebraMap (Polynomial k) (RatFunc k)
  have e : i ∘ ![a,b,Polynomial.X] = ![i a,i b,RatFunc.X] := by
    funext j
    fin_cases j <;> simp [i]
  rw [FractionInterpretation.ringify_iff,show algebraMap (Polynomial k) (RatFunc k)=i from rfl,
    e,hF k (i a) (i b)]
  apply exists_congr
  intro j
  rw [← map_pow,(RatFunc.algebraMap_injective k).eq_iff]

def namedFrobGraph (p : ℕ) : EFormula (Fin 3) :=
  FractionInterpretation.ringify (namedFieldFrobenius p)

theorem namedFrobGraph_correct (p : ℕ) [Fact p.Prime] : DefinesFrobGraph p (namedFrobGraph p) :=
  ringify_graph (namedFieldFrobenius_correct p)

def symmetric (F : EFormula (Fin 3)) : EFormula (Fin 3) :=
  F.disj (F.call ![(X 1 : Term (Fin 3)),X 0,X 2])

theorem symmetric_iff {R : Type} [CommRing R] (F : EFormula (Fin 3)) (a b t : R) :
    (symmetric F).Realize ![a,b,t] ↔ F.Realize ![a,b,t] ∨ F.Realize ![b,a,t] := by
  rw [symmetric,EFormula.realize_disj,EFormula.realize_call]
  apply or_congr_right
  apply iff_of_eq
  apply congrArg F.Realize
  funext j
  fin_cases j <;> simp

omit hp in
theorem symmetric_of_graph {F : EFormula (Fin 3)} (hF : DefinesFrobGraph p F) :
    PolynomialFrobenius p (symmetric F) := by
  intro k _ _ _ a b _ _
  rw [symmetric_iff,hF k a b,hF k b a]

theorem exists_polynomialFrobenius (p : ℕ) [Fact p.Prime] : ∃ B, PolynomialFrobenius p B :=
  ⟨symmetric (namedFrobGraph p),symmetric_of_graph (namedFrobGraph_correct p)⟩

end PolynomialRing
end
end Fpt.PPV
