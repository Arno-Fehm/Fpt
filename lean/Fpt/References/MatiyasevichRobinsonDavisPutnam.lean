import Hilbert10.DPRM
import Fpt.References.DPRM

/-! Proposition 2.16. The Hilbert10 project proves semantic DPRM on tuples of
naturals. The Pheidas interpretation replaces multiplication by the explicit
positive existential predicate in the language with p-divisibility. -/
namespace Fpt.DPRM

theorem positive_of_rePred {n : ℕ} {S : (Fin n → ℕ) → Prop} (h : REPred S) :
    ∃ f : PPV.PositiveFormula (Fin n), ∀ p, 1 < p → ∀ v, f.Realize p v ↔ S v :=
  positive_of_dioph ((Hilbert10.dioph_iff_rePred S).mpr h)

end Fpt.DPRM
