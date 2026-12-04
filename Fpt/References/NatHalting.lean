import Fpt.References.ComputablePresentation
import Fpt.References.MatiyasevichRobinsonDavisPutnam
import Mathlib.Computability.Halting

/-! The one-dimensional halting predicate on numerical codes and its
fixed arithmetic formula. Encoding a program is the computable input
transformation in the reductions of Denef and Section 1. -/
namespace Fpt.NatHalting
noncomputable section
open Encodable Nat.Partrec

def haltingSet (x : Fin 1 → ℕ) : Prop := ∃ c : Code, encode c = x 0 ∧ (c.eval 0).Dom

theorem haltingSet_re : REPred haltingSet := by
  let P (x : Fin 1 → ℕ) (w : Code × ℕ) := encode w.1 = x 0 ∧ (Code.evaln w.2 w.1 0).isSome
  have hp : PrimrecPred (fun v : (Fin 1 → ℕ) × (Code × ℕ) => P v.1 v.2) := by
    have e : Primrec (fun v : (Fin 1 → ℕ) × (Code × ℕ) => Code.evaln v.2.2 v.2.1 0) :=
      Code.primrec_evaln.comp (((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)).pair (Primrec.const 0))
    exact (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fin_app.comp Primrec.fst (Primrec.const 0))).and
      (Primrec.eq.comp (Primrec.option_isSome.comp e) (Primrec.const true))
  apply (re_exists_decidable P hp.computablePred).of_eq
  intro x
  constructor
  · rintro ⟨⟨c,n⟩,hc,he⟩
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp he
    exact ⟨c,hc,(Code.evaln_sound (show r ∈ Code.evaln n c 0 from hr)).1⟩
  · rintro ⟨c,hc,he⟩
    obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp he
    obtain ⟨n,hn⟩ := Code.evaln_complete.mp hv
    exact ⟨(c,n),hc,Option.isSome_iff_exists.mpr ⟨v,hn⟩⟩

theorem halting_formula : ∃ θ : PPV.PositiveFormula (Fin 1), ∀ (p : ℕ), 1<p → ∀ c : Code,
    θ.Realize p (fun _ => encode c) ↔ (c.eval 0).Dom := by
  obtain ⟨θ,hθ⟩ := DPRM.positive_of_dioph ((Hilbert10.dioph_iff_rePred _).mpr haltingSet_re)
  refine ⟨θ,?_⟩
  intro p hp c
  apply (hθ p hp _).trans
  change (∃ d : Code, encode d=encode c ∧ (d.eval 0).Dom) ↔ (c.eval 0).Dom
  simp [encode_injective.eq_iff]

end
end Fpt.NatHalting
