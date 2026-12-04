import Fpt.References.PoonenStoll.BrauerEvaluation

/-! Pullback of a global/local Brauer row to a common diagram preserves
each local constant. Thus a theorem-of-the-square identity on the Picard
boundaries suffices for first-variable additivity of the invariant sum. -/

namespace Fpt.PoonenStoll.BrauerDiagram
noncomputable section
attribute [local instance] Classical.decEq
set_option quotPrecheck false
open scoped DirectSum
variable {C F P M N V T : Type*} [AddCommGroup C] [AddCommGroup F] [AddCommGroup P]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
  {Cv Fv Mv : V → Type*} [∀ v, AddCommGroup (Cv v)] [∀ v, AddCommGroup (Fv v)] [∀ v, AddCommGroup (Mv v)]

/-- Pullback global and local function classes along the same map of
torsors, with the identity map on the local constants. -/
structure Pullback (d : BrauerDiagram C F P Cv Fv T) (e : BrauerDiagram C M N Cv Mv T) where
  functions : F →+ M
  principals : P →+ N
  localFunctions (v : V) : Fv v →+ Mv v
  principal_commutes (f : F) : e.principal (functions f) = principals (d.principal f)
  local_commutes (v : V) (f : F) : e.restrictFunction v (functions f) = localFunctions v (d.restrictFunction v f)
  constants (v : V) (c : Cv v) : localFunctions v (d.localConstant v c) = e.localConstant v c

variable {d : BrauerDiagram C F P Cv Fv T} {e : BrauerDiagram C M N Cv Mv T} (p : Pullback d e)

theorem Pullback.isLift {x : P} {f : F} {c : ⨁ v, Cv v} (h : d.IsLift x f c) :
    e.IsLift (p.principals x) (p.functions f) c := by
  refine ⟨(p.principal_commutes f).trans (congrArg p.principals h.1), fun v => ?_⟩
  rw [← p.constants, h.2, ← p.local_commutes]

def Pullback.onDomain : d.domain →+ e.domain :=
  (p.principals.comp d.domain.subtype).codRestrict _ fun x => by
    obtain ⟨f,c,h⟩ := x.property
    exact ⟨_,_,p.isLift h⟩

theorem Pullback.evaluation (inv : e.invariant = d.invariant) (x : d.domain) :
    e.evaluation (p.onDomain x) = d.evaluation x := by
  obtain ⟨f,c,h⟩ := x.property
  exact (e.evaluation_eq_of_lift _ (p.isLift h)).trans
    ((congrArg (fun i => DirectSum.toAddMonoid i c) inv).trans (d.evaluation_eq_of_lift x h).symm)

/-- Transport to a common diagram identifies the sum of two evaluations when the three principal classes add there. -/
theorem sum_add_of_lifts {u v w : N} {f g h : M} {c d s : ⨁ i, Cv i}
    (hf : e.IsLift u f c) (hg : e.IsLift v g d) (hh : e.IsLift w h s) (square : w = u + v) :
    DirectSum.toAddMonoid e.invariant s = DirectSum.toAddMonoid e.invariant c + DirectSum.toAddMonoid e.invariant d := by
  subst w
  exact (e.sum_eq_of_lifts hh (hf.add e hg)).trans (map_add _ _ _)

theorem sum_add_of_lifts_with (i : ∀ v, Cv v →+ T) (inv : e.invariant = i)
    {u v w : N} {f g h : M} {c d s : ⨁ j, Cv j}
    (hf : e.IsLift u f c) (hg : e.IsLift v g d) (hh : e.IsLift w h s) (square : w = u + v) :
    DirectSum.toAddMonoid i s = DirectSum.toAddMonoid i c + DirectSum.toAddMonoid i d := by
  subst i
  exact sum_add_of_lifts hf hg hh square

end
end Fpt.PoonenStoll.BrauerDiagram

