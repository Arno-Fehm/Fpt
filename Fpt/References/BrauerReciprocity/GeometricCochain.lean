import Fpt.References.MilneTate.LocalHilbertStageCocycles
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Galois.GaloisClosure

/-! A finite cochain over an algebraic extension of the base has finitely
many values and only distinguishes finitely many automorphisms. Both
sets of data can be recorded in one finite Galois stage over the base. -/
namespace Fpt.BrauerReciprocity
open Fpt.PoonenStoll Fpt.MilneTate.BrauerStage IntermediateField
noncomputable section
variable {K : Type} [Field K]

variable (A : IntermediateField K (SeparableClosure K))
variable (M : FiniteGaloisIntermediateField A (SeparableClosure K))

def relativeRes : A.fixingSubgroup →* Gal(M/A) :=
  (AlgEquiv.restrictNormalHom (F:=A) (K₁:=SeparableClosure K) M).comp A.fixingSubgroupEquiv.toMonoidHom

abbrev RelativeCoeff := ↥(Rep.ofAlgebraAutOnUnits A M)

def relativeEmbed : RelativeCoeff A M →+ Brauer.Scalars K :=
  (Units.map M.val.toMonoidHom).toAdditive

theorem relativeRes_apply (g : A.fixingSubgroup) (m : M) :
    ((relativeRes A M g) m : SeparableClosure K) = g.val m :=
  (A.fixingSubgroupEquiv g).restrictNormal_commutes M m

theorem relativeEmbed_action (g : A.fixingSubgroup) (u : RelativeCoeff A M) :
    relativeEmbed A M ((Rep.ofAlgebraAutOnUnits A M).ρ (relativeRes A M g) u) =
      g.val • relativeEmbed A M u := by
  apply Units.ext
  exact relativeRes_apply A M g u.toMul.val

theorem cochain_on_base_stage (E : Stage K) (u : Gal(M/A) → RelativeCoeff A M) :
    ∃ (J : Stage K), E ≤ J ∧ ∃ f : Gal(J/K) → Coeff J,
      ∀ g : A.fixingSubgroup, embed J (f (res J g.val)) = relativeEmbed A M (u (relativeRes A M g)) := by
  classical
  obtain ⟨T,hT⟩ := (IntermediateField.essFiniteType_iff.mp
    (inferInstance : Algebra.EssFiniteType A M) : M.toIntermediateField.FG)
  let V : Set (SeparableClosure K) := Set.range (fun s : Gal(M/A) => ((u s).toMul.val : SeparableClosure K))
  let : Finite V := (Set.finite_range _).to_subtype
  let J := (E ⊔ FiniteGaloisIntermediateField.adjoin K (T : Set (SeparableClosure K))) ⊔
    FiniteGaloisIntermediateField.adjoin K V
  have inT (x : SeparableClosure K) (hx : x ∈ T) : x ∈ J.toIntermediateField :=
    (show FiniteGaloisIntermediateField.adjoin K (T : Set (SeparableClosure K)) ≤ J from
      le_trans le_sup_right le_sup_left) (FiniteGaloisIntermediateField.subset_adjoin K _ hx)
  have inV (s : Gal(M/A)) : ((u s).toMul.val : SeparableClosure K) ∈ J.toIntermediateField :=
    (show FiniteGaloisIntermediateField.adjoin K V ≤ J from le_sup_right)
      (FiniteGaloisIntermediateField.subset_adjoin K V ⟨s,rfl⟩)
  let val (s : Gal(M/A)) : J := ⟨(u s).toMul.val,inV s⟩
  let unit (s : Gal(M/A)) : Coeff J := Additive.ofMul (Units.mk0 (val s) (fun h =>
    (u s).toMul.ne_zero (M.val.injective (congrArg (fun t : J => (t : SeparableClosure K)) h))))
  have agrees (g h : A.fixingSubgroup) (e : res J g.val = res J h.val) :
      relativeRes A M g = relativeRes A M h := by
    have same : (relativeRes A M g).toAlgHom = (relativeRes A M h).toAlgHom := by
      apply algHom_ext_of_eq_adjoin A hT.symm
      intro x hx
      apply Subtype.val_injective
      change ((relativeRes A M g) _ : SeparableClosure K) = ((relativeRes A M h) _ : SeparableClosure K)
      rw [relativeRes_apply,relativeRes_apply]
      let a : J := ⟨x,inT x hx⟩
      exact (g.val.restrictNormal_commutes J a).symm.trans
        ((congrArg (fun σ : Gal(J/K) => (σ a : SeparableClosure K)) e).trans (h.val.restrictNormal_commutes J a))
    exact AlgEquiv.ext (fun x => AlgHom.congr_fun same x)
  let out (s : Gal(J/K)) := if h : ∃ g : A.fixingSubgroup, res J g.val = s then
    relativeRes A M h.choose else 1
  refine ⟨J,le_trans le_sup_left le_sup_left,fun s => unit (out s),fun g => ?_⟩
  have hg : ∃ h : A.fixingSubgroup, res J h.val = res J g.val := ⟨g,rfl⟩
  have eq : out (res J g.val) = relativeRes A M g := by
    change (if h : ∃ h : A.fixingSubgroup, res J h.val = res J g.val then _ else _) = _
    rw [dite_eq_left hg]
    exact agrees _ g hg.choose_spec
  change embed J (unit (out (res J g.val))) = _
  rw [eq]
  exact Units.ext rfl

end
end Fpt.BrauerReciprocity
