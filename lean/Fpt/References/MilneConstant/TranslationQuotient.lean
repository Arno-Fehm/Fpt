import Fpt.References.MilneConstant.TranslationRelation
import Fpt.References.MilneConstant.QuotientProjective
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! The quotient of an abelian variety by a finite flat subgroup scheme.
The quotient is constructed over the ground field itself. -/
namespace Fpt.MilneConstant.TateGraph
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe u v
noncomputable section

section UnderlyingRelation
variable {C : Type u} [Category.{v} C] {S T : C} {R A : Over S} (s t : R ⟶ A)

private theorem base_eq_of_endpoints {x y : T ⟶ R.left} (e : x ≫ s.left=y ≫ t.left) :
    x ≫ R.hom=y ≫ R.hom := by
  calc x ≫ R.hom = (x ≫ s.left) ≫ A.hom := by simp
       _ = (y ≫ t.left) ≫ A.hom := by rw [e]
       _ = y ≫ R.hom := by simp

private theorem underlying_rel_mono
    (mono : ∀ {V : Over S} (a b : V ⟶ R), a ≫ s=b ≫ s → a ≫ t=b ≫ t → a=b)
    {T : C} (x y : T ⟶ R.left) (es : x ≫ s.left=y ≫ s.left) (et : x ≫ t.left=y ≫ t.left) : x=y := by
  let V := Over.mk (x ≫ R.hom)
  let a : V ⟶ R := Over.homMk x rfl
  let b : V ⟶ R := Over.homMk y (base_eq_of_endpoints s s es.symm)
  have eq := mono a b (by ext; exact es) (by ext; exact et)
  exact congrArg (fun z : V ⟶ R => z.left) eq

private theorem underlying_rel_equivalence
    (rel : ∀ V : Over S, Equivalence fun x y : V ⟶ A => ∃ a : V ⟶ R, a ≫ s=x ∧ a ≫ t=y) (T : C) :
    Equivalence fun x y : T ⟶ A.left => ∃ a : T ⟶ R.left, a ≫ s.left=x ∧ a ≫ t.left=y := by
  have left {V : Over S} {x y : V ⟶ A}
      (h : ∃ a : V ⟶ R, a ≫ s=x ∧ a ≫ t=y) :
      ∃ a : V.left ⟶ R.left, a ≫ s.left=x.left ∧ a ≫ t.left=y.left := by
    obtain ⟨a,rfl,rfl⟩ := h; exact ⟨a.left,rfl,rfl⟩
  constructor
  · intro x
    let a : Over.mk (x ≫ A.hom) ⟶ A := Over.homMk x rfl
    exact left ((rel _).refl a)
  · rintro x y ⟨a,rfl,rfl⟩
    let r : Over.mk (a ≫ R.hom) ⟶ R := Over.homMk a rfl
    exact left ((rel _).symm (show ∃ z, z ≫ s=r ≫ s ∧ z ≫ t=r ≫ t from ⟨r,rfl,rfl⟩))
  · rintro x y z ⟨a,rfl,rfl⟩ ⟨b,hb,rfl⟩
    let V := Over.mk (a ≫ R.hom)
    let r : V ⟶ R := Over.homMk a rfl
    let r' : V ⟶ R := Over.homMk b (base_eq_of_endpoints s t hb)
    have mid : r' ≫ s=r ≫ t := by ext; exact hb
    exact left ((rel V).trans (show ∃ w, w ≫ s=r ≫ s ∧ w ≫ t=r ≫ t from ⟨r,rfl,rfl⟩)
      (show ∃ w, w ≫ s=r ≫ t ∧ w ≫ t=r' ≫ t from ⟨r',mid,rfl⟩))
end UnderlyingRelation

/-- For a finite locally free closed subgroup `H ↪ A` of an abelian variety,
the quotient exists as a scheme over the field. Its finite faithfully flat
projection has kernel pair `H × A ⇉ A` given by projection and translation. -/
theorem finite_subgroup_quotient {k : Type u} [Field k] (A H : Over (Spec (.of k)))
    [GrpObj A] [IsAbelianVariety A] [GrpObj H]
    [IsFinite H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (i : H ⟶ A) [Mono i] [IsMonHom i] :
    ∃ (B : Over (Spec (.of k))) (q : A ⟶ B) (h : (snd H A).left ≫ q.left=(translateBy i).left ≫ q.left),
      IsFinite q.left ∧ Flat q.left ∧ LocallyOfFinitePresentation q.left ∧ Surjective q.left ∧
      IsPullback (snd H A).left (translateBy i).left q.left q.left ∧ Nonempty (IsColimit (Cofork.ofπ q.left h)) := by
  have : IsFinite (snd H A).left := by rw [Over.snd_left]; infer_instance
  have : Flat (snd H A).left := by rw [Over.snd_left]; infer_instance
  have : LocallyOfFinitePresentation (snd H A).left := by rw [Over.snd_left]; infer_instance
  have : IsIso (translationShear i).hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (translationShear i)).hom)
  have : IsFinite (translateBy i).left := by rw [translateBy_eq,Over.comp_left]; infer_instance
  have : Flat (translateBy i).left := by rw [translateBy_eq,Over.comp_left]; infer_instance
  have : LocallyOfFinitePresentation (translateBy i).left := by rw [translateBy_eq,Over.comp_left]; infer_instance
  exact abelian_finite_relation_quotient A _ _ ((Over.w _).trans (Over.w _).symm)
    (underlying_rel_mono _ _ (translationRelation_mono i)) (underlying_rel_equivalence _ _ (translationRelation_equivalence i))

end
end Fpt.MilneConstant.TateGraph
