import Fpt.References.MilneConstant.TranslationQuotient
import Mathlib.AlgebraicGeometry.PullbackCarrier
import WeilConjectures.AlgebraicGeometry.FormallyUnramifiedSections

/-! The disjoint open cover of a geometric translation relation by the graphs of its
rational subgroup points. -/
namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u

noncomputable section

variable {k : Type u} [Field k] {H X : Scheme.{u}}

/-- Sections of the structure morphism over the ground field. -/
abbrev RationalSection (f : H ⟶ Spec (.of k)) := {s : Spec (.of k) ⟶ H // s ≫ f = 𝟙 _}

variable (f : H ⟶ Spec (.of k))

section RationalSections
variable [Etale f]
instance (s : RationalSection f) : IsOpenImmersion s.val :=
  FormallyUnramified.isOpenImmersion_of_comp_eq_id f s.val s.property

theorem finite_rationalSection [IsFinite f] : Finite (RationalSection f) := by
  let x : Spec (.of k) := IsLocalRing.closedPoint k
  have hfiber : (f ⁻¹' ({x} : Set (Spec (.of k)))) = Set.univ := by
    ext y
    simp [Subsingleton.elim (f y) x]
  have hfinite := f.finite_preimage_singleton x
  rw [hfiber, Set.finite_univ_iff] at hfinite
  let : Finite H := hfinite
  refine Finite.of_injective (fun s : RationalSection f => s.val x) ?_
  intro s t h
  exact Subtype.ext
    (FormallyUnramified.eq_of_comp_eq_id_of_apply_eq f s.property t.property h)

theorem rationalSection_disjoint :
    Pairwise fun s t : RationalSection f => Disjoint (Set.range s.val) (Set.range t.val) := by
  intro s t hst
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hst (Subtype.ext
    (FormallyUnramified.eq_of_comp_eq_id_of_apply_eq f s.property t.property hy.symm))

theorem rationalSection_covers [IsAlgClosed k] (h : H) :
    ∃ s : RationalSection f, h ∈ Set.range s.val := by
  obtain ⟨s, hs, hh⟩ := FormallyUnramified.exists_comp_eq_id_of_isAlgClosed f h
  exact ⟨⟨s, hs⟩, hh⟩

/-- The rational sections give an open cover by copies of the spectrum of the ground field. -/
def rationalSectionCover [IsAlgClosed k] : H.OpenCover :=
  Scheme.Cover.mkOfCovers (RationalSection f) (fun _ => Spec (.of k)) Subtype.val
    (rationalSection_covers f)

instance [IsAlgClosed k] [IsFinite f] : Finite (rationalSectionCover f).I₀ :=
  finite_rationalSection f

end RationalSections

variable {f} (p : X ⟶ Spec (.of k))

/-- The section after base change to an arbitrary scheme over the field. -/
def baseChangedSection (s : RationalSection f) : X ⟶ pullback f p :=
  pullback.lift (p ≫ s.val) (𝟙 X) (by simp [Category.assoc, s.property])

@[reassoc (attr := simp)]
lemma baseChangedSection_fst (s : RationalSection f) :
    baseChangedSection p s ≫ pullback.fst f p = p ≫ s.val :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma baseChangedSection_snd (s : RationalSection f) :
    baseChangedSection p s ≫ pullback.snd f p = 𝟙 X :=
  pullback.lift_snd _ _ _

instance [Etale f] (s : RationalSection f) : IsOpenImmersion (baseChangedSection p s) :=
  FormallyUnramified.isOpenImmersion_of_comp_eq_id (pullback.snd f p) _
    (baseChangedSection_snd p s)

lemma range_baseChangedSection (s : RationalSection f) :
    Set.range (baseChangedSection p s) = pullback.fst f p ⁻¹' Set.range s.val := by
  let g := pullback.map (𝟙 (Spec (.of k))) p f p s.val (𝟙 X) (𝟙 _)
    (by simpa using s.property.symm) (by simp)
  have hg : pullback.snd (𝟙 _) p ≫ baseChangedSection p s = g := by
    apply pullback.hom_ext
    · have hcondition : pullback.fst (𝟙 _) p = pullback.snd (𝟙 _) p ≫ p := by
        simpa only [Category.comp_id] using
          (pullback.condition (f := 𝟙 (Spec (.of k))) (g := p))
      simp [g, hcondition, Category.assoc]
    · simp [g]
  have hsurj : Function.Surjective (pullback.snd (𝟙 _) p) :=
    (ConcreteCategory.bijective_of_isIso (pullback.snd (𝟙 _) p).base).2
  calc
    Set.range (baseChangedSection p s) =
        Set.range (pullback.snd (𝟙 _) p ≫ baseChangedSection p s) := by
          rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq,
            Set.image_univ]
    _ = _ := by
      rw [hg]
      simp [g, AlgebraicGeometry.Scheme.Pullback.range_map]

theorem baseChangedSection_disjoint [Etale f] :
    Pairwise fun s t : RationalSection f =>
      Disjoint (Set.range (baseChangedSection p s)) (Set.range (baseChangedSection p t)) := by
  intro s t hst
  rw [range_baseChangedSection, range_baseChangedSection]
  exact (rationalSection_disjoint f hst).preimage _

theorem baseChangedSection_covers [IsAlgClosed k] [Etale f]
    (x : (pullback f p : Scheme.{u})) :
    ∃ s : RationalSection f, x ∈ Set.range (baseChangedSection p s) := by
  obtain ⟨s, hs⟩ := rationalSection_covers f (pullback.fst f p x)
  exact ⟨s, by rwa [range_baseChangedSection]⟩

section Translation

variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A) {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)

/-- The constant morphism from the source to the given subgroup point. -/
def constantSubgroupPoint (s : RationalSection H.hom) : A ⟶ H :=
  Over.homMk (A.hom ≫ s.val) (by simp [Category.assoc, s.property])

/-- Right translation by the image of the specified rational subgroup point. -/
def translateBySection (s : RationalSection H.hom) : A ⟶ A :=
  𝟙 A * (constantSubgroupPoint (A := A) s ≫ i)

/-- The graph in the quotient kernel pair obtained by translating by a rational subgroup point. -/
def quotientTranslationGraph (s : RationalSection H.hom) :
    A.left ⟶ pullback q.left q.left :=
  baseChangedSection A.hom s ≫ ker.isoPullback.hom

omit [GrpObj H] in
@[reassoc (attr := simp)]
lemma quotientTranslationGraph_fst (s : RationalSection H.hom) :
    quotientTranslationGraph i ker s ≫ pullback.fst q.left q.left = 𝟙 _ := by
  rw [quotientTranslationGraph, Category.assoc, ker.isoPullback_hom_fst, Over.snd_left]
  exact baseChangedSection_snd A.hom s

@[reassoc (attr := simp)]
lemma quotientTranslationGraph_snd (s : RationalSection H.hom) :
    quotientTranslationGraph i ker s ≫ pullback.snd q.left q.left =
      (translateBySection i s).left := by
  let a : A ⟶ H ⊗ A := CartesianMonoidalCategory.lift (constantSubgroupPoint s) (𝟙 A)
  have ha : a.left = baseChangedSection A.hom s := by
    dsimp only [a]
    rw [Over.lift_left]
    rfl
  have ht : a ≫ translateBy i = translateBySection i s := by
    dsimp only [a, translateBySection]
    rw [comp_translateBy, lift_fst, lift_snd]
  rw [quotientTranslationGraph, Category.assoc, ker.isoPullback_hom_snd, ← ha,
    ← Over.comp_left, ht]

variable [Etale H.hom]

instance (s : RationalSection H.hom) : IsOpenImmersion (quotientTranslationGraph i ker s) := by
  delta quotientTranslationGraph
  infer_instance

omit [GrpObj H] in
theorem quotientTranslationGraph_disjoint :
    Pairwise fun s t : RationalSection H.hom =>
      Disjoint (Set.range (quotientTranslationGraph i ker s))
        (Set.range (quotientTranslationGraph i ker t)) := by
  intro s t hst
  have hinj : Function.Injective ker.isoPullback.hom :=
    (ConcreteCategory.bijective_of_isIso ker.isoPullback.hom.base).1
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have heq : baseChangedSection A.hom t y = baseChangedSection A.hom s x :=
    hinj (by simpa only [quotientTranslationGraph, Scheme.Hom.comp_apply] using hy)
  exact Set.disjoint_left.mp (baseChangedSection_disjoint A.hom hst) ⟨x, rfl⟩ ⟨y, heq⟩

omit [GrpObj H] in
theorem quotientTranslationGraph_covers [IsAlgClosed k]
    (x : (pullback q.left q.left : Scheme.{u})) :
    ∃ s : RationalSection H.hom, x ∈ Set.range (quotientTranslationGraph i ker s) := by
  obtain ⟨s, y, hy⟩ := baseChangedSection_covers A.hom (ker.isoPullback.inv x)
  refine ⟨s, y, ?_⟩
  rw [quotientTranslationGraph, Scheme.Hom.comp_apply, hy,
    ← Scheme.Hom.comp_apply, ker.isoPullback.inv_hom_id]
  rfl

/-- The open cover of the quotient kernel pair by rational translation graphs. -/
def quotientTranslationGraphCover [IsAlgClosed k] : (pullback q.left q.left).OpenCover :=
  Scheme.Cover.mkOfCovers (RationalSection H.hom) (fun _ => A.left)
    (quotientTranslationGraph i ker) (quotientTranslationGraph_covers i ker)

instance [IsAlgClosed k] [IsFinite H.hom] : Finite (quotientTranslationGraphCover i ker).I₀ :=
  finite_rationalSection H.hom

end Translation

end

end Fpt.MilneConstant.TateGraph
