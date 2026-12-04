import Fpt.References.MilneConstant.TranslationGraphCover
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback

/-! The three projections of a chart on the Čech triple overlap for a geometric
quotient by a finite étale subgroup scheme. -/
namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

universe u

noncomputable section

variable {k : Type u} [Field k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]

/-- A rational section as a morphism from the unit of the category of schemes over the field. -/
def rationalSectionEquiv (H : Over (Spec (.of k))) :
    ((𝟙_ (Over (Spec (.of k)))) ⟶ H) ≃ RationalSection H.hom where
  toFun h := ⟨h.left, h.w⟩
  invFun h := Over.homMk h.val h.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

variable (i : H ⟶ A) {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable (sq : ChosenPullback q.left q.left)

local notation "Point" => (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H)

/-- Right translation by the image of the geometric kernel point. -/
def kernelPointTranslation (h : Point) : A ⟶ A :=
  𝟙 A * (toUnit A ≫ h ≫ i)

omit [GrpObj H] in
lemma kernelPointTranslation_eq (h : Point) :
    kernelPointTranslation i h = translateBySection i (rationalSectionEquiv H h) := by
  have hc : toUnit A ≫ h = constantSubgroupPoint (rationalSectionEquiv H h) := by
    apply Over.OverMorphism.ext
    rfl
  rw [kernelPointTranslation, translateBySection, ← Category.assoc, hc]

lemma kernelPointTranslation_comp [IsMonHom i] (h g : Point) :
    kernelPointTranslation i h ≫ kernelPointTranslation i g =
      kernelPointTranslation i (h * g) := by
  simp only [kernelPointTranslation, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    comp_toUnit, MonObj.mul_comp, _root_.mul_assoc]

/-- A double-overlap translation graph written in an arbitrary chosen pullback. -/
def chosenTranslationGraph (h : Point) : A.left ⟶ sq.pullback :=
  quotientTranslationGraph i ker (rationalSectionEquiv H h) ≫ sq.isPullback.isoPullback.inv

omit [GrpObj H] in
@[reassoc (attr := simp)]
lemma chosenTranslationGraph_p₁ (h : Point) :
    chosenTranslationGraph i ker sq h ≫ sq.p₁ = 𝟙 _ := by
  rw [chosenTranslationGraph, Category.assoc, sq.isPullback.isoPullback_inv_fst,
    quotientTranslationGraph_fst]

@[reassoc (attr := simp)]
lemma chosenTranslationGraph_p₂ (h : Point) :
    chosenTranslationGraph i ker sq h ≫ sq.p₂ = (kernelPointTranslation i h).left := by
  rw [chosenTranslationGraph, Category.assoc, sq.isPullback.isoPullback_inv_snd,
    quotientTranslationGraph_snd, kernelPointTranslation_eq]

variable (triple : ChosenPullback₃ sq sq sq)

/-- The map of pullbacks induced by the two graph inclusions over the middle vertex. -/
private def tripleGraphMap (h g : Point) :
    pullback (kernelPointTranslation i h).left (𝟙 A.left) ⟶ pullback sq.p₂ sq.p₁ :=
  pullback.map _ _ _ _ (chosenTranslationGraph i ker sq h)
    (chosenTranslationGraph i ker sq g) (𝟙 _) (by simp) (by simp)

private def tripleChartDomainIso (h : Point) :
    A.left ≅ pullback (kernelPointTranslation i h).left (𝟙 A.left) :=
  (IsPullback.id_vert (kernelPointTranslation i h).left).flip.isoPullback

/-- On the chart indexed by `(h,g)` the three points are `a`, `a i(h)`,
and `a i(h) i(g)`. -/
def tripleTranslationChart (h g : Point) : A.left ⟶ triple.pullback :=
  (tripleChartDomainIso i h).hom ≫ tripleGraphMap i ker sq h g ≫
    triple.isPullback₂.isoPullback.inv

@[reassoc (attr := simp)]
lemma tripleTranslationChart_p₁₂ (h g : Point) :
    tripleTranslationChart i ker sq triple h g ≫ triple.p₁₂ =
      chosenTranslationGraph i ker sq h := by
  simp [tripleTranslationChart, tripleGraphMap, tripleChartDomainIso]

@[reassoc (attr := simp)]
lemma tripleTranslationChart_p₂₃ (h g : Point) :
    tripleTranslationChart i ker sq triple h g ≫ triple.p₂₃ =
      (kernelPointTranslation i h).left ≫ chosenTranslationGraph i ker sq g := by
  simp [tripleTranslationChart, tripleGraphMap, tripleChartDomainIso]

@[reassoc (attr := simp)]
lemma tripleTranslationChart_p₁₃ [IsMonHom i] (h g : Point) :
    tripleTranslationChart i ker sq triple h g ≫ triple.p₁₃ =
      chosenTranslationGraph i ker sq (h * g) := by
  apply sq.hom_ext
  · rw [Category.assoc, triple.p₁₃_p₁, ← triple.p₁₂_p₁,
      tripleTranslationChart_p₁₂_assoc, chosenTranslationGraph_p₁, chosenTranslationGraph_p₁]
  · rw [Category.assoc, triple.p₁₃_p₃, ← triple.p₂₃_p₃,
      tripleTranslationChart_p₂₃_assoc, chosenTranslationGraph_p₂,
      chosenTranslationGraph_p₂, ← Over.comp_left, kernelPointTranslation_comp]

variable [Etale H.hom]

instance (h : Point) : IsOpenImmersion (chosenTranslationGraph i ker sq h) := by
  delta chosenTranslationGraph
  infer_instance

instance (h g : Point) : IsOpenImmersion (tripleTranslationChart i ker sq triple h g) := by
  delta tripleTranslationChart tripleGraphMap
  infer_instance

omit [GrpObj H] in
lemma chosenTranslationGraph_disjoint :
    Pairwise fun h g : Point =>
      Disjoint (Set.range (chosenTranslationGraph i ker sq h))
        (Set.range (chosenTranslationGraph i ker sq g)) := by
  intro h g hne
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have heq : quotientTranslationGraph i ker (rationalSectionEquiv H g) y =
      quotientTranslationGraph i ker (rationalSectionEquiv H h) x :=
    (ConcreteCategory.bijective_of_isIso sq.isPullback.isoPullback.inv.base).1
      (by simpa only [chosenTranslationGraph, Scheme.Hom.comp_apply] using hy)
  exact Set.disjoint_left.mp (quotientTranslationGraph_disjoint i ker
    (fun e => hne ((rationalSectionEquiv H).injective e))) ⟨x, rfl⟩ ⟨y, heq⟩

omit [GrpObj H] in
lemma chosenTranslationGraph_covers [IsAlgClosed k] (x : sq.pullback) :
    ∃ h : Point, x ∈ Set.range (chosenTranslationGraph i ker sq h) := by
  obtain ⟨h, y, hy⟩ :=
    quotientTranslationGraph_covers i ker (sq.isPullback.isoPullback.hom x)
  refine ⟨(rationalSectionEquiv H).symm h, y, ?_⟩
  rw [chosenTranslationGraph, Scheme.Hom.comp_apply, Equiv.apply_symm_apply, hy,
    ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

omit [Etale H.hom] in
lemma range_tripleTranslationChart (h g : Point) :
    Set.range (tripleTranslationChart i ker sq triple h g) =
      triple.p₁₂ ⁻¹' Set.range (chosenTranslationGraph i ker sq h) ∩
        triple.p₂₃ ⁻¹' Set.range (chosenTranslationGraph i ker sq g) := by
  let e := triple.isPullback₂.isoPullback
  let d := tripleChartDomainIso i h
  have hr : Set.range (tripleGraphMap i ker sq h g) =
      pullback.fst sq.p₂ sq.p₁ ⁻¹' Set.range (chosenTranslationGraph i ker sq h) ∩
        pullback.snd sq.p₂ sq.p₁ ⁻¹' Set.range (chosenTranslationGraph i ker sq g) := by
    unfold tripleGraphMap
    exact Scheme.Pullback.range_map _ _ _ _ _ _ _ _ _
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y, by rw [← Scheme.Hom.comp_apply, tripleTranslationChart_p₁₂]⟩,
      ⟨(kernelPointTranslation i h).left y, by
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun m : A.left ⟶ sq.pullback => m y)
            (tripleTranslationChart_p₂₃ i ker sq triple h g).symm⟩⟩
  · intro hx
    have he : e.hom x ∈ Set.range (tripleGraphMap i ker sq h g) := by
      rw [hr]
      simpa only [Set.mem_inter_iff, Set.mem_preimage, ← Scheme.Hom.comp_apply,
        e, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd] using hx
    obtain ⟨y, hy⟩ := he
    refine ⟨d.inv y, ?_⟩
    change (d.hom ≫ tripleGraphMap i ker sq h g ≫ e.inv) (d.inv y) = x
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, Scheme.Hom.comp_apply, hy,
      ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl

theorem tripleTranslationChart_disjoint :
    Pairwise fun a b : Point × Point =>
      Disjoint (Set.range (tripleTranslationChart i ker sq triple a.1 a.2))
        (Set.range (tripleTranslationChart i ker sq triple b.1 b.2)) := by
  intro a b hab
  rw [range_tripleTranslationChart, range_tripleTranslationChart, Set.disjoint_left]
  intro x hx hy
  by_cases h : a.1 = b.1
  · have g : a.2 ≠ b.2 := fun hg => hab (Prod.ext h hg)
    exact Set.disjoint_left.mp (chosenTranslationGraph_disjoint i ker sq g) hx.2 hy.2
  · exact Set.disjoint_left.mp (chosenTranslationGraph_disjoint i ker sq h) hx.1 hy.1

theorem tripleTranslationChart_covers [IsAlgClosed k] (x : triple.pullback) :
    ∃ a : Point × Point, x ∈ Set.range (tripleTranslationChart i ker sq triple a.1 a.2) := by
  obtain ⟨h, hh⟩ := chosenTranslationGraph_covers i ker sq (triple.p₁₂ x)
  obtain ⟨g, hg⟩ := chosenTranslationGraph_covers i ker sq (triple.p₂₃ x)
  exact ⟨(h, g), by rw [range_tripleTranslationChart]; exact ⟨hh, hg⟩⟩

/-- The triple-overlap open cover indexed by consecutive geometric kernel elements. -/
def tripleTranslationCover [IsAlgClosed k] : triple.pullback.OpenCover :=
  Scheme.Cover.mkOfCovers (Point × Point) (fun _ => A.left)
    (fun a => tripleTranslationChart i ker sq triple a.1 a.2)
    (tripleTranslationChart_covers i ker sq triple)

instance [IsAlgClosed k] [IsFinite H.hom] : Finite (tripleTranslationCover i ker sq triple).I₀ := by
  let : Finite (RationalSection H.hom) := finite_rationalSection H.hom
  let : Finite Point := Finite.of_injective _ (rationalSectionEquiv H).injective
  change Finite (Point × Point)
  infer_instance

end

end Fpt.MilneConstant.TateGraph
