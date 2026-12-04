import Fpt.References.MilneConstant.TateThetaGroup
import Fpt.References.MilneConstant.TranslationTripleCover
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-! The fibre maps of a theta section, normalized with the pullback isomorphisms
used by Čech descent. -/
namespace Fpt.MilneConstant

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open MonoidalCategory CartesianMonoidalCategory MonObj
open TateGraph

universe u v w

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 300000
local notation "𝓜" => modulePullbackPseudofunctor
local notation "PB" => Scheme.Modules.pullback

section Pullback

private def pulledObjectComparison
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w})
    {X Y Z : Scheme.{u}} (p : X ⟶ Y) (f : Y ⟶ Z) (g : X ⟶ Z)
    (h : p ≫ f = g) (L : F.obj (.mk (op Z))) :
    (F.map p.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj L) ≅
      (F.map g.op.toLoc).toFunctor.obj L :=
  (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc p.op.toLoc g.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).symm.app L

private theorem pullHom_eq_compared_generic
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{v, w})
    {X Y Z : Scheme.{u}} (p : X ⟶ Y)
    {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Z} (h₁ : p ≫ f₁ = g₁) (h₂ : p ≫ f₂ = g₂)
    (L : F.obj (.mk (op Z)))
    (e : (F.map f₁.op.toLoc).toFunctor.obj L ⟶ (F.map f₂.op.toLoc).toFunctor.obj L) :
    pullHom (F := F) e p g₁ g₂ h₁ h₂ =
      (pulledObjectComparison F p f₁ g₁ h₁ L).inv ≫ (F.map p.op.toLoc).toFunctor.map e ≫
        (pulledObjectComparison F p f₂ g₂ h₂ L).hom := rfl

variable {X Y Z : Scheme.{u}} (p : X ⟶ Y)
  {f₁ f₂ : Y ⟶ Z} {g₁ g₂ : X ⟶ Z} (h₁ : p ≫ f₁ = g₁) (h₂ : p ≫ f₂ = g₂)
  (L : Z.Modules)

private abbrev comparedPullback (f : Y ⟶ Z) (g : X ⟶ Z) (h : p ≫ f = g) :
    (PB p).obj ((PB f).obj L) ≅ (PB g).obj L :=
  pulledObjectComparison 𝓜 p f g h L

private theorem pullHom_eq_compared
    (e : (PB f₁).obj L ⟶ (PB f₂).obj L) :
    pullHom (F := 𝓜) e p g₁ g₂ h₁ h₂ =
      (comparedPullback p L f₁ g₁ h₁).inv ≫ (PB p).map e ≫
        (comparedPullback p L f₂ g₂ h₂).hom :=
  pullHom_eq_compared_generic 𝓜 p h₁ h₂ L e

set_option backward.isDefEq.respectTransparency false in
private theorem comparedPullback_comp_hom (f : Y ⟶ Z) :
    (comparedPullback p L f (p ≫ f) rfl).hom =
      (Scheme.Modules.pullbackComp p f).hom.app L := by
  change ((𝓜).mapComp' f.op.toLoc p.op.toLoc (f.op.toLoc ≫ p.op.toLoc) rfl).inv.toNatTrans.app L = _
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

private theorem pullHom_target_congr
    (e : (PB f₁).obj L ⟶ (PB f₂).obj L) (g' : X ⟶ Z) (h : g₂ = g') :
    pullHom (F := 𝓜) e p g₁ g' h₁ (h₂.trans h) =
      pullHom (F := 𝓜) e p g₁ g₂ h₁ h₂ ≫ (Scheme.Modules.pullbackCongr h).hom.app L := by
  cases h
  change pullHom (F := 𝓜) e p g₁ g₂ h₁ h₂ =
    pullHom (F := 𝓜) e p g₁ g₂ h₁ h₂ ≫ 𝟙 ((PB g₂).obj L)
  exact (Category.comp_id _).symm

private theorem pullHom_identity_from_chart {X Y : Scheme.{u}} (p : X ⟶ Y)
    {f₁ f₂ : Y ⟶ X} {g₂ : X ⟶ X} (h₁ : p ≫ f₁ = 𝟙 X)
    (h₂ : p ≫ f₂ = g₂) (h : g₂ = 𝟙 X) (L : X.Modules)
    (e : (PB f₁).obj L ⟶ (PB f₂).obj L)
    (m : (PB (𝟙 X)).obj L ⟶ (PB g₂).obj L)
    (restricts : pullHom (F := 𝓜) e p (𝟙 X) g₂ h₁ h₂ = m)
    (identity : m ≫ (Scheme.Modules.pullbackCongr h).hom.app L = 𝟙 _) :
    pullHom (F := 𝓜) e p (𝟙 X) (𝟙 X) h₁ (h₂.trans h) = 𝟙 _ :=
  (pullHom_target_congr p h₁ h₂ L e (𝟙 X) h).trans
    ((congrArg (fun u => u ≫ (Scheme.Modules.pullbackCongr h).hom.app L) restricts).trans
      identity)

private theorem pullHom_comp_congr {f₁ f₂ : Y ⟶ Z}
    (e : (PB f₁).obj L ⟶ (PB f₂).obj L)
    (p' q' r' : X ⟶ Y) (a b c : X ⟶ Z)
    (pa' : p' ≫ f₁ = a) (pb' : p' ≫ f₂ = b)
    (qb' : q' ≫ f₁ = b) (qc' : q' ≫ f₂ = c)
    (ra' : r' ≫ f₁ = a) (rc' : r' ≫ f₂ = c)
    (compose :
      pullHom (F := 𝓜) e p' a b pa' pb' ≫ pullHom (F := 𝓜) e q' b c qb' qc' =
      pullHom (F := 𝓜) e r' a c ra' rc')
    (p q r : X ⟶ Y) (hp : p = p') (hq : q = q') (hr : r = r')
    (pa : p ≫ f₁ = a) (pb : p ≫ f₂ = b)
    (qb : q ≫ f₁ = b) (qc : q ≫ f₂ = c)
    (ra : r ≫ f₁ = a) (rc : r ≫ f₂ = c) :
    pullHom (F := 𝓜) e p a b pa pb ≫ pullHom (F := 𝓜) e q b c qb qc =
      pullHom (F := 𝓜) e r a c ra rc := by
  cases hp
  cases hq
  cases hr
  exact compose

end Pullback

section TotalLift

variable {X : Scheme.{u}} (L : X.Modules)

/-- Express the fibre of a total morphism over a prescribed, equal base morphism. -/
def moduleFibreOver (v : moduleOverScheme L ⟶ moduleOverScheme L)
    (f : X ⟶ X) (h : v.base = f) : L ⟶ (PB f).obj L :=
  v.fiber ≫ (Scheme.Modules.pullbackCongr h).hom.app L

private def moduleLiftOf {f : X ⟶ X} (v : L ⟶ (PB f).obj L) :
    moduleOverScheme L ⟶ moduleOverScheme L :=
  ⟨f, v⟩

private theorem moduleLiftOf_fibre (v : moduleOverScheme L ⟶ moduleOverScheme L)
    (f : X ⟶ X) (h : v.base = f) : moduleLiftOf L (moduleFibreOver L v f h) = v := by
  subst f
  apply CoGrothendieck.Hom.ext _ _ rfl
  change v.fiber ≫ (Scheme.Modules.pullbackCongr rfl).hom.app L =
    v.fiber ≫ 𝟙 ((PB v.base).obj L)
  rfl

private def normalizedTransitionOf (v : moduleOverScheme L ⟶ moduleOverScheme L)
    (f : X ⟶ X) (h : v.base = f) : (PB (𝟙 X)).obj L ⟶ (PB f).obj L :=
  (Scheme.Modules.pullbackId X).hom.app L ≫ moduleFibreOver L v f h

private theorem moduleFibreOver_id (v : moduleOverScheme L ⟶ moduleOverScheme L)
    (f : X ⟶ X) (h : v.base = f) (hf : f = 𝟙 X) (hv : v = 𝟙 _) :
    normalizedTransitionOf L v f h ≫
      (Scheme.Modules.pullbackCongr hf).hom.app L = 𝟙 _ := by
  cases hf
  subst v
  unfold normalizedTransitionOf
  rw [Category.assoc]
  change (Scheme.Modules.pullbackId X).hom.app L ≫
    ((Scheme.Modules.pullbackId X).inv.app L ≫ (Scheme.Modules.pullbackCongr rfl).hom.app L) ≫
      (Scheme.Modules.pullbackCongr rfl).hom.app L = _
  simp [Scheme.Modules.pullbackCongr]

private theorem pullHom_from_normalized_unit {Y : Scheme.{u}} (p : X ⟶ Y)
    {f₁ f₂ : Y ⟶ X} {g₂ : X ⟶ X} (h₁ : p ≫ f₁ = 𝟙 X)
    (h₂ : p ≫ f₂ = g₂) (h : g₂ = 𝟙 X)
    (e : (PB f₁).obj L ⟶ (PB f₂).obj L)
    (u : moduleOverScheme L ⟶ moduleOverScheme L) (hu : u.base = g₂)
    (unit : u = 𝟙 _) (restricts : pullHom (F := 𝓜) e p (𝟙 X) g₂ h₁ h₂ =
      normalizedTransitionOf L u g₂ hu) :
    pullHom (F := 𝓜) e p (𝟙 X) (𝟙 X) h₁ (h₂.trans h) = 𝟙 _ :=
  pullHom_identity_from_chart p h₁ h₂ h L e (normalizedTransitionOf L u g₂ hu)
    restricts (moduleFibreOver_id L u g₂ hu h unit)

set_option backward.isDefEq.respectTransparency false in
private theorem comparedPullback_id_hom (f : X ⟶ X) :
    (comparedPullback f L (𝟙 X) f (Category.comp_id f)).hom =
      (PB f).map ((Scheme.Modules.pullbackId X).hom.app L) := by
  change ((𝓜).mapComp' (𝟙 _) f.op.toLoc f.op.toLoc (Category.id_comp _)).inv.toNatTrans.app L = _
  exact Pseudofunctor.mapComp'_id_comp_inv_app (F := 𝓜) (f := f.op.toLoc) (X := L)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem moduleFibreOver_comp
    (u v w : moduleOverScheme L ⟶ moduleOverScheme L) (hcomp : u ≫ v = w)
    (f g h : X ⟶ X) (hu : u.base = f) (hv : v.base = g) (hw : w.base = h)
    (he : f ≫ g = h) :
    moduleFibreOver L u f hu ≫
      (PB f).map (moduleFibreOver L v g hv) ≫
      (comparedPullback f L g h he).hom =
      moduleFibreOver L w h hw := by
  cases he
  have hc : moduleLiftOf L (moduleFibreOver L u f hu) ≫
      moduleLiftOf L (moduleFibreOver L v g hv) =
      moduleLiftOf L (moduleFibreOver L w (f ≫ g) hw) := by
    simpa only [moduleLiftOf_fibre] using hcomp
  have hh := CoGrothendieck.Hom.congr hc
  change moduleFibreOver L u f hu ≫ (PB f).map (moduleFibreOver L v g hv) ≫
    (Scheme.Modules.pullbackComp f g).hom.app L =
    moduleFibreOver L w (f ≫ g) hw ≫ eqToHom _ at hh
  rw [comparedPullback_comp_hom]
  simpa only [eqToHom_refl, Category.comp_id] using hh

private theorem compareFibreComposition {f g h : X ⟶ X} (he : f ≫ g = h)
    (a : L ⟶ (PB f).obj L) (b : L ⟶ (PB g).obj L) (c : L ⟶ (PB h).obj L)
    (compose : a ≫ (PB f).map b ≫ (comparedPullback f L g h he).hom = c) :
    ((Scheme.Modules.pullbackId X).hom.app L ≫ a) ≫
      pullHom (F := 𝓜) ((Scheme.Modules.pullbackId X).hom.app L ≫ b)
        f f h (Category.comp_id _) he =
      (Scheme.Modules.pullbackId X).hom.app L ≫ c := by
  let unit := (Scheme.Modules.pullbackId X).hom.app L
  let middle := comparedPullback f L (𝟙 X) f (Category.comp_id f)
  let target := comparedPullback f L g h he
  calc
    _ = (unit ≫ a) ≫ (middle.inv ≫ (PB f).map (unit ≫ b) ≫ target.hom) :=
      congrArg (fun w : (PB f).obj L ⟶ (PB h).obj L => (unit ≫ a) ≫ w)
        (pullHom_eq_compared f (Category.comp_id f) he L (unit ≫ b))
    _ = (unit ≫ a) ≫ (middle.inv ≫ ((PB f).map unit ≫ (PB f).map b) ≫ target.hom) :=
      congrArg (fun w => (unit ≫ a) ≫ (middle.inv ≫ w ≫ target.hom))
        ((PB f).map_comp unit b)
    _ = (unit ≫ a) ≫ (middle.inv ≫ (middle.hom ≫ (PB f).map b) ≫ target.hom) :=
      congrArg (fun w => (unit ≫ a) ≫ (middle.inv ≫ (w ≫ (PB f).map b) ≫ target.hom))
        (comparedPullback_id_hom L f).symm
    _ = _ := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
        congrArg (fun w : L ⟶ (PB h).obj L => unit ≫ w) compose

private theorem normalizedTransitionOf_comp
    (u v w : moduleOverScheme L ⟶ moduleOverScheme L) (hcomp : u ≫ v = w)
    (f g h : X ⟶ X) (hu : u.base = f) (hv : v.base = g) (hw : w.base = h)
    (he : f ≫ g = h) :
    normalizedTransitionOf L u f hu ≫
      pullHom (F := 𝓜) (M₁ := L) (M₂ := L) (f₁ := 𝟙 X) (f₂ := g)
        (normalizedTransitionOf L v g hv)
        f f h (Category.comp_id _) he = normalizedTransitionOf L w h hw := by
  unfold normalizedTransitionOf
  exact compareFibreComposition L he (moduleFibreOver L u f hu) (moduleFibreOver L v g hv)
    (moduleFibreOver L w h hw) (moduleFibreOver_comp L u v w hcomp f g h hu hv hw he)

set_option backward.isDefEq.respectTransparency false in
private theorem pullHom_from_normalized_comp {Y : Scheme.{u}}
    (p₁₂ p₂₃ p₁₃ : X ⟶ Y) {f₁ f₂ : Y ⟶ X}
    (a b c : X ⟶ X) (he : a ≫ b = c)
    (h₁₂₁ : p₁₂ ≫ f₁ = 𝟙 X) (h₁₂₂ : p₁₂ ≫ f₂ = a)
    (h₂₃₁ : p₂₃ ≫ f₁ = 𝟙 X) (h₂₃₂ : p₂₃ ≫ f₂ = b)
    (h₁₃₁ : p₁₃ ≫ f₁ = 𝟙 X) (h₁₃₂ : p₁₃ ≫ f₂ = c)
    (e : (PB f₁).obj L ⟶ (PB f₂).obj L)
    (u v w : moduleOverScheme L ⟶ moduleOverScheme L) (hcomp : u ≫ v = w)
    (hu : u.base = a) (hv : v.base = b) (hw : w.base = c)
    (h₁₂ : pullHom (F := 𝓜) e p₁₂ (𝟙 X) a h₁₂₁ h₁₂₂ = normalizedTransitionOf L u a hu)
    (h₂₃ : pullHom (F := 𝓜) e p₂₃ (𝟙 X) b h₂₃₁ h₂₃₂ = normalizedTransitionOf L v b hv)
    (h₁₃ : pullHom (F := 𝓜) e p₁₃ (𝟙 X) c h₁₃₁ h₁₃₂ = normalizedTransitionOf L w c hw) :
    pullHom (F := 𝓜) e p₁₂ (𝟙 X) a h₁₂₁ h₁₂₂ ≫
      pullHom (F := 𝓜) e (a ≫ p₂₃) a c
        (by rw [Category.assoc, h₂₃₁, Category.comp_id])
        (by rw [Category.assoc, h₂₃₂, he]) =
      pullHom (F := 𝓜) e p₁₃ (𝟙 X) c h₁₃₁ h₁₃₂ := by
  rw [← pullHom_pullHom (F := 𝓜) e p₂₃ (𝟙 X) b a a c
    h₂₃₁ h₂₃₂ (Category.comp_id _) he, h₁₂, h₂₃, h₁₃]
  exact normalizedTransitionOf_comp L u v w hcomp a b c hu hv hw he

end TotalLift

section Theta

variable {k : Type u} [Field k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable (i : H ⟶ A) [IsMonHom i]
variable (J : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules)
variable (s : J →* ThetaGroup J L) (hs : Function.RightInverse s (thetaProjection J L))

private abbrev ThetaKernelPoint (H : Over (Spec (.of k))) :=
  𝟙_ (Over (Spec (.of k))) ⟶ H

local notation "Point" => ThetaKernelPoint H
local notation "tr[" h "]" => (kernelPointTranslation i h).left

variable (points : ThetaKernelPoint H →* J)
variable (hpoints : ∀ h : ThetaKernelPoint H, (points h).val = h ≫ i)

private def sectionLift (J : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A))
    (L : A.left.Modules) (s : J →* ThetaGroup J L)
    (points : ThetaKernelPoint H →* J) (h : ThetaKernelPoint H) :
    moduleOverScheme L ⟶ moduleOverScheme L :=
  (s (points h)).val.2.asIso.inv

include hs hpoints in
omit [IsMonHom i] in
private lemma sectionLift_base (h : Point) :
    (sectionLift J L s points h).base = tr[h] := by
  rw [sectionLift, thetaSection_lift_base J L s hs, hpoints]
  rfl

private lemma sectionLift_one :
    sectionLift J L s points 1 = 𝟙 _ := by
  rw [sectionLift, map_one, map_one]
  rfl

private lemma sectionLift_comp (h g : Point) :
    sectionLift J L s points h ≫ sectionLift J L s points g =
      sectionLift J L s points (h * g) := by
  simpa only [sectionLift, map_mul] using
    (thetaSection_lift_comp J L s (points h) (points g)).symm

lemma kernelPointTranslation_unit :
    kernelPointTranslation i (1 : Point) = 𝟙 A := by
  simp [kernelPointTranslation, MonObj.one_comp, MonObj.comp_one]

local notation "transition[" h "]" =>
  normalizedTransitionOf L (sectionLift J L s points h) tr[h]
    (sectionLift_base i J L s hs points hpoints h)

include hs hpoints in
/-- The selected theta map, with source expressed as the pullback along the identity. -/
abbrev thetaSectionTransition (h : Point) :
    (PB (𝟙 A.left)).obj L ⟶ (PB tr[h]).obj L := transition[h]

private lemma tr_comp (h g : Point) : tr[h] ≫ tr[g] = tr[h * g] := by
  rw [← Over.comp_left, kernelPointTranslation_comp]

private lemma tr_one : tr[(1 : Point)] = 𝟙 A.left := by
  rw [kernelPointTranslation_unit, Over.id_left]

-- Infer the exact pullback maps from the generic module identities.
set_option linter.defProp false in
def thetaSectionTransition_one :=
  moduleFibreOver_id L (sectionLift J L s points 1) tr[(1 : Point)]
    (sectionLift_base i J L s hs points hpoints 1) (tr_one i) (sectionLift_one J L s points)

set_option linter.defProp false in
def thetaSectionTransition_comp (h g : Point) :=
  normalizedTransitionOf_comp (X := A.left) (L := L)
    (u := sectionLift J L s points h) (v := sectionLift J L s points g)
    (w := sectionLift J L s points (h * g)) (hcomp := sectionLift_comp J L s points h g)
    (f := tr[h]) (g := tr[g]) (h := tr[h * g])
    (hu := sectionLift_base i J L s hs points hpoints h)
    (hv := sectionLift_base i J L s hs points hpoints g)
    (hw := sectionLift_base i J L s hs points hpoints (h * g)) (he := tr_comp i h g)

variable {q : A ⟶ B}
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)
variable (sq : ChosenPullback q.left q.left)

omit [IsMonHom i] in
/-- The comparison on one double-overlap chart, in the unnormalized pullback modules
used for gluing on the open cover. -/
def thetaChartMap (h : Point) :
    (PB (chosenTranslationGraph i ker sq h)).obj ((PB sq.p₁).obj L) ⟶
      (PB (chosenTranslationGraph i ker sq h)).obj ((PB sq.p₂).obj L) :=
  (comparedPullback _ L sq.p₁ _ (chosenTranslationGraph_p₁ i ker sq h)).hom ≫
    transition[h] ≫
      (comparedPullback _ L sq.p₂ _ (chosenTranslationGraph_p₂ i ker sq h)).inv

variable (e : (PB sq.p₁).obj L ⟶ (PB sq.p₂).obj L)
variable (restricts : ∀ h : ThetaKernelPoint H,
  (PB (chosenTranslationGraph i ker sq h)).map e =
  thetaChartMap i J L s hs points hpoints ker sq h)

include restricts in
omit [IsMonHom i] in
set_option backward.isDefEq.respectTransparency false in
theorem pullHom_thetaChart (h : Point) :
    pullHom (F := 𝓜) e (chosenTranslationGraph i ker sq h) (𝟙 A.left) tr[h]
      (chosenTranslationGraph_p₁ i ker sq h) (chosenTranslationGraph_p₂ i ker sq h) =
      transition[h] := by
  rw [pullHom_eq_compared _ (chosenTranslationGraph_p₁ i ker sq h)
    (chosenTranslationGraph_p₂ i ker sq h) L e, restricts]
  simp only [thetaChartMap, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

set_option linter.defProp false in
/-- The glued comparison restricts to the identity along the identity graph. -/
def thetaChart_identity :=
  pullHom_from_normalized_unit L (chosenTranslationGraph i ker sq 1)
    (chosenTranslationGraph_p₁ i ker sq 1) (chosenTranslationGraph_p₂ i ker sq 1)
    (tr_one i) e (sectionLift J L s points 1)
    (sectionLift_base i J L s hs points hpoints 1) (sectionLift_one J L s points)
    (pullHom_thetaChart i J L s hs points hpoints ker sq e restricts 1)

set_option linter.defProp false in
private def thetaChart_comp_normalized (h g : Point) :=
  pullHom_from_normalized_comp L
    (chosenTranslationGraph i ker sq h) (chosenTranslationGraph i ker sq g)
    (chosenTranslationGraph i ker sq (h * g)) tr[h] tr[g] tr[h * g] (tr_comp i h g)
    (chosenTranslationGraph_p₁ i ker sq h) (chosenTranslationGraph_p₂ i ker sq h)
    (chosenTranslationGraph_p₁ i ker sq g) (chosenTranslationGraph_p₂ i ker sq g)
    (chosenTranslationGraph_p₁ i ker sq (h * g)) (chosenTranslationGraph_p₂ i ker sq (h * g))
    e (sectionLift J L s points h) (sectionLift J L s points g) (sectionLift J L s points (h * g))
    (sectionLift_comp J L s points h g)
    (sectionLift_base i J L s hs points hpoints h)
    (sectionLift_base i J L s hs points hpoints g)
    (sectionLift_base i J L s hs points hpoints (h * g))
    (pullHom_thetaChart i J L s hs points hpoints ker sq e restricts h)
    (pullHom_thetaChart i J L s hs points hpoints ker sq e restricts g)
    (pullHom_thetaChart i J L s hs points hpoints ker sq e restricts (h * g))

set_option linter.defProp false in
private def thetaChart_comp_transport (h g : Point) :=
  pullHom_comp_congr L e
    (chosenTranslationGraph i ker sq h) (tr[h] ≫ chosenTranslationGraph i ker sq g)
    (chosenTranslationGraph i ker sq (h * g)) (𝟙 A.left) tr[h] tr[h * g]
    (chosenTranslationGraph_p₁ i ker sq h) (chosenTranslationGraph_p₂ i ker sq h)
    (by rw [Category.assoc, chosenTranslationGraph_p₁, Category.comp_id])
    (by rw [Category.assoc, chosenTranslationGraph_p₂, tr_comp])
    (chosenTranslationGraph_p₁ i ker sq (h * g)) (chosenTranslationGraph_p₂ i ker sq (h * g))
    (thetaChart_comp_normalized i J L s hs points hpoints ker sq e restricts h g)

variable (triple : ChosenPullback₃ sq sq sq)

set_option linter.defProp false in
/-- The two successive transition maps compose to the long transition on each triple chart. -/
def thetaChart_comp (h g : Point) :=
    let c := tripleTranslationChart i ker sq triple h g
    thetaChart_comp_transport i J L s hs points hpoints ker sq e restricts h g
      (c ≫ triple.p₁₂) (c ≫ triple.p₂₃) (c ≫ triple.p₁₃)
      (tripleTranslationChart_p₁₂ i ker sq triple h g)
      (tripleTranslationChart_p₂₃ i ker sq triple h g)
      (tripleTranslationChart_p₁₃ i ker sq triple h g)
      (by rw [Category.assoc, tripleTranslationChart_p₁₂_assoc, chosenTranslationGraph_p₁])
      (by rw [Category.assoc, tripleTranslationChart_p₁₂_assoc, chosenTranslationGraph_p₂])
      (by rw [Category.assoc, tripleTranslationChart_p₂₃_assoc, chosenTranslationGraph_p₁,
        Category.comp_id])
      (by rw [Category.assoc, tripleTranslationChart_p₂₃_assoc, chosenTranslationGraph_p₂,
        tr_comp])
      (by rw [Category.assoc, tripleTranslationChart_p₁₃_assoc, chosenTranslationGraph_p₁])
      (by rw [Category.assoc, tripleTranslationChart_p₁₃_assoc, chosenTranslationGraph_p₂])

end Theta

end

end Fpt.MilneConstant
