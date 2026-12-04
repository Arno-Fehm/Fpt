import Fpt.References.MilneConstant.ThetaTotalGluing
import Fpt.References.MilneConstant.ThetaArithmeticOverlapDescent

/-! Semilinear equivariance of an overlap isomorphism given on translation charts. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry
open Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback

section Generic

variable {X X' P P' Q : Scheme.{u}} {a : X' ⟶ X} (L : X.Modules)

section Lift

variable (p : P ⟶ X) (p' : P' ⟶ X') (d : P' ⟶ P) (w : p' ≫ a = d ≫ p)
  (i : Q ≅ P') (π : Q ⟶ P) (wi : i.hom ≫ d = π)

private theorem comparison_lift :
    (moduleAt P').map (overlapProjectionComparison a L p p' d w).inv ≫
      modulePullbackLift p' ((pb a).obj L) ≫ modulePullbackLift a L =
    modulePullbackLift d ((pb p).obj L) ≫ modulePullbackLift p L := by
  have h : (overlapProjectionComparison a L p p' d w).inv =
      (pullbackComp d p).hom.app L ≫ (pullbackCompOfEq p' a (d ≫ p) w L).inv := rfl
  rw [h, Functor.map_comp, Category.assoc, modulePullbackLift_compOfEq_inv]
  exact modulePullbackLift_comp d p L

/-- The module on the canonical model maps to the module on the chosen model. -/
private def chosenLift :
    moduleOverScheme ((pb π).obj ((pb p).obj L)) ⟶
      moduleOverScheme ((pb p').obj ((pb a).obj L)) :=
  (moduleAt Q).map (pullbackCompOfEq i.hom d π wi ((pb p).obj L)).inv ≫
    modulePullbackLift i.hom ((pb d).obj ((pb p).obj L)) ≫
      (moduleAt P').map (overlapProjectionComparison a L p p' d w).inv

private theorem chosenLift_base : (chosenLift L p p' d w i π wi).base = i.hom := by
  change 𝟙 Q ≫ i.hom ≫ 𝟙 P' = i.hom
  rw [Category.id_comp, Category.comp_id]

private theorem chosenLift_fac :
    chosenLift L p p' d w i π wi ≫ modulePullbackLift p' ((pb a).obj L) ≫ modulePullbackLift a L =
      modulePullbackLift π ((pb p).obj L) ≫ modulePullbackLift p L := by
  unfold chosenLift
  rw [Category.assoc, Category.assoc, comparison_lift]
  have h := modulePullbackLift_compOfEq_inv i.hom d π wi ((pb p).obj L)
  rw [← h, Category.assoc, Category.assoc]

end Lift

section Normalize

variable (p₁ p₂ : P ⟶ X) (p₁' p₂' : P' ⟶ X') (d : P' ⟶ P)
  (w₁ : p₁' ≫ a = d ≫ p₁) (w₂ : p₂' ≫ a = d ≫ p₂)
  (i : Q ≅ P') (π : Q ⟶ P) (wi : i.hom ≫ d = π)
  (e : (pb p₁').obj ((pb a).obj L) ≅ (pb p₂').obj ((pb a).obj L))

private theorem chosenLift_normalize :
    (moduleAt Q).map (normalizeChosenPullback π d i wi
        ((overlapProjectionComparison a L p₁ p₁' d w₁).symm ≪≫ e ≪≫
          overlapProjectionComparison a L p₂ p₂' d w₂)).hom ≫ chosenLift L p₂ p₂' d w₂ i π wi =
      chosenLift L p₁ p₁' d w₁ i π wi ≫ (moduleAt P').map e.hom := by
  let c₁ := overlapProjectionComparison a L p₁ p₁' d w₁
  let c₂ := overlapProjectionComparison a L p₂ p₂' d w₂
  let t₁ := pullbackCompOfEq i.hom d π wi ((pb p₁).obj L)
  let t₂ := pullbackCompOfEq i.hom d π wi ((pb p₂).obj L)
  let z := c₁.inv ≫ e.hom ≫ c₂.hom
  have hE : (normalizeChosenPullback π d i wi (c₁.symm ≪≫ e ≪≫ c₂)).hom =
      t₁.inv ≫ (pb i.hom).map z ≫ t₂.hom := rfl
  have ht : (moduleAt Q).map t₂.hom ≫ (moduleAt Q).map t₂.inv = 𝟙 _ :=
    ((moduleAt Q).mapIso t₂).hom_inv_id
  have hc : (moduleAt P').map z ≫ (moduleAt P').map c₂.inv =
      (moduleAt P').map c₁.inv ≫ (moduleAt P').map e.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp only [z, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hn := modulePullbackLift_naturality i.hom z
  refine (congrArg (fun y => (moduleAt Q).map y ≫ chosenLift L p₂ p₂' d w₂ i π wi) hE).trans ?_
  change (moduleAt Q).map (t₁.inv ≫ (pb i.hom).map z ≫ t₂.hom) ≫ (moduleAt Q).map t₂.inv ≫
      modulePullbackLift i.hom _ ≫ (moduleAt P').map c₂.inv =
    ((moduleAt Q).map t₁.inv ≫ modulePullbackLift i.hom _ ≫ (moduleAt P').map c₁.inv) ≫
      (moduleAt P').map e.hom
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% ht,
    reassoc_of% hn, hc]
  simp only [Category.assoc]

end Normalize

section Galois

variable (τ : Q ⟶ Q) (π : Q ⟶ P) (hτ : τ ≫ π = π) (M : P.Modules)

private def linLift : moduleOverScheme ((pb π).obj M) ⟶ moduleOverScheme ((pb π).obj M) :=
  (moduleAt Q).map (pullbackCompOfEq τ π π hτ M).inv ≫ modulePullbackLift τ ((pb π).obj M)

private theorem linLift_base : (linLift τ π hτ M).base = τ :=
  Category.id_comp τ

private theorem linLift_fac :
    linLift τ π hτ M ≫ modulePullbackLift π M = modulePullbackLift π M := by
  unfold linLift
  rw [Category.assoc]
  exact modulePullbackLift_compOfEq_inv τ π π hτ M

/-- Commutation in the total category is commutation of the module maps. -/
private theorem comm_of_linLift {M₁ M₂ : P.Modules} (E : (pb π).obj M₁ ⟶ (pb π).obj M₂)
    (h : linLift τ π hτ M₁ ≫ (moduleAt Q).map E = (moduleAt Q).map E ≫ linLift τ π hτ M₂) :
    (pb τ).map E ≫ (pullbackCompOfEq τ π π hτ M₂).hom =
      (pullbackCompOfEq τ π π hτ M₁).hom ≫ E := by
  let t₁ := pullbackCompOfEq τ π π hτ M₁
  let t₂ := pullbackCompOfEq τ π π hτ M₂
  have key : t₁.inv ≫ (pb τ).map E = E ≫ t₂.inv := by
    apply moduleAt_map_injective
    refine modulePullbackLift_cancel τ _ _ _ (by rfl) ?_
    have hn := modulePullbackLift_naturality τ E
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hn]
    exact (Category.assoc _ _ _).symm.trans h
  exact (Iso.eq_comp_inv t₂).mp ((Iso.inv_comp_eq t₁).mp key |>.trans
    (Category.assoc _ _ _).symm)

end Galois

private theorem module_hom_base_congr {M N : CoGrothendieck modulePullbackPseudofunctor}
    {u v : M ⟶ N} (h : u = v) : u.base = v.base := h ▸ rfl

/-- The semilinear map on the canonical model covers the one on the geometric scheme. -/
private theorem linLift_chosenLift (p : P ⟶ X) (p' : P' ⟶ X') (d : P' ⟶ P) (w : p' ≫ a = d ≫ p)
    (i : Q ≅ P') (π : Q ⟶ P) (wi : i.hom ≫ d = π) (τ : Q ⟶ Q) (hτ : τ ≫ π = π)
    (ρ : X' ⟶ X') (hb : τ ≫ i.hom ≫ p' = (i.hom ≫ p') ≫ ρ)
    (φ : moduleOverScheme ((pb a).obj L) ⟶ moduleOverScheme ((pb a).obj L)) (hφ : φ.base = ρ)
    (hφa : φ ≫ modulePullbackLift a L = modulePullbackLift a L) :
    linLift τ π hτ ((pb p).obj L) ≫
        chosenLift L p p' d w i π wi ≫ modulePullbackLift p' ((pb a).obj L) =
      (chosenLift L p p' d w i π wi ≫ modulePullbackLift p' ((pb a).obj L)) ≫ φ := by
  refine modulePullbackLift_cancel a L _ _ ?_ ?_
  · change (linLift τ π hτ ((pb p).obj L)).base ≫ (chosenLift L p p' d w i π wi).base ≫ p' =
      ((chosenLift L p p' d w i π wi).base ≫ p') ≫ φ.base
    rw [linLift_base, chosenLift_base, hφ, hb]
  · have h₁ := chosenLift_fac L p p' d w i π wi
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hφa, h₁,
      ← Category.assoc, linLift_fac]

set_option maxHeartbeats 800000 in
/-- Equivariance on the canonical model from the equations on the charts. -/
private theorem compatible_generic (p₁ p₂ : P ⟶ X) (p₁' p₂' : P' ⟶ X') (d : P' ⟶ P)
    (w₁ : p₁' ≫ a = d ≫ p₁) (w₂ : p₂' ≫ a = d ≫ p₂)
    (i : Q ≅ P') (π : Q ⟶ P) (wi : i.hom ≫ d = π)
    (e : (pb p₁').obj ((pb a).obj L) ≅ (pb p₂').obj ((pb a).obj L))
    (τ : Q ⟶ Q) (hτ : τ ≫ π = π) (ρ : X' ⟶ X')
    (hb₁ : τ ≫ i.hom ≫ p₁' = (i.hom ≫ p₁') ≫ ρ)
    (hb₂ : τ ≫ i.hom ≫ p₂' = (i.hom ≫ p₂') ≫ ρ)
    (φ : moduleOverScheme ((pb a).obj L) ⟶ moduleOverScheme ((pb a).obj L)) (hφ : φ.base = ρ)
    (hφa : φ ≫ modulePullbackLift a L = modulePullbackLift a L)
    {ι : Type u} (g : ι → (X' ⟶ P')) [∀ h, IsOpenImmersion (g h)]
    (covers : ∀ y : P', ∃ h, y ∈ Set.range (g h))
    (α : ι → ι) (hα : Function.Surjective α)
    (hg : ∀ h, (g (α h) ≫ i.inv) ≫ τ = ρ ≫ g h ≫ i.inv)
    (S : ι → (moduleOverScheme ((pb a).obj L) ⟶ moduleOverScheme ((pb a).obj L)))
    (hS : ∀ h, S (α h) ≫ φ = φ ≫ S h)
    (charts : ∀ h, modulePullbackLift (g h) ((pb p₁').obj ((pb a).obj L)) ≫
        (moduleAt P').map e.hom ≫ modulePullbackLift p₂' ((pb a).obj L) =
      modulePullbackLift (g h) ((pb p₁').obj ((pb a).obj L)) ≫
        modulePullbackLift p₁' ((pb a).obj L) ≫ S h) :
    let E := normalizeChosenPullback π d i wi
        ((overlapProjectionComparison a L p₁ p₁' d w₁).symm ≪≫ e ≪≫
          overlapProjectionComparison a L p₂ p₂' d w₂)
    (pb τ).map E.hom ≫ (pullbackCompOfEq τ π π hτ ((pb p₂).obj L)).hom =
      (pullbackCompOfEq τ π π hτ ((pb p₁).obj L)).hom ≫ E.hom := by
  intro E
  apply comm_of_linLift
  let ε₁ := chosenLift L p₁ p₁' d w₁ i π wi
  let ε₂ := chosenLift L p₂ p₂' d w₂ i π wi
  let l₁ := modulePullbackLift p₁' ((pb a).obj L)
  let l₂ := modulePullbackLift p₂' ((pb a).obj L)
  have hE : (moduleAt Q).map E.hom ≫ ε₂ = ε₁ ≫ (moduleAt P').map e.hom :=
    chosenLift_normalize L p₁ p₂ p₁' p₂' d w₁ w₂ i π wi e
  have : ∀ h, IsOpenImmersion (g h ≫ i.inv) := fun h => inferInstance
  refine comm_of_charts (fun h => g h ≫ i.inv) ?_ ((moduleAt Q).map E.hom) (ε₁ ≫ l₁) (ε₂ ≫ l₂)
    φ _ (linLift_base τ π hτ _) _ ?_ ?_ (linLift_chosenLift L p₁ p₁' d w₁ i π wi τ hτ ρ hb₁ φ hφ hφa)
    (linLift_chosenLift L p₂ p₂' d w₂ i π wi τ hτ ρ hb₂ φ hφ hφa) α hα hg S hS ?_
  · intro y
    obtain ⟨h, z, hz⟩ := covers (i.hom y)
    refine ⟨h, z, ?_⟩
    rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  · change (linLift τ π hτ _).base ≫ 𝟙 Q = 𝟙 Q ≫ (linLift τ π hτ _).base
    rw [linLift_base, linLift_base, Category.comp_id, Category.id_comp]
  · intro u v huv h
    have h' : (u ≫ ε₂ ≫ l₂) ≫ modulePullbackLift a L = (v ≫ ε₂ ≫ l₂) ≫ modulePullbackLift a L :=
      congrArg (· ≫ modulePullbackLift a L) h
    have fac : (ε₂ ≫ l₂) ≫ modulePullbackLift a L =
        modulePullbackLift π ((pb p₂).obj L) ≫ modulePullbackLift p₂ L :=
      (Category.assoc _ _ _).trans (chosenLift_fac L p₂ p₂' d w₂ i π wi)
    have h'' : (u ≫ modulePullbackLift π ((pb p₂).obj L)) ≫ modulePullbackLift p₂ L =
        (v ≫ modulePullbackLift π ((pb p₂).obj L)) ≫ modulePullbackLift p₂ L := by
      rw [Category.assoc, Category.assoc, ← fac]
      exact (Category.assoc _ _ _).symm.trans (h'.trans (Category.assoc _ _ _))
    have hbase : (u ≫ modulePullbackLift π ((pb p₂).obj L)).base =
        (v ≫ modulePullbackLift π ((pb p₂).obj L)).base :=
      congrArg (fun z => z ≫ π) huv
    exact modulePullbackLift_cancel π _ u v huv (modulePullbackLift_cancel p₂ L _ _ hbase h'')
  · intro h
    let t := modulePullbackLift (g h ≫ i.inv) ((pb π).obj ((pb p₁).obj L)) ≫ ε₁
    have ht : t.base = g h := by
      change (g h ≫ i.inv) ≫ (chosenLift L p₁ p₁' d w₁ i π wi).base = g h
      rw [chosenLift_base, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    let ψ := (moduleAt X').map (t.fiber ≫ (pullbackCongr ht).hom.app _)
    have hψ : ψ ≫ modulePullbackLift (g h) ((pb p₁').obj ((pb a).obj L)) = t :=
      moduleAt_fiber_comp_lift t (g h) ht
    let m := modulePullbackLift (g h ≫ i.inv) ((pb π).obj ((pb p₁).obj L))
    change m ≫ (moduleAt Q).map E.hom ≫ ε₂ ≫ l₂ = m ≫ (ε₁ ≫ l₁) ≫ S h
    calc _ = m ≫ ((moduleAt Q).map E.hom ≫ ε₂) ≫ l₂ := by rw [Category.assoc]
      _ = t ≫ (moduleAt P').map e.hom ≫ l₂ := by
        rw [hE, Category.assoc, ← Category.assoc]
      _ = ψ ≫ modulePullbackLift (g h) ((pb p₁').obj ((pb a).obj L)) ≫ l₁ ≫ S h := by
        rw [← hψ, Category.assoc, charts]
      _ = t ≫ l₁ ≫ S h := by rw [← Category.assoc, hψ]
      _ = _ := by
        change (m ≫ ε₁) ≫ l₁ ≫ S h = _
        simp only [Category.assoc]

end Generic

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X Y X' Y' : Scheme.{u}}
  (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X' ⟶ X)
  (s : ChosenPullback f f) (s' : ChosenPullback f' f')
  (x : X ⟶ Spec (.of k)) (x' : X' ⟶ Spec (.of K))
  (δ : s'.pullback ⟶ s.pullback)
  (h₁ : s'.p₁ ≫ a = δ ≫ s.p₁) (h₂ : s'.p₂ ≫ a = δ ≫ s.p₂)
  (L : X.Modules)

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "D" => Over.mk (s.p₁ ≫ x)
local notation "M₁" => (pb s.p₁).obj L
local notation "M₂" => (pb s.p₂).obj L
local notation "L'" => (pb a).obj L

set_option maxHeartbeats 800000 in
/-- An overlap isomorphism given on open charts by maps which are permuted by the semilinear map
commutes with the Galois maps of the double overlap. -/
theorem galoisCompatible_of_charts
    (ha : IsPullback a x' x β)
    (hδ : IsPullback δ (s'.p₁ ≫ x') (s.p₁ ≫ x) β)
    (hx : s'.p₁ ≫ x' = s'.p₂ ≫ x')
    (e : (pb s'.p₁).obj L' ≅ (pb s'.p₂).obj L')
    (σ : K ≃ₐ[k] K) (ρ : X' ⟶ X') (ρa : ρ ≫ a = a)
    (ρx : ρ ≫ x' = x' ≫ Spec.map (CommRingCat.ofHom (σ : K →+* K)))
    (φ : moduleOverScheme L' ⟶ moduleOverScheme L') (hφ : φ.base = ρ)
    (hφa : φ ≫ modulePullbackLift a L = modulePullbackLift a L)
    {ι : Type u} (g : ι → (X' ⟶ s'.pullback)) [∀ h, IsOpenImmersion (g h)]
    (covers : ∀ y : s'.pullback, ∃ h, y ∈ Set.range (g h))
    (hg₁ : ∀ h, g h ≫ s'.p₁ = 𝟙 X')
    (α : ι → ι) (hα : Function.Surjective α)
    (hg₂ : ∀ h, g (α h) ≫ s'.p₂ ≫ ρ = ρ ≫ g h ≫ s'.p₂)
    (S : ι → (moduleOverScheme L' ⟶ moduleOverScheme L'))
    (hS : ∀ h, S (α h) ≫ φ = φ ≫ S h)
    (charts : ∀ h, modulePullbackLift (g h) ((pb s'.p₁).obj L') ≫
        (moduleAt s'.pullback).map e.hom ≫ modulePullbackLift s'.p₂ L' =
      modulePullbackLift (g h) ((pb s'.p₁).obj L') ≫ modulePullbackLift s'.p₁ L' ≫ S h) :
    (pb (geometricGaloisSchemeMap D σ)).map
        (geometricOverlapCanonicalIso f f' a s s' x x' δ h₁ h₂ L hδ e).hom ≫
      (geometricGaloisSchemeMap_lineBundleIso D σ M₂).hom =
    (geometricGaloisSchemeMap_lineBundleIso D σ M₁).hom ≫
      (geometricOverlapCanonicalIso f f' a s s' x x' δ h₁ h₂ L hδ e).hom := by
  let τ : pullback (s.p₁ ≫ x) β ⟶ pullback (s.p₁ ≫ x) β := geometricGaloisSchemeMap D σ
  let π : pullback (s.p₁ ≫ x) β ⟶ s.pullback := pullback.fst (s.p₁ ≫ x) β
  let κ : pullback (s.p₁ ≫ x) β ⟶ Spec (.of K) := pullback.snd (s.p₁ ≫ x) β
  let ς := Spec.map (CommRingCat.ofHom (σ : K →+* K))
  let i : pullback (s.p₁ ≫ x) β ≅ s'.pullback := hδ.isoPullback.symm
  have wi : i.hom ≫ δ = π := hδ.isoPullback_inv_fst
  have wκ : i.hom ≫ s'.p₁ ≫ x' = κ := hδ.isoPullback_inv_snd
  have hτ : τ ≫ π = π := geometricGaloisSchemeMap_fst D σ
  have hκ : τ ≫ κ = κ ≫ ς := geometricGaloisSchemeMap_snd D σ
  have hb (p : s.pullback ⟶ X) (p' : s'.pullback ⟶ X') (w : p' ≫ a = δ ≫ p)
      (hp : p' ≫ x' = s'.p₁ ≫ x') : τ ≫ i.hom ≫ p' = (i.hom ≫ p') ≫ ρ := by
    apply ha.hom_ext
    · have hl : (i.hom ≫ p') ≫ a = π ≫ p := by
        rw [Category.assoc, w, ← Category.assoc, wi]
      rw [Category.assoc, hl, Category.assoc, ρa, hl, ← Category.assoc, hτ]
    · have hl : (i.hom ≫ p') ≫ x' = κ := by rw [Category.assoc, hp, wκ]
      rw [Category.assoc, hl, Category.assoc, ρx, ← Category.assoc, hl, hκ]
  have hb₁ := hb s.p₁ s'.p₁ h₁ rfl
  have hb₂ := hb s.p₂ s'.p₂ h₂ hx.symm
  refine compatible_generic L s.p₁ s.p₂ s'.p₁ s'.p₂ δ h₁ h₂ i π wi e τ hτ ρ hb₁ hb₂ φ hφ hφa
    g covers α hα (fun h => ?_) S hS charts
  rw [← cancel_mono i.hom]
  apply s'.isPullback.hom_ext
  · simp only [Category.assoc]
    rw [hb₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hg₁, hg₁, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc]
    rw [hb₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact hg₂ h

end
end Fpt.MilneConstant.TateGraph
