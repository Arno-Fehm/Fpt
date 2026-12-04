import Fpt.References.MilneConstant.ProjectiveSectionRelations
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.ChartSections
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.ChartBoundary
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.OfInvertible
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Canonical

/-! Comparison of maps to projective space through their coordinate ratios. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules ProjectiveSpace

universe u

noncomputable section

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U V e) :
    f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

/-- A point of a standard chart is determined by its coordinate ratios. -/
theorem projectiveSpace_hom_ext {n : Type u} {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (i : n) (a b : T ⟶ ℙ(n; S)) (h : a ≫ ℙ(n; S) ↘ S = b ≫ ℙ(n; S) ↘ S)
    (ha : ⊤ ≤ a ⁻¹ᵁ standardOpen n S i) (hb : ⊤ ≤ b ⁻¹ᵁ standardOpen n S i)
    (hr : ∀ j, a.appLE (standardOpen n S i) ⊤ ha (coordRatio n S i j) =
      b.appLE (standardOpen n S i) ⊤ hb (coordRatio n S i j)) : a = b := by
  have hU := isAffineOpen_standardOpen n S i
  have hT := isAffineOpen_top T
  have : IsIso hT.fromSpec := by
    rw [IsAffineOpen.fromSpec_top]; infer_instance
  have key : a.appLE (standardOpen n S i) ⊤ ha = b.appLE (standardOpen n S i) ⊤ hb := by
    have h1 : (a.appLE (standardOpen n S i) ⊤ ha).hom = (b.appLE (standardOpen n S i) ⊤ hb).hom := by
      apply RingHom.eq_of_eqOn_set_top
      rw [← closure_range_appLE_union_range_coordRatio S i]
      apply RingHom.eqOn_set_closure
      rintro _ (⟨z, rfl⟩ | ⟨j, rfl⟩)
      · have e : (ℙ(n; S) ↘ S).appLE ⊤ (standardOpen n S i) le_top ≫ a.appLE _ ⊤ ha =
            (ℙ(n; S) ↘ S).appLE ⊤ (standardOpen n S i) le_top ≫ b.appLE _ ⊤ hb := by
          exact (Scheme.Hom.appLE_comp_appLE a (ℙ(n; S) ↘ S) ⊤ _ ⊤ le_top ha).trans
            ((appLE_congr_hom h ⊤ ⊤ _).trans
              (Scheme.Hom.appLE_comp_appLE b (ℙ(n; S) ↘ S) ⊤ _ ⊤ le_top hb).symm)
        exact ConcreteCategory.congr_hom e z
      · exact hr j
    exact CommRingCat.hom_ext h1
  rw [← cancel_epi hT.fromSpec, ← IsAffineOpen.SpecMap_appLE_fromSpec a hU hT ha,
    ← IsAffineOpen.SpecMap_appLE_fromSpec b hU hT hb, key]

private theorem appTop_eq_zero_of_notMem {F : Type u} [Field F] {Y : Scheme.{u}}
    (e : Spec (.of F) ⟶ Y) (V : Y.Opens) (hV : ⊤ ≤ e ⁻¹ᵁ V) (f : Γ(Y, V))
    (h : e (IsLocalRing.closedPoint F) ∉ Y.basicOpen f) : e.appLE V ⊤ hV f = 0 := by
  by_contra hne
  apply h
  have hu : IsUnit (e.appLE V ⊤ hV f) := by
    have h1 : (Scheme.ΓSpecIso (.of F)).hom (e.appLE V ⊤ hV f) ≠ 0 := by
      intro h0
      apply hne
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).hom).1
      rw [h0, map_zero]
    have h2 : IsUnit ((Scheme.ΓSpecIso (.of F)).hom (e.appLE V ⊤ hV f)) := isUnit_iff_ne_zero.mpr h1
    exact (isUnit_map_iff (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv _).mp h2
  have hb := Scheme.basicOpen_of_isUnit _ hu
  have hm : IsLocalRing.closedPoint F ∈ (Spec (.of F)).basicOpen (e.appLE V ⊤ hV f) := by
    rw [hb]; trivial
  rw [Scheme.basicOpen_appLE] at hm
  exact hm.2

/-- Two points with proportional coordinates are equal. -/
theorem projectiveSpace_hom_eq_of_proportional {n : Type u} {S T : Scheme.{u}} [IsAffine S]
    [IsAffine T] (l i₀ : n) (a b : T ⟶ ℙ(n; S)) (h : a ≫ ℙ(n; S) ↘ S = b ≫ ℙ(n; S) ↘ S)
    (ha : ⊤ ≤ a ⁻¹ᵁ standardOpen n S l) (hb : ⊤ ≤ b ⁻¹ᵁ standardOpen n S i₀)
    (hr : ∀ j, a.appLE (standardOpen n S l) ⊤ ha (coordRatio n S l j) =
      b.appLE (standardOpen n S i₀) ⊤ hb (coordRatio n S i₀ j) *
        a.appLE (standardOpen n S l) ⊤ ha (coordRatio n S l i₀)) : a = b := by
  have h1 := hr l
  rw [coordRatio_self, map_one] at h1
  have hu : IsUnit (a.appLE (standardOpen n S l) ⊤ ha (coordRatio n S l i₀)) :=
    IsUnit.of_mul_eq_one_right _ h1.symm
  have ha₀ : ⊤ ≤ a ⁻¹ᵁ standardOpen n S i₀ := by
    have hbo := Scheme.basicOpen_of_isUnit _ hu
    rw [Scheme.basicOpen_appLE] at hbo
    rw [← hbo]
    exact inf_le_right.trans (a.preimage_mono (basicOpen_coordRatio_le S l i₀))
  have hW : ⊤ ≤ a ⁻¹ᵁ (standardOpen n S l ⊓ standardOpen n S i₀) := le_inf ha ha₀
  refine projectiveSpace_hom_ext i₀ a b h ha₀ hb fun j => ?_
  have hm := congrArg (a.appLE _ ⊤ hW) (map_coordRatio_eq_mul (S := S) (n := n) (i := l) (j := i₀)
    (W := standardOpen n S l ⊓ standardOpen n S i₀) inf_le_left inf_le_right j)
  rw [_root_.map_mul] at hm
  have hres (o : n) (ho : ⊤ ≤ a ⁻¹ᵁ standardOpen n S o)
      (hle : standardOpen n S l ⊓ standardOpen n S i₀ ≤ standardOpen n S o)
      (w : Γ(ℙ(n; S), standardOpen n S o)) :
      a.appLE _ ⊤ hW (ℙ(n; S).presheaf.map (homOfLE hle).op w) = a.appLE _ ⊤ ho w :=
    ConcreteCategory.congr_hom (Scheme.Hom.map_appLE a hW (homOfLE hle).op) w
  rw [hres l ha, hres i₀ ha₀, hres l ha] at hm
  exact hu.mul_right_cancel (hm.symm.trans (hr j))

private theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_top = f.appTop := by
  exact Scheme.Hom.appLE_eq_app f

set_option maxHeartbeats 1000000 in
/-- The linear forms vanishing at a point of projective space outside a subscheme have no
common zero on the extension of that subscheme. -/
theorem exists_mem_basicOpen_of_notMem {k : Type u} [Field k] {n : Type u} {X' : Scheme.{u}}
    (f' : X' ⟶ Spec (.of k)) (i' : X' ⟶ ℙ(n; Spec (.of k)))
    (hi' : i' ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k) = f')
    {K : Type u} [Field K] [Algebra k K] (b : Spec (.of K) ⟶ ℙ(n; Spec (.of k)))
    (hb : b ≫ ℙ(n; Spec (.of k)) ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (i₀ : n) (hb₀ : ⊤ ≤ b ⁻¹ᵁ standardOpen n (Spec (.of k)) i₀)
    (hne : b (IsLocalRing.closedPoint K) ∉ Set.range i') (c : n → K)
    (hc : ∀ j, (Scheme.ΓSpecIso (.of K)).inv (c j) =
      b.appLE _ ⊤ hb₀ (coordRatio n (Spec (.of k)) i₀ j))
    (x : (pullback f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})) :
    ∃ l j, x ∈ (pullback f' (Spec.map (CommRingCat.ofHom (algebraMap k K)))).basicOpen
      ((pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap k K)))).app
          (i' ⁻¹ᵁ standardOpen n (Spec (.of k)) l)
          (i'.app _ (coordRatio n (Spec (.of k)) l j)) -
        (pullback f' (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.map
            (homOfLE le_top).op (baseConst f' (c j)) *
          (pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap k K)))).app
            (i' ⁻¹ᵁ standardOpen n (Spec (.of k)) l)
            (i'.app _ (coordRatio n (Spec (.of k)) l i₀))) := by
  by_contra hnot
  push Not at hnot
  have hcond := pullback.condition (f := f') (g := Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hconst (j : n) : baseConst f' (c j) = (pullback.snd f' (Spec.map (CommRingCat.ofHom
      (algebraMap k K)))).appTop (b.appLE _ ⊤ hb₀ (coordRatio n (Spec (.of k)) i₀ j)) := by
    rw [← hc]; rfl
  generalize (baseConst f' : K → _) = κ at hnot hconst
  generalize pullback.fst f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) = p at *
  generalize pullback.snd f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) = q at *
  generalize pullback f' (Spec.map (CommRingCat.ofHom (algebraMap k K))) = Y at *
  obtain ⟨l, hl⟩ : ∃ l, i' (p x) ∈ standardOpen n (Spec (.of k)) l := by
    have : i' (p x) ∈ ⨆ l, standardOpen n (Spec (.of k)) l := by
      rw [iSup_standardOpen]; trivial
    exact Opens.mem_iSup.mp this
  have hex (t : Spec (Y.residueField x)) : Y.fromSpecResidueField x t = x :=
    Scheme.fromSpecResidueField_apply _ _
  generalize Y.fromSpecResidueField x = e at hex
  have ha : ⊤ ≤ (e ≫ p ≫ i') ⁻¹ᵁ standardOpen n (Spec (.of k)) l := by
    intro t _
    change i' (p (e t)) ∈ standardOpen n (Spec (.of k)) l
    rw [hex]
    exact hl
  have hbU : ⊤ ≤ ((e ≫ q) ≫ b) ⁻¹ᵁ standardOpen n (Spec (.of k)) i₀ :=
    fun t _ => hb₀ (show (e ≫ q) t ∈ ⊤ from trivial)
  have heV : ⊤ ≤ e ⁻¹ᵁ (p ⁻¹ᵁ (i' ⁻¹ᵁ standardOpen n (Spec (.of k)) l)) := ha
  have hAp (w : Γ(ℙ(n; Spec (.of k)), standardOpen n (Spec (.of k)) l)) :
      e.appLE _ ⊤ heV (p.app _ (i'.app _ w)) = (e ≫ p ≫ i').appLE _ ⊤ ha w := by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.comp_app]
    rfl
  have hCq (j : n) : e.appTop (κ (c j)) =
      ((e ≫ q) ≫ b).appLE _ ⊤ hbU (coordRatio n (Spec (.of k)) i₀ j) := by
    have h1 : b.appLE _ ⊤ hb₀ ≫ (e ≫ q).appLE ⊤ ⊤ le_top = ((e ≫ q) ≫ b).appLE _ ⊤ hbU :=
      Scheme.Hom.appLE_comp_appLE (e ≫ q) b _ ⊤ ⊤ hb₀ le_top
    have h2 : (e ≫ q).appLE ⊤ ⊤ le_top = q.appTop ≫ e.appTop :=
      (appLE_top_top (e ≫ q)).trans (Scheme.Hom.comp_appTop e q)
    rw [h2] at h1
    rw [hconst]
    exact ConcreteCategory.congr_hom h1 (coordRatio n (Spec (.of k)) i₀ j)
  have hrel (j : n) : (e ≫ p ≫ i').appLE _ ⊤ ha (coordRatio n (Spec (.of k)) l j) =
      ((e ≫ q) ≫ b).appLE _ ⊤ hbU (coordRatio n (Spec (.of k)) i₀ j) *
        (e ≫ p ≫ i').appLE _ ⊤ ha (coordRatio n (Spec (.of k)) l i₀) := by
    have h0 := appTop_eq_zero_of_notMem (F := Y.residueField x) e _ heV _
      ((iff_of_eq (congrArg (fun t => t ∉ Y.basicOpen _) (hex _))).mpr (hnot l j))
    rw [map_sub, _root_.map_mul, hAp, hAp, sub_eq_zero] at h0
    rw [h0]
    congr 1
    rw [← hCq]
    have hm := Scheme.Hom.map_appLE e heV (homOfLE (le_top :
      p ⁻¹ᵁ (i' ⁻¹ᵁ standardOpen n (Spec (.of k)) l) ≤ ⊤)).op
    rw [← CommRingCat.comp_apply]
    have := ConcreteCategory.congr_hom hm (κ (c j))
    exact this.trans (ConcreteCategory.congr_hom (appLE_top_top e) (κ (c j)))
  have habeq := projectiveSpace_hom_eq_of_proportional l i₀ (e ≫ p ≫ i') ((e ≫ q) ≫ b)
    (by simp only [Category.assoc, hi', hb, hcond]) ha hbU hrel
  apply hne
  have ht : (e ≫ q) (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint K :=
    Subsingleton.elim _ _
  refine ⟨p x, ?_⟩
  have hpt := congrArg (fun g : Spec (Y.residueField x) ⟶ ℙ(n; Spec (.of k)) =>
    g (IsLocalRing.closedPoint _)) habeq
  rw [← ht]
  refine Eq.trans ?_ hpt
  change i' (p x) = i' (p (e _))
  exact congrArg (fun t => i' (p t)) (hex _).symm

end

end Fpt.MilneConstant
