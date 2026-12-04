import Fpt.References.MilneConstant.TateTorsionTranslation
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-! The theta group on a subgroup of rational sections of an abelian variety. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open CategoryTheory.Pseudofunctor Opposite

universe u
noncomputable section

variable {k : Type u} [Field k]
variable {A : Over (Spec (.of k))} [GrpObj A]

@[simp] theorem translateSection_one :
    translateSection (1 : 𝟙_ (Over (Spec (.of k))) ⟶ A) = 𝟙 A := by
  rw [translateSection, MonObj.comp_one, _root_.mul_one]

theorem translateSection_comp (x y : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    translateSection x ≫ translateSection y = translateSection (x * y) := by
  simp only [translateSection, MonObj.comp_mul, Category.comp_id, ← Category.assoc, comp_toUnit,
    _root_.mul_assoc]

/-- The category whose maps are a base map and a module map to the pullback. -/
abbrev modulePullbackPseudofunctor :=
  (Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

/-- The object consisting of a scheme and a module on it. -/
abbrev moduleOverScheme {X : Scheme.{u}} (L : X.Modules) :
    CoGrothendieck modulePullbackPseudofunctor :=
  ⟨X, L⟩

private lemma pullbackCongr_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (L : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app L = eqToHom (h ▸ rfl) := by
  subst g
  rfl

private def moduleLift {X : Scheme.{u}} {L : X.Modules} (f : X ⟶ X)
    (e : L ≅ (Scheme.Modules.pullback f).obj L) :
    moduleOverScheme L ⟶ moduleOverScheme L :=
  ⟨f, e.hom⟩

private def moduleLiftLeftInverseFiber {X : Scheme.{u}} {L : X.Modules}
    {f g : X ⟶ X} (hgf : g ≫ f = 𝟙 X)
    (e : L ≅ (Scheme.Modules.pullback f).obj L) :
    L ≅ (Scheme.Modules.pullback g).obj L :=
  ((Scheme.Modules.pullbackId X).app L).symm ≪≫
    (Scheme.Modules.pullbackCongr hgf.symm).app L ≪≫
    ((Scheme.Modules.pullbackComp g f).app L).symm ≪≫
    (Scheme.Modules.pullback g).mapIso e.symm

private theorem moduleLift_leftInverse {X : Scheme.{u}} {L : X.Modules}
    {f g : X ⟶ X} (hgf : g ≫ f = 𝟙 X)
    (e : L ≅ (Scheme.Modules.pullback f).obj L) :
    moduleLift g (moduleLiftLeftInverseFiber hgf e) ≫ moduleLift f e = 𝟙 _ := by
  apply CoGrothendieck.Hom.ext _ _ hgf
  change (((Scheme.Modules.pullbackId X).inv.app L) ≫
    (Scheme.Modules.pullbackCongr hgf.symm).hom.app L ≫
    (Scheme.Modules.pullbackComp g f).inv.app L ≫ (Scheme.Modules.pullback g).map e.inv) ≫
      (Scheme.Modules.pullback g).map e.hom ≫ (Scheme.Modules.pullbackComp g f).hom.app L =
    (Scheme.Modules.pullbackId X).inv.app L ≫ eqToHom _
  simp only [Category.assoc, ← (Scheme.Modules.pullback g).map_comp_assoc, e.inv_hom_id,
    pullbackCongr_hom_app]
  rw [(Scheme.Modules.pullback g).map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

private def moduleLiftIso {X : Scheme.{u}} {L : X.Modules} {f g : X ⟶ X}
    (hgf : g ≫ f = 𝟙 X) (hfg : f ≫ g = 𝟙 X)
    (e : L ≅ (Scheme.Modules.pullback f).obj L) :
    moduleOverScheme L ≅ moduleOverScheme L where
  hom := moduleLift f e
  inv := moduleLift g (moduleLiftLeftInverseFiber hgf e)
  inv_hom_id := moduleLift_leftInverse hgf e
  hom_inv_id := by
    have h₁ := moduleLift_leftInverse hgf e
    have h₂ := moduleLift_leftInverse hfg (moduleLiftLeftInverseFiber hgf e)
    have he := congrArg (· ≫ moduleLift f e) h₂
    rw [Category.assoc, h₁, Category.comp_id, Category.id_comp] at he
    rw [← he, h₂]

variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) (L : A.left.Modules)

/-- A theta-group element is a translation in `H` and an automorphism of the
module over that translation. Multiplication composes both maps coherently. -/
def thetaSubgroup : Subgroup (H × Aut (moduleOverScheme L)) where
  carrier := {a | a.2.asIso.inv.base = (translateSection a.1.val).left}
  one_mem' := by
    change 𝟙 A.left = (translateSection 1).left
    rw [translateSection_one, Over.id_left]
  mul_mem' {a b} ha hb := by
    change a.2.asIso.inv.base = _ at ha
    change b.2.asIso.inv.base = _ at hb
    change a.2.asIso.inv.base ≫ b.2.asIso.inv.base = (translateSection (a.1.val * b.1.val)).left
    rw [ha, hb, ← translateSection_comp, Over.comp_left]
  inv_mem' {a} ha := by
    change a.2.asIso.inv.base = _ at ha
    change a.2.asIso.hom.base = (translateSection a.1.val⁻¹).left
    have h := congrArg (fun t : moduleOverScheme L ⟶ moduleOverScheme L => t.base)
      a.2.asIso.inv_hom_id
    change a.2.asIso.inv.base ≫ a.2.asIso.hom.base = 𝟙 A.left at h
    have h' : (translateSection a.1.val⁻¹).left ≫ a.2.asIso.inv.base = 𝟙 A.left := by
      rw [ha, ← Over.comp_left, translateSection_comp, inv_mul_cancel, translateSection_one,
        Over.id_left]
    rw [← Category.id_comp a.2.asIso.hom.base, ← h', Category.assoc, h, Category.comp_id]

/-- The theta group of `L` above the group of sections `H`. -/
abbrev ThetaGroup := thetaSubgroup H L

/-- Forget the lift of the translation to the line bundle. -/
def thetaProjection : ThetaGroup H L →* H :=
  (MonoidHom.fst H (Aut (moduleOverScheme L))).comp (thetaSubgroup H L).subtype

/-- A translation isomorphism lifts the point to the theta group. -/
def thetaLift (x : H) (e : L ≅ overPullback (translateSection x.val) L) : ThetaGroup H L :=
  ⟨(x, .of (moduleLiftIso
      (f := (translateSection x.val).left) (g := (translateSection x.val⁻¹).left)
      (by rw [← Over.comp_left, translateSection_comp, inv_mul_cancel, translateSection_one,
        Over.id_left])
      (by rw [← Over.comp_left, translateSection_comp, mul_inv_cancel, translateSection_one,
        Over.id_left]) e).symm), rfl⟩

@[simp] theorem thetaProjection_thetaLift (x : H)
    (e : L ≅ overPullback (translateSection x.val) L) :
    thetaProjection H L (thetaLift H L x e) = x := rfl

/-- Regard a module morphism as a morphism over the identity of its scheme. -/
abbrev moduleAt (X : Scheme.{u}) : X.Modules ⥤ CoGrothendieck modulePullbackPseudofunctor where
  obj := moduleOverScheme
  map {M N} f := ⟨𝟙 X, f ≫ (Scheme.Modules.pullbackId X).inv.app N⟩
  map_id M := by
    apply CoGrothendieck.Hom.ext _ _ rfl
    change 𝟙 M ≫ (Scheme.Modules.pullbackId X).inv.app M =
      (Scheme.Modules.pullbackId X).inv.app M ≫ eqToHom rfl
    simp
  map_comp {M N P} f g := by
    apply CoGrothendieck.Hom.ext _ _ (Category.id_comp _).symm
    let b : moduleOverScheme N ⟶ moduleOverScheme P :=
      ⟨𝟙 X, g ≫ (Scheme.Modules.pullbackId X).inv.app P⟩
    have h := CoGrothendieck.Hom.congr (Category.id_comp b).symm
    have hp := congrArg (fun t : X ⟶ X => (Scheme.Modules.pullback t).obj P)
      (Category.id_comp (𝟙 X))
    change (f ≫ g) ≫ (Scheme.Modules.pullbackId X).inv.app P =
      (f ≫ (Scheme.Modules.pullbackId X).inv.app N) ≫
        (Scheme.Modules.pullback (𝟙 X)).map (g ≫ (Scheme.Modules.pullbackId X).inv.app P) ≫
        (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).hom.app P ≫ eqToHom hp
    change g ≫ (Scheme.Modules.pullbackId X).inv.app P =
      ((Scheme.Modules.pullbackId X).inv.app N ≫
        (Scheme.Modules.pullback (𝟙 X)).map (g ≫ (Scheme.Modules.pullbackId X).inv.app P) ≫
        (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).hom.app P) ≫ eqToHom hp at h
    simpa only [Category.assoc] using congrArg (f ≫ ·) h

private instance moduleAt_faithful (X : Scheme.{u}) : (moduleAt X).Faithful where
  map_injective h := by
    have hf := CoGrothendieck.Hom.congr h
    change _ ≫ (Scheme.Modules.pullbackId X).inv.app _ =
      (_ ≫ (Scheme.Modules.pullbackId X).inv.app _) ≫ eqToHom rfl at hf
    rw [eqToHom_refl, Category.comp_id] at hf
    exact (cancel_mono ((Scheme.Modules.pullbackId X).app _).inv).mp hf

/-- A vertical map commutes with a map above a scheme endomorphism when its pullback
commutes with the map on modules. -/
theorem moduleAt_comm_of_fiber_comm {X : Scheme.{u}} {N : X.Modules}
    (f : N ⟶ N) (t : moduleOverScheme N ⟶ moduleOverScheme N)
    (hc : f ≫ t.fiber = t.fiber ≫ (Scheme.Modules.pullback t.base).map f) :
    (moduleAt X).map f ≫ t = t ≫ (moduleAt X).map f := by
  let g : X ⟶ X := t.base
  let φ : N ⟶ (Scheme.Modules.pullback g).obj N := t.fiber
  change f ≫ φ = φ ≫ (Scheme.Modules.pullback g).map f at hc
  let b : moduleOverScheme N ⟶ moduleOverScheme N := ⟨g, f ≫ φ⟩
  have hl : (moduleAt X).map f ≫ t = b := by
    apply CoGrothendieck.Hom.ext _ _ (Category.id_comp g)
    have h := CoGrothendieck.Hom.congr (Category.id_comp t)
    have hp := congrArg (fun q : X ⟶ X => (Scheme.Modules.pullback q).obj N)
      (Category.id_comp g).symm
    change (f ≫ (Scheme.Modules.pullbackId X).inv.app N) ≫
        (Scheme.Modules.pullback (𝟙 X)).map φ ≫
        (Scheme.Modules.pullbackComp (𝟙 X) g).hom.app N = (f ≫ φ) ≫ eqToHom hp
    change (Scheme.Modules.pullbackId X).inv.app N ≫
        (Scheme.Modules.pullback (𝟙 X)).map φ ≫
        (Scheme.Modules.pullbackComp (𝟙 X) g).hom.app N = φ ≫ eqToHom hp at h
    simpa only [Category.assoc] using congrArg (f ≫ ·) h
  have hr : t ≫ (moduleAt X).map f = b := by
    apply CoGrothendieck.Hom.ext _ _ (Category.comp_id g)
    have h := CoGrothendieck.Hom.congr (Category.comp_id t)
    have hp := congrArg (fun q : X ⟶ X => (Scheme.Modules.pullback q).obj N)
      (Category.comp_id g).symm
    change φ ≫ (Scheme.Modules.pullback g).map (f ≫ (Scheme.Modules.pullbackId X).inv.app N) ≫
        (Scheme.Modules.pullbackComp g (𝟙 X)).hom.app N = (f ≫ φ) ≫ eqToHom hp
    change φ ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).inv.app N) ≫
        (Scheme.Modules.pullbackComp g (𝟙 X)).hom.app N = φ ≫ eqToHom hp at h
    calc
      _ = (φ ≫ (Scheme.Modules.pullback g).map f) ≫
          (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).inv.app N) ≫
          (Scheme.Modules.pullbackComp g (𝟙 X)).hom.app N := by
        rw [(Scheme.Modules.pullback g).map_comp]
        simp only [Category.assoc]
      _ = _ := by
        rw [← hc]
        simpa only [Category.assoc] using congrArg (f ≫ ·) h
  exact hl.trans hr.symm

private theorem moduleAt_lift_hom {X : Scheme.{u}} {M N : X.Modules}
    (f : moduleOverScheme M ⟶ moduleOverScheme N) (hf : f.base = 𝟙 X) :
    ∃ g : M ⟶ N, (moduleAt X).map g = f := by
  obtain ⟨f, φ⟩ := f
  change f = 𝟙 X at hf
  subst f
  change M ⟶ (Scheme.Modules.pullback (𝟙 X)).obj N at φ
  refine ⟨φ ≫ (Scheme.Modules.pullbackId X).hom.app N, ?_⟩
  have hbase : ((moduleAt X).map (φ ≫ (Scheme.Modules.pullbackId X).hom.app N)).base =
      (⟨𝟙 X, φ⟩ : moduleOverScheme M ⟶ moduleOverScheme N).base := rfl
  apply CoGrothendieck.Hom.ext _ _ hbase
  change (φ ≫ ((Scheme.Modules.pullbackId X).app N).hom) ≫
    ((Scheme.Modules.pullbackId X).app N).inv = φ ≫ eqToHom rfl
  rw [Category.assoc, Iso.hom_inv_id, eqToHom_refl]

/-- Ordinary line-bundle automorphisms are theta-group automorphisms over the identity. -/
def thetaKernelMap : Aut L →* (thetaProjection H L).ker where
  toFun a := ⟨⟨(1, (moduleAt A.left).mapAut L a), by
    change 𝟙 A.left = (translateSection 1).left
    rw [translateSection_one, Over.id_left]⟩, rfl⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (map_one ((moduleAt A.left).mapAut L))
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (_root_.one_mul _).symm (map_mul ((moduleAt A.left).mapAut L) a b)

/-- The kernel of the theta projection is exactly the automorphism group of the module. -/
noncomputable def thetaKernelEquiv : Aut L ≃* (thetaProjection H L).ker :=
  MulEquiv.ofBijective (thetaKernelMap H L) <| by
    constructor
    · intro a b hab
      have h := congrArg (fun w : (thetaProjection H L).ker => w.val.val.2.asIso.hom) hab
      exact Aut.ext (Iso.ext ((moduleAt A.left).map_injective h))
    · intro a
      have ha : a.val.val.1 = 1 := a.property
      let e := a.val.val.2.asIso
      have hi : e.inv.base = 𝟙 A.left := by
        have h := a.val.property
        change e.inv.base = (translateSection a.val.val.1.val).left at h
        rwa [ha, Subgroup.coe_one, translateSection_one, Over.id_left] at h
      have hh := congrArg (fun t : moduleOverScheme L ⟶ moduleOverScheme L => t.base) e.inv_hom_id
      change e.inv.base ≫ e.hom.base = 𝟙 A.left at hh
      rw [hi, Category.id_comp] at hh
      obtain ⟨f, hf⟩ := moduleAt_lift_hom e.hom hh
      obtain ⟨g, hg⟩ := moduleAt_lift_hom e.inv hi
      refine ⟨.of ⟨f, g, ?_, ?_⟩, ?_⟩
      · apply (moduleAt A.left).map_injective
        rw [Functor.map_comp, hf, hg, e.hom_inv_id]
        exact ((moduleAt A.left).map_id L).symm
      · apply (moduleAt A.left).map_injective
        rw [Functor.map_comp, hf, hg, e.inv_hom_id]
        exact ((moduleAt A.left).map_id L).symm
      · apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext ha.symm (Aut.ext (Iso.ext hf))

/-- Every section of an `m`-torsion subgroup lifts for the `m`th tensor power. -/
theorem thetaProjection_surjective [IsAbelianVariety A] (M : A.left.Modules) [M.IsInvertible] (m : ℕ)
    (htorsion : ∀ x : H, x.val ^ m = 1) :
    Function.Surjective (thetaProjection H (M.tensorPow m)) := by
  intro x
  obtain ⟨e⟩ := nonempty_iso_translateSection_tensorPow M x.val m (htorsion x)
  exact ⟨thetaLift H (M.tensorPow m) x e.symm, rfl⟩

variable (s : H →* ThetaGroup H L) (hs : Function.RightInverse s (thetaProjection H L))

include hs in
/-- The lift provided by a section of the theta projection is over the specified translation. -/
theorem thetaSection_lift_base (x : H) :
    (s x).val.2.asIso.inv.base = (translateSection x.val).left := by
  have h : (s x).val.1 = x := hs x
  exact (s x).property.trans (congrArg (fun y : H => (translateSection y.val).left) h)

/-- A theta section satisfies the translation cocycle by composition in the module category
over schemes. -/
theorem thetaSection_lift_comp (x y : H) :
    (s (x * y)).val.2.asIso.inv =
      (s x).val.2.asIso.inv ≫ (s y).val.2.asIso.inv := by
  rw [map_mul]
  rfl

end
end Fpt.MilneConstant
