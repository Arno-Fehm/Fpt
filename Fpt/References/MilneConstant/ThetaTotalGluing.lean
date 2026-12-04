import Fpt.References.MilneConstant.ThetaPullbackInterchange
import Fpt.References.MilneConstant.ThetaDisjointGluing
import WeilConjectures.AlgebraicGeometry.Modules.PullbackUnit

/-! Equality of maps in the category of modules over schemes is local on the source, and a map
built from a permuted family of local maps commutes with a semilinear map. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor CategoryTheory.Functor AlgebraicGeometry
open Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback
local notation "𝓟" => CoGrothendieck.forget modulePullbackPseudofunctor

variable {X Y Z : Scheme.{u}}

/-- A morphism to a pulled-back module followed by the Cartesian lift. -/
theorem moduleAt_comp_lift (f : X ⟶ Y) {M : X.Modules} {L : Y.Modules}
    (a : M ⟶ (pb f).obj L) :
    (moduleAt X).map a ≫ modulePullbackLift f L =
      (⟨f, a⟩ : moduleOverScheme M ⟶ moduleOverScheme L) := by
  apply CoGrothendieck.Hom.ext _ _ (Category.id_comp f)
  have h := CoGrothendieck.Hom.congr (Category.id_comp (modulePullbackLift f L))
  have hp := congrArg (fun q : X ⟶ Y => (pb q).obj L) (Category.id_comp f).symm
  change (a ≫ (pullbackId X).inv.app ((pb f).obj L)) ≫
      (pb (𝟙 X)).map (𝟙 ((pb f).obj L)) ≫ (pullbackComp (𝟙 X) f).hom.app L = a ≫ eqToHom hp
  change (pullbackId X).inv.app ((pb f).obj L) ≫
      (pb (𝟙 X)).map (𝟙 ((pb f).obj L)) ≫ (pullbackComp (𝟙 X) f).hom.app L =
        𝟙 ((pb f).obj L) ≫ eqToHom hp at h
  simpa only [Category.assoc, Category.id_comp] using congrArg (a ≫ ·) h

/-- The fiber of a morphism, seen over a prescribed base. -/
theorem moduleAt_fiber_comp_lift {M : X.Modules} {L : Y.Modules}
    (t : moduleOverScheme M ⟶ moduleOverScheme L) (f : X ⟶ Y) (h : t.base = f) :
    (moduleAt X).map (t.fiber ≫ (pullbackCongr h).hom.app L) ≫ modulePullbackLift f L = t := by
  subst h
  rw [moduleAt_comp_lift]
  apply CoGrothendieck.Hom.ext _ _ rfl
  change t.fiber ≫ 𝟙 _ = t.fiber ≫ eqToHom rfl
  rfl

/-- Cancellation of the Cartesian lift. -/
theorem modulePullbackLift_cancel (f : X ⟶ Y) (L : Y.Modules)
    {a : CoGrothendieck modulePullbackPseudofunctor}
    (u v : a ⟶ moduleOverScheme ((pb f).obj L)) (hb : u.base = v.base)
    (h : u ≫ modulePullbackLift f L = v ≫ modulePullbackLift f L) : u = v := by
  have : Functor.IsStronglyCartesian 𝓟 f (modulePullbackLift f L) :=
    CoGrothendieck.isStronglyCartesian_homCartesianLift (F := modulePullbackPseudofunctor) L f
  have hu : IsHomLift 𝓟 u.base u := IsHomLift.map 𝓟 u
  have hv : IsHomLift 𝓟 u.base v := hb ▸ IsHomLift.map 𝓟 v
  exact Functor.IsStronglyCartesian.ext 𝓟 f (modulePullbackLift f L) u.base h

theorem moduleAt_map_injective {M N : X.Modules} {a b : M ⟶ N}
    (h : (moduleAt X).map a = (moduleAt X).map b) : a = b := by
  have hf := CoGrothendieck.Hom.congr h
  change a ≫ (pullbackId X).inv.app _ = (b ≫ (pullbackId X).inv.app _) ≫ eqToHom rfl at hf
  rw [eqToHom_refl, Category.comp_id] at hf
  exact (cancel_mono ((pullbackId X).app _).inv).mp hf

/-- The Cartesian lift of the identity is the canonical isomorphism. -/
theorem modulePullbackLift_id (L : X.Modules) :
    (moduleAt X).map ((pullbackId X).hom.app L) = modulePullbackLift (𝟙 X) L := by
  apply CoGrothendieck.Hom.ext _ _ (show (𝟙 X : X ⟶ X) = 𝟙 X from rfl)
  change (pullbackId X).hom.app L ≫ (pullbackId X).inv.app L = 𝟙 _ ≫ eqToHom rfl
  rw [Iso.hom_inv_id_app, eqToHom_refl, Category.comp_id]

/-- The comparison for a factorization intertwines the Cartesian lifts. -/
@[reassoc]
theorem modulePullbackLift_compOfEq (g : X ⟶ Y) (p : Y ⟶ Z) (r : X ⟶ Z) (w : g ≫ p = r)
    (L : Z.Modules) :
    (moduleAt X).map (pullbackCompOfEq g p r w L).hom ≫ modulePullbackLift r L =
      modulePullbackLift g ((pb p).obj L) ≫ modulePullbackLift p L := by
  subst r
  have hr : (pullbackCompOfEq g p (g ≫ p) rfl L).hom = (pullbackComp g p).hom.app L := by
    change (pullbackComp g p).hom.app L ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hr]
  exact modulePullbackLift_comp g p L

@[reassoc]
theorem modulePullbackLift_compOfEq_inv (g : X ⟶ Y) (p : Y ⟶ Z) (r : X ⟶ Z) (w : g ≫ p = r)
    (L : Z.Modules) :
    (moduleAt X).map (pullbackCompOfEq g p r w L).inv ≫
      modulePullbackLift g ((pb p).obj L) ≫ modulePullbackLift p L = modulePullbackLift r L := by
  rw [← modulePullbackLift_compOfEq g p r w L]
  exact ((moduleAt X).mapIso (pullbackCompOfEq g p r w L)).inv_hom_id_assoc _

/-- Maps in the category of modules over schemes agree when they agree on a cover. -/
theorem modules_total_hom_ext_on_cover (U : X.OpenCover) {M : X.Modules} {L : Y.Modules}
    (u v : moduleOverScheme M ⟶ moduleOverScheme L) (hb : u.base = v.base)
    (h : ∀ i, modulePullbackLift (U.f i) M ≫ u = modulePullbackLift (U.f i) M ≫ v) : u = v := by
  have hu := moduleAt_fiber_comp_lift u u.base rfl
  have hv := moduleAt_fiber_comp_lift v u.base hb.symm
  let a : M ⟶ (pb u.base).obj L := u.fiber ≫ (pullbackCongr (rfl : u.base = u.base)).hom.app L
  let b : M ⟶ (pb u.base).obj L := v.fiber ≫ (pullbackCongr hb.symm).hom.app L
  have ha : (moduleAt X).map a ≫ modulePullbackLift u.base L = u := hu
  have hb' : (moduleAt X).map b ≫ modulePullbackLift u.base L = v := hv
  have hab : a = b := by
    apply modules_hom_ext_on_cover U
    intro i
    apply moduleAt_map_injective
    refine modulePullbackLift_cancel (U.f i) _ _ _ (by rfl) ?_
    rw [modulePullbackLift_naturality, modulePullbackLift_naturality]
    refine modulePullbackLift_cancel u.base L _ _ (by rfl) ?_
    rw [Category.assoc, Category.assoc, ha, hb']
    exact h i
  rw [← ha, ← hb', hab]

/-- Semilinear equivariance of a map which is given on a cover by a family of maps permuted
by the semilinear map. -/
theorem comm_of_charts {ι : Type u} (g : ι → (X ⟶ Y)) [∀ h, IsOpenImmersion (g h)]
    (covers : ∀ y : Y, ∃ h, y ∈ Set.range (g h))
    {N₁ N₂ : Y.Modules} {L : X.Modules} {τ : Y ⟶ Y} {ρ : X ⟶ X}
    (E : moduleOverScheme N₁ ⟶ moduleOverScheme N₂)
    (Λ₁ : moduleOverScheme N₁ ⟶ moduleOverScheme L)
    (Λ₂ : moduleOverScheme N₂ ⟶ moduleOverScheme L)
    (φ : moduleOverScheme L ⟶ moduleOverScheme L)
    (Φ₁ : moduleOverScheme N₁ ⟶ moduleOverScheme N₁) (hΦ₁ : Φ₁.base = τ)
    (Φ₂ : moduleOverScheme N₂ ⟶ moduleOverScheme N₂)
    (hbase : (Φ₁ ≫ E).base = (E ≫ Φ₂).base)
    (cancel : ∀ u v : moduleOverScheme N₁ ⟶ moduleOverScheme N₂, u.base = v.base →
      u ≫ Λ₂ = v ≫ Λ₂ → u = v)
    (c₁ : Φ₁ ≫ Λ₁ = Λ₁ ≫ φ) (c₂ : Φ₂ ≫ Λ₂ = Λ₂ ≫ φ)
    (α : ι → ι) (hα : Function.Surjective α) (hg : ∀ h, g (α h) ≫ τ = ρ ≫ g h)
    (S : ι → (moduleOverScheme L ⟶ moduleOverScheme L))
    (hS : ∀ h, S (α h) ≫ φ = φ ≫ S h)
    (charts : ∀ h, modulePullbackLift (g h) N₁ ≫ E ≫ Λ₂ =
      modulePullbackLift (g h) N₁ ≫ Λ₁ ≫ S h) :
    Φ₁ ≫ E = E ≫ Φ₂ := by
  apply cancel _ _ hbase
  let U : Y.OpenCover := Scheme.Cover.mkOfCovers ι (fun _ => X) g covers
  refine modules_total_hom_ext_on_cover U _ _ (congrArg (· ≫ Λ₂.base) hbase) fun j => ?_
  have key (h : ι) : modulePullbackLift (g (α h)) N₁ ≫ (Φ₁ ≫ E) ≫ Λ₂ =
      modulePullbackLift (g (α h)) N₁ ≫ (E ≫ Φ₂) ≫ Λ₂ := by
    -- factor the permuted chart through the original one
    let t := modulePullbackLift (g (α h)) N₁ ≫ Φ₁
    have ht : t.base = ρ ≫ g h := by
      change g (α h) ≫ Φ₁.base = _
      rw [hΦ₁, hg]
    let ψ := (moduleAt X).map ((t.fiber ≫ (pullbackCongr ht).hom.app N₁) ≫
      (pullbackCompOfEq ρ (g h) _ rfl N₁).inv) ≫ modulePullbackLift ρ _
    have hψ : ψ ≫ modulePullbackLift (g h) N₁ = modulePullbackLift (g (α h)) N₁ ≫ Φ₁ := by
      change (_ ≫ _) ≫ _ = t
      rw [Functor.map_comp, Category.assoc, Category.assoc, modulePullbackLift_compOfEq_inv]
      exact moduleAt_fiber_comp_lift t _ ht
    calc _ = (modulePullbackLift (g (α h)) N₁ ≫ Φ₁) ≫ E ≫ Λ₂ := by simp only [Category.assoc]
      _ = ψ ≫ modulePullbackLift (g h) N₁ ≫ Λ₁ ≫ S h := by
        rw [← hψ, Category.assoc, charts]
      _ = modulePullbackLift (g (α h)) N₁ ≫ (Φ₁ ≫ Λ₁) ≫ S h := by
        rw [← Category.assoc, hψ]
        simp only [Category.assoc]
      _ = modulePullbackLift (g (α h)) N₁ ≫ Λ₁ ≫ S (α h) ≫ φ := by
        rw [c₁, hS, Category.assoc]
      _ = (modulePullbackLift (g (α h)) N₁ ≫ E ≫ Λ₂) ≫ φ := by
        rw [charts]
        simp only [Category.assoc]
      _ = _ := by
        simp only [Category.assoc, c₂]
  obtain ⟨h, rfl⟩ := hα j
  exact key h

end
end Fpt.MilneConstant
