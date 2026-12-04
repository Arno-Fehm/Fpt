import Fpt.References.MilneConstant.ThetaTotalGluing
import Fpt.References.MilneConstant.ThetaChartCocycle
import Fpt.References.MilneConstant.ThetaTranslationGluing
import Fpt.References.MilneConstant.ThetaSectionTransport
import Fpt.References.MilneConstant.ThetaInversionTransport
import WeilConjectures.AlgebraicGeometry.Modules.AffineDescent

/-! Graph restrictions and semilinear maps attached to a theta section, as equations in the
category of modules over schemes. -/
namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Scheme.Modules
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open TateGraph

universe u
noncomputable section
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback

section Generic

variable {X P : Scheme.{u}}

/-- A map given on a graph by the fiber of a lift agrees with that lift. -/
theorem chart_total (g : X ⟶ P) (p₁ p₂ : P ⟶ X) (t : X ⟶ X) (g₁ : g ≫ p₁ = 𝟙 X)
    (g₂ : g ≫ p₂ = t) (L : X.Modules) (e : (pb p₁).obj L ⟶ (pb p₂).obj L)
    (S : moduleOverScheme L ⟶ moduleOverScheme L) (hS : S.base = t)
    (hc : (pullbackCompOfEq g p₁ (𝟙 X) g₁ L).inv ≫ (pb g).map e ≫
        (pullbackCompOfEq g p₂ t g₂ L).hom =
      (pullbackId X).hom.app L ≫ S.fiber ≫ (pullbackCongr hS).hom.app L) :
    modulePullbackLift g ((pb p₁).obj L) ≫ (moduleAt P).map e ≫ modulePullbackLift p₂ L =
      modulePullbackLift g ((pb p₁).obj L) ≫ modulePullbackLift p₁ L ≫ S := by
  let v : L ⟶ (pb t).obj L := S.fiber ≫ (pullbackCongr hS).hom.app L
  have hv : (moduleAt X).map v ≫ modulePullbackLift t L = S := moduleAt_fiber_comp_lift S t hS
  have hc' : (pb g).map e ≫ (pullbackCompOfEq g p₂ t g₂ L).hom =
      (pullbackCompOfEq g p₁ (𝟙 X) g₁ L).hom ≫ (pullbackId X).hom.app L ≫ v :=
    (Iso.inv_comp_eq _).mp hc
  have h₂ := modulePullbackLift_compOfEq g p₂ t g₂ L
  have h₁ := modulePullbackLift_compOfEq g p₁ (𝟙 X) g₁ L
  have n := modulePullbackLift_naturality g e
  calc _ = (moduleAt X).map ((pb g).map e) ≫ modulePullbackLift g _ ≫ modulePullbackLift p₂ L :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n.symm).trans (Category.assoc _ _ _))
    _ = (moduleAt X).map ((pb g).map e ≫ (pullbackCompOfEq g p₂ t g₂ L).hom) ≫
          modulePullbackLift t L := by
          rw [(moduleAt X).map_comp, Category.assoc, h₂]
    _ = ((moduleAt X).map (pullbackCompOfEq g p₁ (𝟙 X) g₁ L).hom ≫
          modulePullbackLift (𝟙 X) L) ≫ S := by
          rw [hc', (moduleAt X).map_comp, (moduleAt X).map_comp, modulePullbackLift_id,
            Category.assoc, Category.assoc, hv, Category.assoc]
    _ = _ := by rw [h₁, Category.assoc]

end Generic


section Transport

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [GrpObj A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A)) {L : A.left.Modules}
variable (f : A.left ⟶ A.left)

/-- The semilinear map on a module determined by a linearization of its pullback. -/
def semilinearLift (e : (pb f).obj L ≅ L) : moduleOverScheme L ⟶ moduleOverScheme L :=
  (moduleAt A.left).map e.inv ≫ modulePullbackLift f L

omit [GrpObj A] in
theorem semilinearLift_base (e : (pb f).obj L ≅ L) : (semilinearLift f e).base = f :=
  Category.id_comp f

variable (α : H ≃* H)
variable (hf : ∀ x : H,
  (translateSection (α x).val).left ≫ f = f ≫ (translateSection x.val).left)
variable (s : H →* ThetaGroup H L) (hs : Function.RightInverse s (thetaProjection H L))

/-- A section which agrees with its transport commutes with the semilinear map. -/
theorem thetaSection_comm_of_transport (e : (pb f).obj L ≅ L)
    (inv : thetaTransportSection H f α hf s hs e = s) (x : H) :
    (s (α x)).val.2.asIso.inv ≫ semilinearLift f e =
      semilinearLift f e ≫ (s x).val.2.asIso.inv := by
  let a := thetaSectionEquivariantPair H f α hf s hs x
  have h₁ : (s (α x)).val.2 = moduleIsoAut e (modulePullbackAut f L a) :=
    (congrArg (fun z : H →* ThetaGroup H L => (z (α x)).val.2) inv.symm).trans
      (thetaTransportSection_moduleAut H f α hf s hs e x)
  have h₂ := moduleIsoAut_inverse_intertwines e (modulePullbackAut f L a)
  rw [← h₁] at h₂
  have h₃ : (modulePullbackAut f L a).asIso.inv ≫ modulePullbackLift f L =
      modulePullbackLift f L ≫ (s x).val.2.asIso.inv :=
    modulePullbackMap_fac f L _ _ a.property
  let ε := (moduleAt A.left).mapIso e
  have h₄ : (s (α x)).val.2.asIso.inv ≫ ε.inv = ε.inv ≫ (modulePullbackAut f L a).asIso.inv := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact h₂.symm
  change _ ≫ ε.inv ≫ _ = (ε.inv ≫ _) ≫ _
  rw [← Category.assoc, h₄, Category.assoc, h₃, Category.assoc]

omit [GrpObj A] in
/-- The commutation with a semilinear map is preserved by a semilinear isomorphism. -/
theorem semilinearLift_comp {M : A.left.Modules} (e : (pb f).obj L ≅ L) (d : (pb f).obj M ≅ M)
    (c : L ≅ M) (hc : (pb f).map c.hom ≫ d.hom = e.hom ≫ c.hom) :
    semilinearLift f e ≫ (moduleAt A.left).map c.hom =
      (moduleAt A.left).map c.hom ≫ semilinearLift f d := by
  have h : e.inv ≫ (pb f).map c.hom = c.hom ≫ d.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [semilinearLift, semilinearLift, Category.assoc, ← modulePullbackLift_naturality,
    ← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc]

end Transport

end
end Fpt.MilneConstant
