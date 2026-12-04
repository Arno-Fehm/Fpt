import Fpt.References.MilneConstant.TateThetaScalarTransport

/-! Semilinear transport of the scalar in a theta commutator. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section

variable {k : Type u} [Field k]
variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
variable (f : X ⟶ Y) (σ : k →+* k)

private theorem appTop_globalSectionsRingHom_semilinear
    (hf : f ≫ (Y ↘ Spec (.of k)) =
      (X ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom σ)) (c : k) :
    f.appTop (Scheme.globalSectionsRingHom k (X := Y) c) =
      Scheme.globalSectionsRingHom k (X := X) (σ c) := by
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Y ↘ Spec (.of k)).appTop ≫ f.appTop) c =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appTop) (σ c)
  rw [← Scheme.Hom.comp_appTop, hf, Scheme.Hom.comp_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

variable (L : Y.Modules) [L.IsInvertible]

/-- Semilinear pullback acts on constant scalar automorphisms by the field map. -/
theorem pullback_mapAut_fieldScalar_semilinear
    (hf : f ≫ (Y ↘ Spec (.of k)) =
      (X ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom σ)) (c : kˣ) :
    (Scheme.Modules.pullback f).mapAut L (moduleFieldScalar L c) =
      moduleFieldScalar ((Scheme.Modules.pullback f).obj L) (Units.map σ.toMonoidHom c) := by
  apply Aut.ext
  apply Iso.ext
  change (Scheme.Modules.pullback f).map (moduleFieldScalar L c).asIso.hom =
    (moduleFieldScalar ((Scheme.Modules.pullback f).obj L) (Units.map σ.toMonoidHom c)).asIso.hom
  rw [moduleFieldScalar_hom, moduleFieldScalar_hom, pullback_map_smulHom,
    appTop_globalSectionsRingHom_semilinear f σ hf]
  rfl

/-- The theta commutator under a semilinear pullback transforms by the field map. -/
theorem modulePullbackAut_commutator_semilinear
    (hf : f ≫ (Y ↘ Spec (.of k)) =
      (X ↘ Spec (.of k)) ≫ Spec.map (CommRingCat.ofHom σ))
    (a b : equivariantModuleAut f L) (hbase : Commute a.val.1 b.val.1) (c : kˣ)
    (hscalar : ⁅a.val.2, b.val.2⁆ = (moduleAt Y).mapAut L (moduleFieldScalar L c)) :
    ⁅modulePullbackAut f L a, modulePullbackAut f L b⁆ =
      (moduleAt X).mapAut _ (moduleFieldScalar ((Scheme.Modules.pullback f).obj L)
        (Units.map σ.toMonoidHom c)) := by
  have h : ⁅a, b⁆ = modulePullbackVerticalAut f L (moduleFieldScalar L c) := by
    apply Subtype.ext
    exact Prod.ext hbase.commutator_eq hscalar
  rw [← map_commutatorElement, h, modulePullbackAut_vertical,
    pullback_mapAut_fieldScalar_semilinear f σ L hf]

end
end Fpt.MilneConstant
