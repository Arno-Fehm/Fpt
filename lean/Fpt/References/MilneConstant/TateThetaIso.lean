import Fpt.References.MilneConstant.TateThetaScalarActions

/-! Changing the line bundle by an isomorphism preserves translation lifts and scalars. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory Scheme.Modules

universe u
noncomputable section

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Conjugate module automorphisms by an isomorphism over the identity. -/
def moduleIsoAut (e : M ≅ N) : Aut (moduleOverScheme M) ≃* Aut (moduleOverScheme N) :=
  Aut.autMulEquivOfIso ((moduleAt X).mapIso e)

@[simp] theorem moduleIsoAut_inv_base (e : M ≅ N) (a : Aut (moduleOverScheme M)) :
    ((moduleIsoAut e a).asIso.inv).base = a.asIso.inv.base := by
  change (𝟙 X ≫ a.asIso.inv.base) ≫ 𝟙 X = a.asIso.inv.base
  rw [Category.id_comp, Category.comp_id]

variable {k : Type u} [Field k] [X.Over (Spec (.of k))] [M.IsInvertible] [N.IsInvertible]

/-- Changing a line bundle by an isomorphism preserves its scalar automorphisms. -/
theorem moduleIsoAut_fieldScalar (e : M ≅ N) (c : kˣ) :
    moduleIsoAut e ((moduleAt X).mapAut M (moduleFieldScalar M c)) =
      (moduleAt X).mapAut N (moduleFieldScalar N c) := by
  apply Aut.ext
  apply Iso.ext
  change (moduleAt X).map e.inv ≫ ((moduleAt X).map (moduleFieldScalar M c).asIso.hom ≫
    (moduleAt X).map e.hom) = (moduleAt X).map (moduleFieldScalar N c).asIso.hom
  rw [← Functor.map_comp, ← Functor.map_comp, moduleFieldScalar_hom, moduleFieldScalar_hom]
  congr 1
  rw [← Category.assoc, ← smulHom_naturality, Category.assoc, e.inv_hom_id, Category.comp_id]

end
end Fpt.MilneConstant
