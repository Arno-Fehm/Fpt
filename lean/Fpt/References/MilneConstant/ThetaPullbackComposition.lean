import Fpt.References.MilneConstant.ThetaCechDescent

/-! Checking composition after identifying the three pulled-back modules. -/
namespace Fpt.MilneConstant
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
noncomputable section
universe u
set_option quotPrecheck false
local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

set_option backward.isDefEq.respectTransparency false in
theorem map_comp_eq_of_pullHom_comp {X Y Z : Scheme.{u}} (p : X ⟶ Y)
    {a b c : Y ⟶ Z} {a' b' c' : X ⟶ Z}
    (ha : p ≫ a = a') (hb : p ≫ b = b') (hc : p ≫ c = c') (L : Z.Modules)
    (f : (Scheme.Modules.pullback a).obj L ⟶ (Scheme.Modules.pullback b).obj L)
    (g : (Scheme.Modules.pullback b).obj L ⟶ (Scheme.Modules.pullback c).obj L)
    (t : (Scheme.Modules.pullback a).obj L ⟶ (Scheme.Modules.pullback c).obj L)
    (h : pullHom (F := 𝓜) f p a' b' ha hb ≫ pullHom (F := 𝓜) g p b' c' hb hc =
      pullHom (F := 𝓜) t p a' c' ha hc) :
    (Scheme.Modules.pullback p).map (f ≫ g) = (Scheme.Modules.pullback p).map t := by
  change ((𝓜).map p.op.toLoc).toFunctor.map (f ≫ g) = _
  rw [Functor.map_comp, map_eq_pullHom (F := 𝓜) f p a' b' ha hb,
    map_eq_pullHom (F := 𝓜) g p b' c' hb hc]
  change _ = ((𝓜).map p.op.toLoc).toFunctor.map t
  rw [map_eq_pullHom (F := 𝓜) t p a' c' ha hc]
  simp only [Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app, Iso.hom_inv_id,
    Cat.Hom₂.id_app, Category.id_comp]
  rw [reassoc_of% h]

end
end Fpt.MilneConstant
