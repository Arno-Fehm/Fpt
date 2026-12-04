import Fpt.References.MilneConstant.ThetaHomDescent
import Nyll.SchemeTheory.Modules.Descent.ToDescentDataMapBijective

/-! Checking arithmetic descent compatibility on a cover of the overlap. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor Scheme.Modules

universe u v
noncomputable section
set_option quotPrecheck false

open AlgebraicCurves.Geometry.Sheaves.Proofs

/-- Pullbacks of module morphisms to the members of an open cover are
jointly injective. -/
theorem moduleHom_eq_of_openCover {X : Scheme.{u}} (U : X.OpenCover.{v})
    {M N : X.Modules} (a b : M ⟶ N)
    (h : ∀ i, (Scheme.Modules.pullback (U.f i)).map a =
      (Scheme.Modules.pullback (U.f i)).map b) : a = b := by
  let (i : U.I₀) : IsOpenImmersion (U.f i) := U.map_prop i
  refine Scheme_Modules_toDescentData_map_bijective_of_openCover.AlgebraicGeometry.Scheme.Modules.HomZar.restrictFunctor_map_injective
    U.f M N ?_ a b ?_
  · intro y
    obtain ⟨i, x, hx⟩ := U.exists_eq y
    exact ⟨i, x, hx⟩
  · intro i
    let c := restrictFunctorIsoPullback (U.f i)
    exact (cancel_mono (c.hom.app N)).mp
      ((c.hom.naturality a).trans ((congrArg (c.hom.app M ≫ ·) (h i)).trans
        (c.hom.naturality b).symm))

variable {X Y : Scheme.{u}} (q : X ⟶ Y)

local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁
local notation "D[" L "]" => ((𝓜).toDescentData (fun _ : Unit => q)).obj L

set_option maxHeartbeats 1000000 in
/-- An isomorphism of base-changed line bundles descends uniquely when
its compatibility with the Čech transition can be checked on each
open chart of the double overlap. -/
theorem existsUnique_lineBundle_iso_of_cech_cover [IsAffineHom q] [Flat q] [Surjective q]
    (sq : ChosenPullback q q) (triple : ChosenPullback₃ sq sq sq)
    (U : sq.pullback.OpenCover.{v})
    (M N : Y.Modules) [M.IsInvertible] [N.IsInvertible]
    (e : (Scheme.Modules.pullback q).obj M ≅ (Scheme.Modules.pullback q).obj N)
    (compatibility : ∀ i, (Scheme.Modules.pullback (U.f i)).map
      ((Scheme.Modules.pullback sq.p₁).map e.hom ≫
        (D[N]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂) =
      (Scheme.Modules.pullback (U.f i)).map
        ((D[M]).hom sq.p (i₁ := ()) (i₂ := ()) sq.p₁ sq.p₂ sq.hp₁ sq.hp₂ ≫
          (Scheme.Modules.pullback sq.p₂).map e.hom)) :
    ∃! d : M ≅ N, (Scheme.Modules.pullback q).mapIso d = e :=
  existsUnique_lineBundle_iso_of_cech q sq triple M N e
    (moduleHom_eq_of_openCover U _ _ compatibility)

end
end Fpt.MilneConstant
