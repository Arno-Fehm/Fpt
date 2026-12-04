import Fpt.References.MilneConstant.TateThetaGaloisModel

/-! Naturality of the semilinear scheme maps under ground-field morphisms. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem geometricGaloisSchemeMap_naturality {A B : Over (Spec (.of k))}
    (h : A ⟶ B) (σ : K ≃ₐ[k] K) :
    geometricGaloisSchemeMap A σ ≫ ((Over.pullback β).map h).left =
      ((Over.pullback β).map h).left ≫ geometricGaloisSchemeMap B σ := by
  apply pullback.hom_ext
  · have hh : ((Over.pullback β).map h).left ≫ pullback.fst B.hom β =
        pullback.fst A.hom β ≫ h.left := by simp [Over.pullback_map_left]
    rw [Category.assoc, hh, geometricGaloisSchemeMap_fst_assoc, Category.assoc,
      geometricGaloisSchemeMap_fst, hh]
  · have hh : ((Over.pullback β).map h).left ≫ pullback.snd B.hom β =
        pullback.snd A.hom β := ((Over.pullback β).map h).w
    rw [Category.assoc, hh, geometricGaloisSchemeMap_snd, Category.assoc,
      geometricGaloisSchemeMap_snd, ← Category.assoc, hh]

end Fpt.MilneConstant.TateGraph
