import Fpt.References.MilneConstant.ThetaGaloisInvariantHom

/-! Descent of an invariant line-bundle isomorphism on a chosen model of
the scalar extension. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules

universe u
noncomputable section
set_option quotPrecheck false

variable {X Y Z : Scheme.{u}} (p : Y ⟶ X) (d : Z ⟶ X) (i : Y ≅ Z)
  (w : i.hom ≫ d = p) {M N : X.Modules}
local notation "pb" => Scheme.Modules.pullback

/-- Convert a morphism on the chosen model into the same morphism on the
canonical pullback model. -/
def normalizeChosenPullback (e : (pb d).obj M ≅ (pb d).obj N) :
    (pb p).obj M ≅ (pb p).obj N :=
  (pullbackCompOfEq i.hom d p w M).symm ≪≫
    (pb i.hom).mapIso e ≪≫ pullbackCompOfEq i.hom d p w N

set_option maxHeartbeats 600000 in
private theorem normalizeChosenPullback_map (e : M ≅ N) :
    normalizeChosenPullback p d i w ((pb d).mapIso e) = (pb p).mapIso e := by
  let c := pullbackComp i.hom d ≪≫ pullbackCongr w
  have h : (pb i.hom).map ((pb d).map e.hom) ≫ c.hom.app N =
      c.hom.app M ≫ (pb p).map e.hom := c.hom.naturality e.hom
  apply Iso.ext
  change c.inv.app M ≫ (pb i.hom).map ((pb d).map e.hom) ≫ c.hom.app N = (pb p).map e.hom
  exact (congrArg (c.inv.app M ≫ ·) h).trans (Iso.inv_hom_id_app_assoc c M _)

set_option maxHeartbeats 600000 in
private theorem normalizeChosenPullback_injective [M.IsInvertible] [N.IsInvertible] :
    Function.Injective (normalizeChosenPullback p d i w (M := M) (N := N)) := by
  intro e e' h
  let c₁ := pullbackCompOfEq i.hom d p w M
  let c₂ := pullbackCompOfEq i.hom d p w N
  have h' : c₁.inv ≫ (pb i.hom).map e.hom ≫ c₂.hom =
      c₁.inv ≫ (pb i.hom).map e'.hom ≫ c₂.hom := congrArg Iso.hom h
  apply Iso.ext
  apply lineBundle_pullback_map_injective i.hom
  exact (cancel_mono c₂.hom).mp ((cancel_epi c₁.inv).mp h')

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  (A : Over (Spec (.of k))) [CompactSpace A.left] [IsSeparated A.hom]

local notation "π" => baseChangeFst (S := K) A.hom

set_option maxHeartbeats 1200000 in
/-- A Galois-invariant isomorphism on any chosen scalar-base-change model
descends along its map to the ground scheme. -/
theorem existsUnique_lineBundle_iso_of_galoisInvariant_chosen
    {Z : Scheme.{u}} (d : Z ⟶ A.left) (i : baseChangedScheme (S := K) A.hom ≅ Z)
    (w : i.hom ≫ d = π) (M N : A.left.Modules) [M.IsInvertible] [N.IsInvertible]
    (e : (pb d).obj M ≅ (pb d).obj N)
    (h : ∀ σ : K ≃ₐ[k] K,
      (pb (geometricGaloisSchemeMap A σ)).map (normalizeChosenPullback π d i w e).hom ≫
        (geometricGaloisSchemeMap_lineBundleIso A σ N).hom =
      (geometricGaloisSchemeMap_lineBundleIso A σ M).hom ≫ (normalizeChosenPullback π d i w e).hom) :
    ∃! e₀ : M ≅ N, (pb d).mapIso e₀ = e := by
  obtain ⟨e₀, he₀, unique⟩ :=
    existsUnique_lineBundle_iso_of_galoisInvariant A M N (normalizeChosenPullback π d i w e) h
  refine ⟨e₀, normalizeChosenPullback_injective π d i w ?_, fun c hc => ?_⟩
  · exact (normalizeChosenPullback_map π d i w e₀).trans he₀
  · exact unique c ((normalizeChosenPullback_map π d i w c).symm.trans
      (congrArg (normalizeChosenPullback π d i w) hc))

end
end Fpt.MilneConstant.TateGraph
