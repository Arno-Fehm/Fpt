import Fpt.References.MilneConstant.TateBoundedChartImmersion
import Fpt.References.MilneConstant.TateThetaBaseChangeSymmetry
import WeilConjectures.AlgebraicGeometry.DimensionBaseChange
import WeilConjectures.AlgebraicGeometry.DimensionAffineOpenCover
import WeilConjectures.AlgebraicGeometry.FieldBaseChangeAffineCovers

/-! The bounded very ample power descends to the field of definition of the module. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj Scheme.Modules
open scoped TensorProduct

universe u

noncomputable section

/-- Scalar extension preserves the dimension of a nonempty scheme locally of finite type
over a field. -/
theorem topologicalKrullDim_fieldExtension {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [Nonempty X] :
    topologicalKrullDim (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) =
      topologicalKrullDim X := by
  obtain ⟨hY, I, R, rings, algebras, hft, U, V, hU, hV, ⟨eU⟩, ⟨eV⟩⟩ :=
    exists_field_baseChange_affine_covers k K f
  let := rings
  let := algebras
  let := hft
  let Y := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let : Nonempty Y := hY
  have hX := Scheme.dim_eq_iSup_ringKrullDim_of_affineOpenCover X U hU
    (fun i => CommRingCat.of (R i)) eU
  have hY := Scheme.dim_eq_iSup_ringKrullDim_of_affineOpenCover Y V hV
    (fun i => CommRingCat.of (R i ⊗[k] K)) eV
  change topologicalKrullDim Y = topologicalKrullDim X
  rw [← Y.dim_eq_topologicalKrullDim, ← X.dim_eq_topologicalKrullDim]
  rw [hY, hX]
  congr 1
  funext i
  exact dim_base_change.{u, u, u, u}.1 k K (R i)

/-- A symmetric ample module over a characteristic-three field has a bounded very ample
power over its own field of definition. -/
theorem exists_bounded_veryAmple_tensorPow_ground_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 3 * (IsAbelianVariety.dim A + 1)^2 ∧
      IsVeryAmple A.hom (L.tensorPow n) := by
  let K := AlgebraicClosure k
  let β := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let B := TateGraph.geometricConstantBaseChange (K := K) A
  let p := pullback.fst A.hom β
  let M := (Scheme.Modules.pullback p).obj L
  have hB : IsAbelianVariety B := by
    have : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian B.hom
    have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd A.hom β))
    have : Smooth B.hom := inferInstanceAs (Smooth (pullback.snd A.hom β))
    exact IsAbelianVariety.mk
  have hM : IsAmple B.hom M := hL.pullback_of_field K
  have hsymmM : Nonempty (overPullback ι[B] M ≅ M) :=
    TateGraph.nonempty_iso_inv_geometricBaseChange A L hsymm
  have hstep (C : Over (Spec (.of K))) [g : GrpObj C] [ab : IsAbelianVariety C]
      (N : C.left.Modules) (hN : IsAmple C.hom N) (hsN : Nonempty (overPullback ι[C] N ≅ N)) :
      ∃ n : ℕ, 0 < n ∧ n ≤ 3 * (IsAbelianVariety.dim C + 1)^2 ∧
        IsVeryAmple C.hom (N.tensorPow n) := by
    rcases C with ⟨X, U, f⟩
    cases U
    change GrpObj (Over.mk f) at g
    change IsAbelianVariety (Over.mk f) at ab
    exact exists_bounded_veryAmple_tensorPow_char_three f N hN hsN
  obtain ⟨n, hn, hb, hv⟩ := hstep B M hM hsymmM
  have hd : IsAbelianVariety.dim B = IsAbelianVariety.dim A := by
    rw [IsAbelianVariety.dim, IsAbelianVariety.dim]
    exact congrArg (fun d => (d.unbotD 0).toNat)
      (topologicalKrullDim_fieldExtension (K := K) A.hom)
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨e⟩ := nonempty_pullback_tensorPow_iso p L n
  exact ⟨n, hn, hd ▸ hb, IsVeryAmple.of_pullback A.hom K (L.tensorPow n) (hv.of_iso e.symm)⟩

end

end Fpt.MilneConstant

