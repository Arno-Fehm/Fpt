import Fpt.References.MilneConstant.TateDegreeCoordinateBound
import Fpt.References.MilneConstant.TateBoundedEmbeddingDescent
import Fpt.References.MilneConstant.TateCompleteLinearSeries

/-! The degree-only section bound over the field of definition. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory TopologicalSpace Scheme.Modules MonObj ProjectiveSpace

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The top degree of a line bundle is unchanged by extension of the ground field. -/
theorem degree_fieldExtension {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Spec (.of k)) [IsProper f]
    (M : X.Modules) [M.IsInvertible] :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    (pullback.snd f b).degree ((Scheme.Modules.pullback (pullback.fst f b)).obj M) =
      f.degree M := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Y := pullback f b
  let p := pullback.fst f b
  let g := pullback.snd f b
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : Y.Over (Spec (.of K)) := ⟨g⟩
  have : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper f)
  let N := (Scheme.Modules.pullback p).obj M
  have hd : topologicalKrullDim Y = topologicalKrullDim X :=
    topologicalKrullDim_fieldExtension (K := K) f
  have h (m : ℕ) : g.hilbertFunction N m = f.hilbertFunction M m := by
    obtain ⟨e⟩ := nonempty_pullback_tensorPow_iso p M m
    change Scheme.Modules.eulerChar K (N.tensorPow m) =
      Scheme.Modules.eulerChar k (M.tensorPow m)
    rw [← Scheme.Modules.eulerChar_congr K e]
    exact Scheme.Modules.eulerChar_pullback (k := k) K (M.tensorPow m)
  change g.degree N = f.degree M
  rw [g.degree_eq_sum, f.degree_eq_sum, hd]
  exact Finset.sum_congr rfl fun m _ => by rw [h]

set_option backward.isDefEq.respectTransparency false in
/-- The complete very ample linear series has a degree-only bound over any
ground field provided the source is geometrically integral. -/
theorem finrankH_le_degree_pow_of_isVeryAmple_ground {k : Type u} [Field k]
    {X : Scheme.{u}} [Nonempty X] (f : X ⟶ Spec (.of k)) [IsProper f]
    [GeometricallyIntegral f] (M : X.Modules) (hM : IsVeryAmple f M)
    (d : ℕ) (hd : topologicalKrullDim X = d) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    M.finrankH k 0 ≤ ((f.degree M).toNat + 1) ^ (d + 1) := by
  let K := AlgebraicClosure k
  let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Y := pullback f b
  let p := pullback.fst f b
  let g := pullback.snd f b
  let N := (Scheme.Modules.pullback p).obj M
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have : IsProper (X ↘ Spec (.of k)) := inferInstanceAs (IsProper f)
  have : IsProper g := inferInstanceAs (IsProper (pullback.snd f b))
  have : GeometricallyIntegral g := inferInstanceAs (GeometricallyIntegral (pullback.snd f b))
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian g
  have : M.IsInvertible := hM.isInvertible
  have hN : IsVeryAmple g N := hM.pullback_of_field K
  have hY : topologicalKrullDim Y = d := (topologicalKrullDim_fieldExtension (K := K) f).trans hd
  have h := finrankH_le_degree_pow_of_isVeryAmple g N hN d hY
  rw [degree_fieldExtension (K := K) f M] at h
  have e := Scheme.Modules.finrankH_pullback (k := k) K M 0
  exact e.symm.le.trans h

/-- In characteristic three, a bound on the degree of a symmetric ample line
bundle bounds the number of coordinates in the actual ground-field embedding. -/
theorem exists_ground_degreeBounded_completeLinearSeries_char_three {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (D : ℕ) (hD : A.hom.degree L ≤ D) :
    let g := IsAbelianVariety.dim A
    let B := 3 * (g + 1)^2
    ∃ (j r : ℕ), 0 < j ∧ j ≤ B ∧ r ≤ (B ^ g * D + 1) ^ (g + 1) ∧
      ∃ i : A.left ⟶ ℙ(ULift.{u} (Fin r); Spec (.of k)), IsClosedImmersion i ∧
        i ≫ ℙ(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k) = A.hom ∧
        Nonempty (twistRestrict i 1 ≅ L.tensorPow j) := by
  let g := IsAbelianVariety.dim A
  let B := 3 * (g + 1)^2
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨j, hj, hjB, hvery⟩ := exists_bounded_veryAmple_tensorPow_ground_char_three A L hL hsymm
  let r := (L.tensorPow j).finrankH k 0
  have hd : topologicalKrullDim A.left = g := IsAbelianVariety.topologicalKrullDim_eq A
  have h := finrankH_le_degree_pow_of_isVeryAmple_ground A.hom _ hvery g hd
  have hdim : ((topologicalKrullDim A.left).unbotD 0).toNat = g := rfl
  have hnonneg := (A.hom.degree_pos_of_isAmple_of_nonempty L hL).le
  rw [A.hom.degree_tensorPow L hL j, hdim, ← Nat.cast_pow,
    Int.toNat_mul (Int.natCast_nonneg _) hnonneg, Int.toNat_natCast] at h
  have hD' : (A.hom.degree L).toNat ≤ D := by omega
  have hpow : j ^ g * (A.hom.degree L).toNat ≤ B ^ g * D :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hjB _) hD'
  refine ⟨j, r, hj, hjB, h.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hpow) _), ?_⟩
  exact exists_completeLinearSeries_isClosedImmersion (L.tensorPow j) hvery

end

end Fpt.MilneConstant
