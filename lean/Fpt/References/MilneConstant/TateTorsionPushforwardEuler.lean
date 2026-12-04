import Fpt.References.MilneConstant.TateTorsionEulerCharacteristic
import Fpt.References.MilneConstant.TateCoherentVanishing
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.Projective.Finiteness

/-! Euler-characteristic scaling from a torsion decomposition of the pushed-forward unit. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory MonObj Scheme.Modules

universe u

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem eulerChar_biproduct {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsNoetherian X] {count : ℕ} (M : Fin count → X.Modules)
    (d : ℕ) (hd : topologicalKrullDim X ≤ d)
    [∀ i q, FiniteDimensional k ((M i).H q)] :
    (⨁ M).eulerChar k = ∑ i, (M i).eulerChar k := by
  let hvan (N : X.Modules) (q : ℕ) (hq : d < q) : Subsingleton (N.H q) :=
    subsingleton_H_of_topologicalKrullDim_lt N (hd.trans_lt (by exact_mod_cast hq))
  have he (q : ℕ) : (⨁ M).finrankH k q = ∑ i, (M i).finrankH k q := by
    let e := H.isBilimitLinearEquiv k (biproduct.isBilimit M) q
    exact e.finrank_eq.trans (Module.finrank_pi_fintype k)
  rw [eulerChar_eq_sum_range_of_subsingleton k _ (hvan _)]
  simp_rw [eulerChar_eq_sum_range_of_subsingleton k _ (D := d) (hvan _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [he, Nat.cast_sum, Finset.mul_sum]

/-- If the finite pushforward of the unit decomposes into torsion invertible modules, the
pullback of an ample invertible module has Euler characteristic multiplied by the number
of summands. -/
theorem eulerChar_pullback_of_torsionPushforward {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] [Nonempty Y]
    (q : X ⟶ Y) [q.IsOver (Spec (.of k))] [IsFinite q]
    (L : Y.Modules) (hL : IsAmple (Y ↘ Spec (.of k)) L)
    {count : ℕ} (T : Fin count → Y.Modules) [∀ i, (T i).IsInvertible]
    (htors : ∀ i, ∃ r : ℕ, 0 < r ∧ Nonempty ((T i).tensorPow r ≅ 𝟙_ Y.Modules))
    (e : ((pushforward q).obj (𝟙_ X.Modules)) ≅ ⨁ T) :
    ((Scheme.Modules.pullback q).obj L).eulerChar k =
      (count : ℤ) * L.eulerChar k := by
  have : L.IsInvertible := hL.isInvertible
  have := isNoetherian_of_isProper k (X := Y)
  let : FiniteDimensionalH k Y := hL.finiteDimensionalH
  let M (i : Fin count) := T i ⊗ L
  let : ∀ i, (M i).IsInvertible := fun i =>
    inferInstanceAs (T i ⊗ L).IsInvertible
  have hfin (i : Fin count) (q : ℕ) : FiniteDimensional k ((M i).H q) := by
    have := IsInvertible.sheafOfModules_isInvertible (M i)
    infer_instance
  let F : Y.Modules ⥤ Y.Modules := tensorRight L
  have : ((Scheme.Modules.pullback q).obj L).IsInvertible := inferInstance
  have := IsInvertible.sheafOfModules_isInvertible ((Scheme.Modules.pullback q).obj L)
  obtain ⟨ep⟩ := nonempty_pushforward_pullback_iso q L
  let ep' : (pushforward q).obj ((Scheme.Modules.pullback q).obj L) ≅ ⨁ M :=
    ep ≪≫ F.mapIso e ≪≫ Functor.mapBiproduct F T
  rw [← eulerChar_pushforward_of_isAffineHom k q, eulerChar_congr k ep',
    eulerChar_biproduct M _ (topologicalKrullDim_le_unbotD_toNat k)]
  calc
    ∑ i, (M i).eulerChar k = ∑ _ : Fin count, L.eulerChar k := by
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨r, hr, ⟨t⟩⟩ := htors i
      exact (eulerChar_congr k (β_ (T i) L)).trans (eulerChar_tensor_torsion_eq L (T i) hL r hr t)
    _ = _ := by simp

/-- The torsion-character decomposition of the pushed-forward unit under doubling
implies the scaling identity for all positive twists. -/
theorem hilbertFunction_scaling_of_doubling_torsionPushforward {k : Type u} [Field k]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    {count : ℕ} (T : Fin count → A.left.Modules) [∀ i, (T i).IsInvertible]
    (htors : ∀ i, ∃ r : ℕ, 0 < r ∧ Nonempty ((T i).tensorPow r ≅ 𝟙_ A.left.Modules))
    (hcard : count = 4^(IsAbelianVariety.dim A))
    (esum : ((pushforward ((𝟙 A)^2).left).obj (𝟙_ A.left.Modules)) ≅ ⨁ T)
    (n : ℕ) (hn : 0 < n) :
    A.hom.hilbertFunction L (4*n) =
      (4 : ℤ)^(IsAbelianVariety.dim A) * A.hom.hilbertFunction L n := by
  let q := ((𝟙 A)^2).left
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : q.IsOver (Spec (.of k)) := ⟨Over.w ((𝟙 A)^2)⟩
  have : IsFinite q := isFinite_npow_id A 2 (by decide)
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨e⟩ := nonempty_iso_overPullback_npow_id A L hsymm 2
  obtain ⟨epull⟩ := nonempty_pullback_tensorPow_iso q L n
  let eL : (Scheme.Modules.pullback q).obj (L.tensorPow n) ≅ L.tensorPow (4*n) :=
    epull ≪≫ tensorPowerIso e n ≪≫ (L.tensorPowMulIso 4 n).symm
  change (L.tensorPow (4*n)).eulerChar k =
    (4 : ℤ)^(IsAbelianVariety.dim A) * (L.tensorPow n).eulerChar k
  rw [← eulerChar_congr k eL,
    eulerChar_pullback_of_torsionPushforward q (L.tensorPow n) (hL.tensorPow hn) T htors esum,
    hcard]
  norm_num

end

end Fpt.MilneConstant

