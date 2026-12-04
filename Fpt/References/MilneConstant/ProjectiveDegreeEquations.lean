import Fpt.References.MilneConstant.ProjectiveRelationKernels
import Fpt.References.MilneConstant.TateGroundDegreeCoordinateBound
import Fpt.References.MilneConstant.PolarizedBoundedImage
import Fpt.References.MilneConstant.GroundPolarizedQuotient

/-! Finiteness of projectively embedded abelian varieties with bounded section spaces,
and its application to Tate's image argument. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules ProjectiveSpace MonObj
open scoped TensorProduct

universe u

noncomputable section

variable {k : Type u} [Field k] [CharP k 3]

/-- Data bounding a symmetric projective embedding. -/
def HasBoundedSections (d R H : ℕ) (A : Over (Spec (.of k))) [GrpObj A] : Prop :=
  letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  ∃ (r : ℕ) (_ : r ≤ R) (i : A.left ⟶ ℙ(ULift.{u} (Fin r); Spec (.of k))),
    IsClosedImmersion i ∧ i ≫ ℙ(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k) = A.hom ∧
    Nonempty (overPullback ι[A] (twistRestrict i 1) ≅ twistRestrict i 1) ∧
    topologicalKrullDim A.left ≤ d ∧
    ((twistRestrict i 1).tensorPow (d + 1)).finrankH k 0 ≤ H

/-- Equal relations force the embedded abelian varieties to be isomorphic. -/
theorem nonempty_iso_of_formKernel_eq (A B : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    [GrpObj B] [IsAbelianVariety B] (d r r' a a' : ℕ)
    (i : A.left ⟶ ℙ(ULift.{u} (Fin r); Spec (.of k)))
    (i' : B.left ⟶ ℙ(ULift.{u} (Fin r'); Spec (.of k)))
    [IsClosedImmersion i] [IsClosedImmersion i']
    (hi : i ≫ ℙ(ULift.{u} (Fin r); Spec (.of k)) ↘ Spec (.of k) = A.hom)
    (hi' : i' ≫ ℙ(ULift.{u} (Fin r'); Spec (.of k)) ↘ Spec (.of k) = B.hom)
    (hL : IsAmple A.hom (twistRestrict i 1)) (hL' : IsAmple B.hom (twistRestrict i' 1))
    (hsymm : Nonempty (overPullback ι[A] (twistRestrict i 1) ≅ twistRestrict i 1))
    (hsymm' : Nonempty (overPullback ι[B] (twistRestrict i' 1) ≅ twistRestrict i' 1))
    (hd : topologicalKrullDim A.left ≤ d) (hd' : topologicalKrullDim B.left ≤ d) :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    letI : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
    ∀ (w : (Fin a → k) →ₗ[k] ((twistRestrict i 1).tensorPow (d + 1)).H 0)
      (w' : (Fin a' → k) →ₗ[k] ((twistRestrict i' 1).tensorPow (d + 1)).H 0),
      Function.Surjective w → Function.Surjective w' →
      (⟨r, a, formKernel A i (d + 1) a w⟩ :
        Σ (r a : ℕ), Submodule k (ULift.{u} (Fin r) → Fin a → k)) =
        ⟨r', a', formKernel B i' (d + 1) a' w'⟩ → Nonempty (A ≅ B) := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  intro w w' hw hw' h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
  have h := eq_of_heq h
  have : IsReduced A.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom
  have : IsReduced B.left := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian B.hom
  have hrange : Set.range i = Set.range i' := Set.Subset.antisymm
    (range_subset_of_formKernel_eq A B i i' hi hi' hL' hsymm' d (d + 1) a hd' (Nat.lt_succ_self d)
      w w' hw hw' h.ge)
    (range_subset_of_formKernel_eq B A i' i hi' hi hL hsymm d (d + 1) a hd (Nat.lt_succ_self d)
      w' w hw' hw h.le)
  obtain ⟨e, he⟩ := IsClosedImmersion.exists_iso_of_range_eq i i' hrange
  exact ⟨Over.isoMk e (by rw [← hi', ← Category.assoc, he, hi])⟩

/-- Bounded section counts leave finitely many isomorphism classes. -/
theorem finite_models_of_bounded_sections [Finite k] {I : Type*}
    (A : I → Over (Spec (.of k))) [∀ t, GrpObj (A t)] [∀ t, IsAbelianVariety (A t)] (d R H : ℕ)
    (bounded : ∀ t, HasBoundedSections d R H (A t)) :
    ∃ (J : Type u) (_ : Finite J) (label : I → J),
      ∀ s t, label s = label t → Nonempty (A s ≅ A t) := by
  classical
  let : ∀ t, (A t).left.Over (Spec (.of k)) := fun t => ⟨(A t).hom⟩
  choose r hr i hi hover hsymm hd hH using bounded
  have hvery (t : I) : IsVeryAmple (A t).hom (twistRestrict (i t) 1) :=
    ⟨_, i t, inferInstance, hi t, hover t, ⟨Iso.refl _⟩⟩
  have hinv (t : I) : (twistRestrict (i t) 1).IsInvertible := (hvery t).isInvertible
  have hample (t : I) : IsAmple (A t).hom (twistRestrict (i t) 1) :=
    ⟨inferInstance, 1, by decide, (hvery t).of_iso (ρ_ _).symm⟩
  have hfin (t : I) : FiniteDimensional k (((twistRestrict (i t) 1).tensorPow (d + 1)).H 0) := by
    have : IsProper ((A t).left ↘ Spec (.of k)) := inferInstanceAs (IsProper (A t).hom)
    have := ((hvery t).tensorPow (Nat.succ_pos d)).finiteDimensionalH
    infer_instance
  let a (t : I) : ℕ := ((twistRestrict (i t) 1).tensorPow (d + 1)).finrankH k 0
  have hbasis (t : I) : ∃ w : (Fin (a t) → k) →ₗ[k] ((twistRestrict (i t) 1).tensorPow (d + 1)).H 0,
      Function.Surjective w :=
    ⟨(Module.finBasis k _).equivFun.symm.toLinearMap, (Module.finBasis k _).equivFun.symm.surjective⟩
  choose w hw using hbasis
  let J := Σ (r : Fin (R + 1)) (a : Fin (H + 1)), Submodule k (ULift.{u} (Fin r) → Fin a → k)
  have hJ (r : Fin (R + 1)) (a : Fin (H + 1)) :
      Finite (Submodule k (ULift.{u} (Fin r) → Fin a → k)) :=
    Finite.of_injective (fun S : Submodule k _ => (S : Set (ULift.{u} (Fin r) → Fin a → k)))
      SetLike.coe_injective
  have : Finite J := inferInstance
  refine ⟨J, this, fun t => ⟨⟨r t, Nat.lt_succ_of_le (hr t)⟩, ⟨a t, Nat.lt_succ_of_le (hH t)⟩,
    formKernel (A t) (i t) (d + 1) (a t) (w t)⟩, fun s t hst => ?_⟩
  have := hi s
  have := hi t
  exact nonempty_iso_of_formKernel_eq (A s) (A t) d (r s) (r t) (a s) (a t) (i s) (i t)
    (hover s) (hover t) (hample s) (hample t) (hsymm s) (hsymm t) (hd s) (hd t) (w s) (w t)
    (hw s) (hw t) (congrArg (fun x : J => (⟨x.1, x.2.1, x.2.2⟩ :
      Σ (r a : ℕ), Submodule k (ULift.{u} (Fin r) → Fin a → k))) hst)

/-- A bound on the degree of a symmetric ample bundle bounds all section counts which enter
the projective equations. -/
theorem hasBoundedSections_of_degree_le (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L : A.left.Modules) (hL : IsAmple A.hom L) (hsymm : Nonempty (overPullback ι[A] L ≅ L))
    (D : ℕ) (hD : A.hom.degree L ≤ D) (g : ℕ) (hg : IsAbelianVariety.dim A = g) :
    let C := 3 * (g + 1) ^ 2
    HasBoundedSections g ((C ^ g * D + 1) ^ (g + 1))
      (((g + 1) ^ g * (C ^ g * D) + 1) ^ (g + 1)) A := by
  subst hg
  intro C
  let g := IsAbelianVariety.dim A
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : L.IsInvertible := hL.isInvertible
  obtain ⟨j, r, hj, hjC, hr, i, hi, hover, ⟨e⟩⟩ :=
    exists_ground_degreeBounded_completeLinearSeries_char_three A L hL hsymm D hD
  have hd : topologicalKrullDim A.left = g := IsAbelianVariety.topologicalKrullDim_eq A
  have hdim : ((topologicalKrullDim A.left).unbotD 0).toNat = g := rfl
  have hvery : IsVeryAmple A.hom (twistRestrict i 1) :=
    ⟨_, i, inferInstance, hi, hover, ⟨Iso.refl _⟩⟩
  have hverym := hvery.tensorPow (Nat.succ_pos g)
  have hP : (twistRestrict i 1).IsInvertible := hvery.isInvertible
  have hample : IsAmple A.hom (twistRestrict i 1) :=
    ⟨inferInstance, 1, by decide, hvery.of_iso (ρ_ _).symm⟩
  have hs : Nonempty (overPullback ι[A] (twistRestrict i 1) ≅ twistRestrict i 1) := by
    obtain ⟨s⟩ := hsymm
    obtain ⟨t⟩ := nonempty_pullback_tensorPow_iso ι[A].left L j
    exact ⟨(Scheme.Modules.pullback ι[A].left).mapIso e ≪≫ t ≪≫ tensorPowerIso s j ≪≫ e.symm⟩
  refine ⟨r, hr, i, hi, hover, hs, hd.le, ?_⟩
  have h := finrankH_le_degree_pow_of_isVeryAmple_ground A.hom _ hverym g hd
  refine h.trans (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) _)
  have hdeg : A.hom.degree (twistRestrict i 1) = A.hom.degree (L.tensorPow j) := by
    exact A.hom.degree_congr e
  have hnonneg := (A.hom.degree_pos_of_isAmple_of_nonempty L hL).le
  rw [A.hom.degree_tensorPow _ hample (g + 1), hdim, hdeg, A.hom.degree_tensorPow L hL j, hdim,
    ← Nat.cast_pow, ← Nat.cast_pow, Int.toNat_mul (Int.natCast_nonneg _) (by positivity),
    Int.toNat_mul (Int.natCast_nonneg _) hnonneg, Int.toNat_natCast, Int.toNat_natCast]
  have hD' : (A.hom.degree L).toNat ≤ D := by omega
  exact Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.pow_le_pow_left hjC _) hD')
end

namespace TateGraph

open AddCommGroup TatePolarizedLattice

noncomputable section

variable {k K : Type u} [Field k] [CharP k 3] [Finite k] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "V" => Q ⊗[R] T (Gp (K := K) A)

/-- Uniformly bounded section counts for the level quotients realize the given invariant
subspace as the rational image of an algebraic Tate operator. -/
theorem algebraic_image_of_bounded_sections (W : Submodule Q V)
    (stable : ∀ (s : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A s)).baseChange Q x ∈ W)
    (d N H : ℕ)
    (bounded : ∀ n (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B]
      (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v], q ≫ v = (𝟙 A)^(2^n) →
      v ≫ q = (𝟙 B)^(2^n) → PresentsLevelImage A q W n → HasBoundedSections d N H B) :
    ∃ f ∈ algebraicTateSpan (K := K) A, LinearMap.range (f.baseChange Q) = W := by
  classical
  choose B grp av q v iq iv qv vq kernel lattice presented using
    exists_levelImage_quotient_presented A W stable
  let : ∀ n, GrpObj (B n) := grp
  let : ∀ n, IsAbelianVariety (B n) := av
  let : ∀ n, IsIsogeny (q n) := iq
  let : ∀ n, IsIsogeny (v n) := iv
  obtain ⟨J, hJ, label, models⟩ := finite_models_of_bounded_sections B d N H
    (fun n => bounded n (B n) (q n) (v n) (qv n) (vq n) (presented n))
  exact algebraic_image_of_finite_polarized_models A W B q v vq lattice label models

/-- A uniform bound on the degrees of symmetric ample bundles on the level quotients
suffices. No Euler-characteristic scaling and no Hilbert polynomial enters. -/
theorem algebraic_image_of_bounded_degrees (W : Submodule Q V)
    (stable : ∀ (s : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A s)).baseChange Q x ∈ W)
    (D : ℕ)
    (bounded : ∀ n (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B]
      (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v], q ≫ v = (𝟙 A)^(2^n) →
      v ≫ q = (𝟙 B)^(2^n) → PresentsLevelImage A q W n →
      ∃ L : B.left.Modules, IsAmple B.hom L ∧ Nonempty (overPullback ι[B] L ≅ L) ∧
        B.hom.degree L ≤ D) :
    ∃ f ∈ algebraicTateSpan (K := K) A, LinearMap.range (f.baseChange Q) = W := by
  let g := IsAbelianVariety.dim A
  let C := 3 * (g + 1) ^ 2
  refine algebraic_image_of_bounded_sections A W stable g ((C ^ g * D + 1) ^ (g + 1))
    (((g + 1) ^ g * (C ^ g * D) + 1) ^ (g + 1))
    (fun n B _ _ q v _ _ hqv hvq hp => ?_)
  obtain ⟨L, hL, hsymm, hD⟩ := bounded n B q v hqv hvq hp
  have hdim : IsAbelianVariety.dim B = IsAbelianVariety.dim A := by
    have : IsFinite q.left := IsIsogeny.isFinite q
    have : Surjective q.left := inferInstance
    rw [IsAbelianVariety.dim, IsAbelianVariety.dim, q.left.topologicalKrullDim_eq_of_surjective]
  exact hasBoundedSections_of_degree_le B L hL hsymm D hD _ hdim

/-- For a maximal isotropic invariant subspace it suffices to linearize the kernel actions
on the powers of one ample bundle. -/
theorem algebraic_image_of_kernelLinearizations (W : Submodule Q V)
    (stable : ∀ (s : K ≃ₐ[k] K) x, x ∈ W →
      (tateModule.map (pointAction A s)).baseChange Q x ∈ W)
    (form : LinearMap.BilinForm Q V) (alt : form.IsAlt) (perfect : form.Nondegenerate)
    (isotropic : ∀ x ∈ W, ∀ y ∈ W, form x y = 0)
    (maximal : ∀ W' : Submodule Q V, W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', form x y = 0) → W' ≤ W)
    (L : A.left.Modules) (amp : IsAmple A.hom L)
    (lin : ∀ n (B : Over (Spec (.of k))) [GrpObj B] [IsAbelianVariety B]
      (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v], q ≫ v = (𝟙 A)^(2^n) →
      v ≫ q = (𝟙 B)^(2^n) → PresentsLevelImage A q W n →
      HasGroundKernelLinearization q (L.tensorPow (2^n))) :
    ∃ f ∈ algebraicTateSpan (K := K) A, LinearMap.range (f.baseChange Q) = W := by
  refine algebraic_image_of_bounded_degrees A W stable (A.hom.degree L.symmetrisation).toNat
    (fun n B _ _ q v _ _ hqv hvq hp => ?_)
  obtain ⟨M, _, _, ampM, symmM, _, degM⟩ := exists_ground_polarization_of_maximal_isotropic
    q v form alt perfect W isotropic maximal n hp hqv hvq L amp (lin n B q v hqv hvq hp)
  exact ⟨M.symmetrisation, ampM, symmM, by rw [degM]; exact Int.self_le_toNat _⟩

end

end TateGraph

end Fpt.MilneConstant
