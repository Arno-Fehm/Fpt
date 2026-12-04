import Fpt.References.MilneConstant.ProjectiveSectionBaseChange

/-! Section multiplication under a field extension, on cohomology in degree zero. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme
open Scheme.Modules MonObj
open scoped TensorProduct

universe u

noncomputable section

/-- A constant of the extension field as a function on the base change. -/
def baseConst {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {K : Type u} [Field K]
    [Algebra k K] (c : K) :
    Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))), ⊤) :=
  (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)

/-- Extension of scalars identifies the multiplication maps before and after a field
extension. -/
theorem exists_sectionMulPow_baseChange {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [QuasiSeparated (X ↘ Spec (.of k))] (K : Type u) [Field K] [Algebra k K]
    (L : X.Modules) [L.IsInvertible] (m : ℕ) :
    let p := pullback.fst (X ↘ Spec (.of k)) (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    let P := (Scheme.Modules.pullback p).obj L
    ∃ (Φ : K ⊗[k] (L.tensorPow m).H 0 →ₗ[K] (P.tensorPow m).H 0)
      (Ψ : K ⊗[k] (L.tensorPow (m + 1)).H 0 →ₗ[K] (P.tensorPow (m + 1)).H 0),
      Function.Bijective Φ ∧ Function.Bijective Ψ ∧
      (∀ (c : K) (y : (P.tensorPow (m + 1)).H 0),
        c • y = baseConst (X ↘ Spec (.of k)) c • y) ∧
      ∀ (σ : 𝟙_ X.Modules ⟶ L) z,
        H.map (sectionMulPow (pullbackUnitHom p σ) m) 0 (Φ z) =
          Ψ ((H.mapLinearMap k (sectionMulPow σ m) 0).baseChange K z) := by
  intro p P
  obtain ⟨α, β, h⟩ := exists_pullback_sectionMulPow p L m
  have hb (j : ℕ) : Function.Bijective (H.baseChangeField (k := k) K (L.tensorPow j) 0) :=
    H.bijective_baseChangeField (k := k) K (L.tensorPow j) 0
  have hiso {M N : (pullback (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))).Modules} (e : M ≅ N) :
      Function.Bijective (H.mapLinearMap K e.hom 0) :=
    (H.mapLinearEquiv e 0).bijective
  refine ⟨H.mapLinearMap K α.hom 0 ∘ₗ H.baseChangeField K (L.tensorPow m) 0,
    H.mapLinearMap K β.hom 0 ∘ₗ H.baseChangeField K (L.tensorPow (m + 1)) 0,
    (hiso α).comp (hb m), (hiso β).comp (hb (m + 1)), fun _ _ => rfl, fun σ z => ?_⟩
  let l := H.mapLinearMap K (sectionMulPow (pullbackUnitHom p σ) m) 0 ∘ₗ
      (H.mapLinearMap K α.hom 0 ∘ₗ H.baseChangeField K (L.tensorPow m) 0)
  let r := (H.mapLinearMap K β.hom 0 ∘ₗ H.baseChangeField K (L.tensorPow (m + 1)) 0) ∘ₗ
        (H.mapLinearMap k (sectionMulPow σ m) 0).baseChange K
  have hone (x : (L.tensorPow m).H 0) : l (1 ⊗ₜ x) = r (1 ⊗ₜ x) := by
    change H.map (sectionMulPow (pullbackUnitHom p σ) m) 0 (H.map α.hom 0 _) =
      H.map β.hom 0 (H.baseChangeField K (L.tensorPow (m + 1)) 0
        (1 ⊗ₜ H.map (sectionMulPow σ m) 0 x))
    rw [← H.map_pullback_baseChangeField_one_tmul, ← H.map_comp_apply, ← H.map_comp_apply]
    exact congrArg (fun q => H.map q 0 (H.baseChangeField K (L.tensorPow m) 0 (1 ⊗ₜ x)))
      (h σ).symm
  change l z = r z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c x =>
    rw [show c ⊗ₜ[k] x = c • (1 ⊗ₜ[k] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one],
      _root_.map_smul, _root_.map_smul, hone]

/-- Multiplication by a global section. -/
theorem zeroLinearEquiv_sectionMulPow {X : Scheme.{u}} {L : X.Modules} (t : 𝟙_ X.Modules ⟶ L)
    (m : ℕ) (x : (L.tensorPow m).H 0) :
    H.zeroLinearEquiv _ (H.map (sectionMulPow t m) 0 x) =
      tmulSection (t.app ⊤ (unitSectionsEquiv ⊤ 1)) (H.zeroLinearEquiv _ x) :=
  (H.zeroLinearEquiv_map (sectionMulPow t m) x).trans (sectionMulPow_app t m ⊤ _)

/-- Multiplication is additive in the section. -/
theorem H_map_sectionMulPow_sub_smul {X : Scheme.{u}} {L : X.Modules}
    (t t₁ t₀ : 𝟙_ X.Modules ⟶ L) (c : Γ(X, ⊤))
    (ht : t.app ⊤ (unitSectionsEquiv ⊤ 1) =
      t₁.app ⊤ (unitSectionsEquiv ⊤ 1) - c • t₀.app ⊤ (unitSectionsEquiv ⊤ 1))
    (m : ℕ) (x : (L.tensorPow m).H 0) :
    H.map (sectionMulPow t m) 0 x =
      H.map (sectionMulPow t₁ m) 0 x - c • H.map (sectionMulPow t₀ m) 0 x := by
  apply (H.zeroLinearEquiv (L.tensorPow (m + 1))).injective
  have h := zeroLinearEquiv_sectionMulPow t m x
  have h₁ := zeroLinearEquiv_sectionMulPow t₁ m x
  have h₀ := zeroLinearEquiv_sectionMulPow t₀ m x
  rw [map_sub, LinearEquiv.map_smul, h, h₁, h₀, ht, sub_eq_add_neg, ← neg_smul]
  refine (add_tmulSection _ _ _).trans ?_
  rw [smul_tmulSection, neg_smul, ← sub_eq_add_neg]
  rfl

end

end Fpt.MilneConstant
