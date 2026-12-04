import Fpt.References.MilneConstant.DyadicAntiIsometry
import Fpt.References.MilneConstant.TateDoubledSubspace

/-! Recovering an invariant subspace from a Lagrangian on eight factors. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
local notation "Q" => ℚ_[2]
variable {V : Type*} [AddCommGroup V] [Module Q V]
local notation "P" => Fin 4 → V

def fourfoldForm (B : LinearMap.BilinForm Q V) : LinearMap.BilinForm Q P :=
  ∑ i : Fin 4, B.compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

theorem fourfoldForm_apply (B : LinearMap.BilinForm Q V) (x y : P) :
    fourfoldForm B x y = ∑ i, B (x i) (y i) := by
  simp [fourfoldForm, LinearMap.sum_apply]

private theorem fourfoldForm_nd (B : LinearMap.BilinForm Q V) (h : B.Nondegenerate) :
    (fourfoldForm B).Nondegenerate := by
  constructor
  · intro x hx
    ext i
    apply h.1
    intro y
    have := hx (Pi.single i y)
    simpa [fourfoldForm_apply, Pi.single_apply, apply_ite] using this
  · intro y hy
    ext i
    apply h.2
    intro x
    have := hy (Pi.single i x)
    rw [fourfoldForm_apply, Finset.sum_eq_single i] at this
    · simpa using this
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp

/-- Every subspace of a rational dyadic space is the image of a
half-dimensional isotropic subspace on eight factors. Any similitude
preserving the original subspace stabilizes the constructed subspace. -/
theorem exists_stable_lagrangian_recovering_by_projections [Module.Finite Q V]
    (B : LinearMap.BilinForm Q V) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (W : Submodule Q V) :
    ∃ (D : Submodule Q (P × P)) (p : P × P →ₗ[Q] V),
      (∃ c : Fin 4 → Q, ∀ x, p x = x.1 0 + ∑ i, c i • x.2 i) ∧
      D.map p = W ∧ Module.finrank Q D = Module.finrank Q P ∧
      (∀ x y : D, fourfoldForm B x.val.1 y.val.1 + fourfoldForm B x.val.2 y.val.2 = 0) ∧
      ∀ (f : V ≃ₗ[Q] V) (c : Q), (∀ x y, B (f x) (f y) = c * B x y) →
        (∀ w, f w ∈ W ↔ w ∈ W) → ∀ x ∈ D, ((fun i => f (x.1 i)), fun i => f (x.2 i)) ∈ D := by
  let e : P →ₗ[Q] V := LinearMap.proj 0
  let U := W.comap e
  let C := fourfoldForm B
  obtain ⟨j, anti, comm, M, invMat⟩ := exists_equivariant_product_antiIsometry_with_inverse B
  let D := LinearMap.range (doubledSubspaceMap C U j)
  let p := (LinearMap.fst Q P P) + j.symm.toLinearMap.comp (LinearMap.snd Q P P)
  refine ⟨D, e.comp p, ?_, ?_, doubledSubspaceMap_finrank C U j (fourfoldForm_nd B nd), ?_, ?_⟩
  · refine ⟨M 0, fun x => ?_⟩
    change x.1 0 + j.symm x.2 0 = _
    rw [invMat]
    rfl
  · rw [Submodule.map_comp, map_doubledSubspace_eq]
    apply le_antisymm (Submodule.map_comap_le _ _)
    intro w hw
    exact ⟨fun _ => w, hw, rfl⟩
  · apply doubledSubspaceMap_isotropic
    · intro x
      simp [C, fourfoldForm_apply, alt.self_eq_zero]
    · simpa only [C, fourfoldForm_apply] using anti
  · intro f c scale stable
    let F : P ≃ₗ[Q] P := LinearEquiv.piCongrRight (fun _ => f)
    have fs : ∀ a b, C (F a) (F b) = c * C a b := by
      intro a b
      simp [C, fourfoldForm_apply, F, scale, Finset.mul_sum]
    have inv : ∀ w ∈ U, F.symm w ∈ U := by
      intro w hw
      change f.symm (w 0) ∈ W
      exact (stable _).mp ((f.apply_symm_apply _).symm ▸ hw)
    exact doubledSubspaceMap_stable C U j F.toLinearMap
      (fun v => funext (comm f.toLinearMap v))
      (fun w hw => (stable (w 0)).mpr hw)
      (orthogonal_stable_of_similitude C U F c fs inv)

theorem exists_stable_lagrangian_recovering [Module.Finite Q V]
    (B : LinearMap.BilinForm Q V) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (W : Submodule Q V) :
    ∃ (D : Submodule Q (P × P)) (p : P × P →ₗ[Q] V),
      D.map p = W ∧ Module.finrank Q D = Module.finrank Q P ∧
      (∀ x y : D, fourfoldForm B x.val.1 y.val.1 + fourfoldForm B x.val.2 y.val.2 = 0) ∧
      ∀ (f : V ≃ₗ[Q] V) (c : Q), (∀ x y, B (f x) (f y) = c * B x y) →
        (∀ w, f w ∈ W ↔ w ∈ W) → ∀ x ∈ D, ((fun i => f (x.1 i)), fun i => f (x.2 i)) ∈ D := by
  obtain ⟨D, p, _, image, dim, isotropic, stable⟩ :=
    exists_stable_lagrangian_recovering_by_projections B alt nd W
  exact ⟨D, p, image, dim, isotropic, stable⟩

end
end Fpt.MilneConstant.TateGraph
