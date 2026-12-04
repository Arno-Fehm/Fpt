import Fpt.References.MilneConstant.TatePolarizedLattice
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module

/-! Encoding a subspace and its orthogonal as a Lagrangian in two copies
of a space admitting an anti-isometry. -/
namespace Fpt.MilneConstant.TateGraph
noncomputable section
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable (B : LinearMap.BilinForm K V) (W : Submodule K V) (j : V ≃ₗ[K] V)

/-- In the first component take the sum, and in the second take the
anti-isometric image of the difference. -/
def doubledSubspaceMap : W × B.orthogonal W →ₗ[K] V × V where
  toFun p := ((p.1 : V) + p.2, j ((p.1 : V) - p.2))
  map_add' p q := by ext1 <;> simp [add_sub_add_comm, add_add_add_comm]
  map_smul' c p := by ext1 <;> simp [smul_add, smul_sub]

theorem doubledSubspaceMap_injective : Function.Injective (doubledSubspaceMap B W j) := by
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨x,y⟩ h
  have h₁ : (x : V) + y = 0 := congrArg Prod.fst h
  have h₂ : (x : V) - y = 0 := j.map_eq_zero_iff.mp (congrArg Prod.snd h)
  have eq := sub_eq_zero.mp h₂
  rw [← eq, ← two_smul K] at h₁
  have hx : (x : V) = 0 := (smul_eq_zero.mp h₁).resolve_left two_ne_zero
  exact Prod.ext (Subtype.ext hx) (Subtype.ext (eq.symm.trans hx))

theorem doubledSubspaceMap_isotropic (alt : B.IsAlt)
    (anti : ∀ x y, B (j x) (j y) = - B x y)
    (x y : LinearMap.range (doubledSubspaceMap B W j)) :
    B x.val.1 y.val.1 + B x.val.2 y.val.2 = 0 := by
  obtain ⟨⟨a,b⟩,hx⟩ := x.property
  obtain ⟨⟨c,d⟩,hy⟩ := y.property
  rw [← hx, ← hy]
  change B ((a : V)+b) ((c : V)+d) + B (j ((a : V)-b)) (j ((c : V)-d)) = 0
  have had := (B.mem_orthogonal_iff.mp d.property) a a.property
  have hbc := alt.isRefl _ _ ((B.mem_orthogonal_iff.mp b.property) c c.property)
  simp [anti, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, had, hbc]

theorem doubledSubspaceMap_finrank [Module.Finite K V] (nd : B.Nondegenerate) :
    Module.finrank K (LinearMap.range (doubledSubspaceMap B W j)) = Module.finrank K V := by
  rw [← (LinearEquiv.ofInjective _ (doubledSubspaceMap_injective B W j)).finrank_eq,
    Module.finrank_prod, B.finrank_orthogonal nd W]
  have := Submodule.finrank_le W
  omega

/-- Projecting the doubled Lagrangian along the inverse anti-isometry
recovers the original subspace. The scalar two is invertible over the
rational Tate field, including at the prime two. -/
theorem map_doubledSubspace_eq :
    (LinearMap.range (doubledSubspaceMap B W j)).map
      ((LinearMap.fst K V V) + j.symm.toLinearMap.comp (LinearMap.snd K V V)) = W := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨⟨w,z⟩, rfl⟩, rfl⟩
    change (w : V) + z + j.symm (j ((w : V) - z)) ∈ W
    rw [j.symm_apply_apply, add_add_sub_cancel]
    exact W.add_mem w.property w.property
  · intro w hw
    let a : W := ⟨(2 : K)⁻¹ • w, W.smul_mem _ hw⟩
    refine ⟨_, ⟨(a,0), rfl⟩, ?_⟩
    change (a : V) + 0 + j.symm (j ((a : V) - 0)) = w
    simp [a, ← two_smul K, smul_smul]

omit [CharZero K] in
/-- A similitude stabilizing the original subspace also stabilizes its
orthogonal. This applies to Galois operators with cyclotomic multiplier. -/
theorem orthogonal_stable_of_similitude (f : V ≃ₗ[K] V) (c : K)
    (scale : ∀ a b, B (f a) (f b) = c * B a b)
    (stableInv : ∀ w ∈ W, f.symm w ∈ W) :
    ∀ z ∈ B.orthogonal W, f z ∈ B.orthogonal W := by
  intro z hz
  apply B.mem_orthogonal_iff.mpr
  intro w hw
  calc
    B w (f z) = B (f (f.symm w)) (f z) := by rw [f.apply_symm_apply]
    _ = 0 := by rw [scale, B.mem_orthogonal_iff.mp hz _ (stableInv w hw), mul_zero]

omit [CharZero K] in
/-- The Lagrangian construction commutes with any operator commuting
with the anti-isometry and preserving the two input subspaces. -/
theorem doubledSubspaceMap_stable (f : V →ₗ[K] V)
    (hj : ∀ v, f (j v) = j (f v))
    (hW : ∀ w ∈ W, f w ∈ W)
    (hO : ∀ z ∈ B.orthogonal W, f z ∈ B.orthogonal W) :
    ∀ p ∈ LinearMap.range (doubledSubspaceMap B W j),
      (f p.1, f p.2) ∈ LinearMap.range (doubledSubspaceMap B W j) := by
  rintro _ ⟨⟨w,z⟩, rfl⟩
  refine ⟨(⟨_, hW w w.property⟩, ⟨_, hO z z.property⟩), ?_⟩
  exact Prod.ext (f.map_add _ _).symm
    ((congrArg j (f.map_sub _ _).symm).trans (hj _).symm)

end
end Fpt.MilneConstant.TateGraph
