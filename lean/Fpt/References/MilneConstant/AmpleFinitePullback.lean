module
import all WeilConjectures.AlgebraicGeometry.AmpleImmersionAffineBase
public import WeilConjectures.AlgebraicGeometry.Modules.Ample

/-! Pullback of a projective polarization along a finite map, retaining
the specified invertible module in the projective-space formulation. -/
@[expose] public section
namespace Fpt.MilneConstant
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
universe u
noncomputable section

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

def tensorPowerIso {L M : X.Modules} (e : L ≅ M) :
    ∀ n : ℕ, L.tensorPow n ≅ M.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => e ⊗ᵢ tensorPowerIso e n

theorem isAmple_of_power {f : X ⟶ Spec (.of k)} (L : X.Modules) [L.IsInvertible]
    {r : ℕ} (hr : 0 < r) (amp : AlgebraicGeometry.IsAmple f (L.tensorPow r)) :
    AlgebraicGeometry.IsAmple f L := by
  obtain ⟨_, n, hn, h⟩ := amp
  exact ⟨inferInstance, r * n, Nat.mul_pos hr hn, h.of_iso (L.tensorPowMulIso r n).symm⟩

set_option maxHeartbeats 800000 in
theorem ample_pullback_of_finite (f : X ⟶ Y) [IsFinite f] [Nonempty X]
    (p : Y ⟶ Spec (.of k)) [IsProper p] (L : Y.Modules) (amp : AlgebraicGeometry.IsAmple p L) :
    AlgebraicGeometry.IsAmple (f ≫ p) ((pullback f).obj L) := by
  obtain ⟨inv, r, hr, n, i, hn, hi, hif, ⟨e⟩⟩ := amp
  let j := f ≫ i
  let T := ProjectiveSpace.twist n (Spec (.of k)) 1
  let M := (pullback j).obj T
  have : SheafOfModules.IsInvertible.{u,u,u} M := IsInvertible.sheafOfModules_isInvertible M
  have := IsInvertible.sheafOfModules_isInvertible (𝟙_ (ℙ(n; Spec (.of k))).Modules)
  let s (a : n) : 𝟙_ X.Modules ⟶ M :=
    (pullbackObjUnitIso j).inv ≫ (pullback j).map (ProjectiveSpace.coordinateSection n _ a)
  have opens (a : n) : (Hom.zeroLocus (s a)).support.compl =
      j ⁻¹ᵁ ProjectiveSpace.standardOpen n (Spec (.of k)) a := by
    have same : (s a).zeroLocus =
        ((pullback j).map (ProjectiveSpace.coordinateSection n _ a)).zeroLocus :=
      Hom.zeroLocus_eq_of_arrowIso _ _ (Arrow.isoMk (pullbackObjUnitIso j).symm (Iso.refl _)
        (Category.comp_id _).symm)
    rw [same, ← Hom.comap_zeroLocus, ← ProjectiveSpace.compl_support_zeroLocus_coordinateSection]
    exact (congrArg TopologicalSpace.Closeds.compl
      (Scheme.IdealSheafData.support_comap _ j)).trans rfl
  have cov : ⨆ a, (Hom.zeroLocus (s a)).support.compl = ⊤ := by
    simp_rw [opens, ← Scheme.Hom.preimage_iSup, ProjectiveSpace.iSup_standardOpen,
      Scheme.Hom.preimage_top]
  have : Nonempty n := by
    let x : X := Classical.choice inferInstance
    have hx : x ∈ ⨆ a, (Hom.zeroLocus (s a)).support.compl := by rw [cov]; trivial
    obtain ⟨a, _⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨a⟩
  obtain ⟨N, hN, β, hβ, _, φ, hφ, w, ⟨iso⟩⟩ :=
    Scheme.Modules.exists_immersion_power_of_affine_cover (f ≫ p) M s
      (fun a => by rw [opens]; exact (ProjectiveSpace.isAffineOpen_standardOpen n _ a).preimage j) cov
  have : IsProper (φ ≫ ℙ(β; Spec (.of k)) ↘ Spec (.of k)) := w ▸ inferInstance
  have : IsProper φ := IsProper.of_comp φ (ℙ(β; Spec (.of k)) ↘ Spec (.of k))
  have closed : IsClosedImmersion φ := (IsClosedImmersion.iff_isProper_and_mono φ).mpr
    ⟨inferInstance, inferInstance⟩
  let cmp : M ≅ ((pullback f).obj L).tensorPow r :=
    (pullbackComp f i).symm.app T ≪≫ (pullback f).mapIso e ≪≫
      (nonempty_pullback_tensorPow_iso f L r).some
  apply isAmple_of_power _ hr
  refine ⟨inferInstance, N, hN, β, φ, hβ, closed, w, ⟨?_⟩⟩
  exact iso.symm ≪≫ tensorPowerIso cmp N

end
end Fpt.MilneConstant
