import Fpt.References.MilneConstant.TateFiniteTrace
import WeilConjectures.AlgebraicGeometry.Modules.FinitePushforward
import WeilConjectures.AlgebraicGeometry.Modules.HomOfBasis

/-! Normalized coherent trace for finite locally free morphisms of invertible degree. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Scheme Scheme.Modules
open Module

universe u

private theorem exists_trace_basis {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    [f.IsFiniteLocallyFreeOfDegree d] (W : Y.Opens) (x : Y) (hx : x ∈ W) :
    ∃ B : Y.Opens, B ≤ W ∧ x ∈ B ∧ IsAffineOpen B ∧
      (letI := (f.app B).hom.toAlgebra
       Nonempty (Basis (ULift.{u} (Fin d)) Γ(Y, B) Γ(X, f ⁻¹ᵁ B))) := by
  classical
  let M := (pushforward f).obj (𝟙_ X.Modules)
  have hr : M.IsFiniteLocallyFreeOfRank d := isFiniteLocallyFreeOfRank_pushforward_unit f d
  obtain ⟨I, U, hU, e⟩ :=
    SheafOfModules.isFiniteLocallyFreeOfRank_iff_exists_over_iso_free.{u, u, u}.mp hr
  obtain ⟨V, g, ⟨j, ⟨h⟩⟩, hxV⟩ := hU ⊤ x trivial
  have hxU : x ∈ U j := h.le hxV
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB, hBUW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U j ⊓ W from ⟨hxU, hx⟩)
      (U j ⊓ W).isOpen
  obtain ⟨e⟩ := e j
  refine ⟨B, hBUW.trans inf_le_right, hxB, hB, ?_⟩
  let := (f.app B).hom.toAlgebra
  let eB := sectionsLinearEquivOfOverIsoFree e (hBUW.trans inf_le_left)
  exact ⟨(Pi.basisFun Γ(Y, B) (ULift.{u} (Fin d))).map eB.symm⟩

/-- The structure sheaf is a retract of its finite locally free pushforward whenever the
degree is a unit. The retraction is the algebra trace divided by the degree on affine charts. -/
theorem exists_coherent_unit_retract_of_degree_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    [f.IsFiniteLocallyFreeOfDegree d] (hd : IsUnit (d : Γ(Y, ⊤))) :
    ∃ (i : 𝟙_ Y.Modules ⟶ (pushforward f).obj (𝟙_ X.Modules))
      (p : (pushforward f).obj (𝟙_ X.Modules) ⟶ 𝟙_ Y.Modules), i ≫ p = 𝟙 _ := by
  classical
  obtain ⟨c, hc⟩ := hd
  let M := (pushforward f).obj (𝟙_ X.Modules)
  let U := 𝟙_ Y.Modules
  let ι := {B : Y.Opens // IsAffineOpen B ∧
    (letI := (f.app B).hom.toAlgebra
     Nonempty (Basis (ULift.{u} (Fin d)) Γ(Y, B) Γ(X, f ⁻¹ᵁ B)))}
  let O : ι → Y.Opens := Subtype.val
  have hcov (W : Y.Opens) (x : Y) (hx : x ∈ W) : ∃ j, x ∈ O j ∧ O j ≤ W := by
    obtain ⟨B, hBW, hxB, hB, eB⟩ := exists_trace_basis f d W x hx
    exact ⟨⟨B, hB, eB⟩, hxB, hBW⟩
  let t (j : ι) := Y.presheaf.map (homOfLE (le_top : O j ≤ ⊤)).op (↑c⁻¹ : Γ(Y, ⊤))
  let φ (j : ι) : Γ(M, O j) →+ Γ(U, O j) := by
    letI := (f.app (O j)).hom.toAlgebra
    exact (AddMonoidHom.mulLeft (t j)).comp
      (Algebra.trace Γ(Y, O j) Γ(X, f ⁻¹ᵁ O j)).toAddMonoidHom
  have hcomp (i j : ι) (h : O j ≤ O i) (m : Γ(M, O i)) :
      φ j (M.presheaf.map (homOfLE h).op m) = U.presheaf.map (homOfLE h).op (φ i m) := by
    let := (f.app (O i)).hom.toAlgebra
    let := (f.app (O j)).hom.toAlgebra
    have hfree : Module.Free Γ(Y, O i) Γ(X, f ⁻¹ᵁ O i) := Module.Free.of_basis i.2.2.some
    change t j * Algebra.trace Γ(Y, O j) Γ(X, f ⁻¹ᵁ O j)
      (X.presheaf.map (homOfLE (f.preimage_mono h)).op m) =
        Y.presheaf.map (homOfLE h).op (t i * Algebra.trace Γ(Y, O i) Γ(X, f ⁻¹ᵁ O i) m)
    rw [map_mul, ← finite_trace_restrict_affine f i.2.1 j.2.1 h hfree m]
    congr 1
    exact (presheaf_map_homOfLE_map_homOfLE (M := U) le_top h _).symm
  have hsmul (i : ι) (a : Γ(Y, O i)) (m : Γ(M, O i)) : φ i (a • m) = a • φ i m := by
    let := (f.app (O i)).hom.toAlgebra
    let b : Γ(X, f ⁻¹ᵁ O i) := m
    let tr := Algebra.trace Γ(Y, O i) Γ(X, f ⁻¹ᵁ O i)
    change t i * tr (a • b) = a * (t i * tr b)
    calc
      _ = t i * (a * tr b) := congrArg (t i * ·) (tr.map_smul a b)
      _ = _ := mul_left_comm _ _ _
  let i : U ⟶ M := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let p : M ⟶ U := homOfBasis hcov hcomp hsmul
  have happ (j : ι) (a : Γ(U, O j)) : φ j (i.app (O j) a) = a := by
    let := (f.app (O j)).hom.toAlgebra
    have htc : t j * (d : Γ(Y, O j)) = 1 := by
      change (Y.presheaf.map (homOfLE le_top).op) (↑c⁻¹ : Γ(Y, ⊤)) * _ = _
      rw [← map_natCast (Y.presheaf.map (homOfLE (le_top : O j ≤ ⊤)).op).hom d,
        ← map_mul, ← hc, Units.inv_mul, map_one]
    let b : Γ(Y, O j) := a
    let E : Basis (ULift.{u} (Fin d)) Γ(Y, O j) Γ(X, f ⁻¹ᵁ O j) := j.2.2.some
    have hb := Algebra.trace_algebraMap_of_basis E b
    rw [Fintype.card_ulift, Fintype.card_fin, nsmul_eq_mul] at hb
    change t j * Algebra.trace Γ(Y, O j) Γ(X, f ⁻¹ᵁ O j)
      (algebraMap Γ(Y, O j) Γ(X, f ⁻¹ᵁ O j) b) = b
    calc
      _ = t j * ((d : Γ(Y, O j)) * b) := congrArg (t j * ·) hb
      _ = b := by rw [← mul_assoc, htc, one_mul]
  refine ⟨i, p, ?_⟩
  ext W a
  change p.app W (i.app W a) = a
  apply (isBasisGlueValue_homOfBasis_app hcov hcomp hsmul _).unique hcov
  intro j hj
  rw [← Hom.app_presheaf_map i (homOfLE hj)]
  exact (happ j _).symm

end Fpt.MilneConstant
