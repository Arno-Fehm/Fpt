import Fpt.References.MilneConstant.TateThetaGaloisFinite
import Fpt.References.MilneConstant.TateThetaLevelImage

/-! Galois covariance of the integral theta pairing on the original geometric Tate module. -/

namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules AddCommGroup

universe u
noncomputable section
set_option quotPrecheck false

variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
local notation "β" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "Aₖ" => geometricConstantBaseChange (K := K) A
local notation "Tₐ" => T (Gp (K := K) A)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem levelKilled (m : ℕ) (x : thetaTorsion Aₖ m) : x.val ^ m = 1 :=
  x.property

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
private theorem geometricThetaAtLevel_galois (σ : K ≃ₐ[k] K) (n : ℕ) (x : Tₐ) :
    let e := tateModule.congr (ℓ := 2) (geometricSections (K := K) A)
    thetaAtLevel Aₖ n (2^n) rfl (tateLevel 2 (e (tateModule.map (pointAction A σ) x)) n) =
      thetaTorsionGalois A σ (2^n)
        (thetaAtLevel Aₖ n (2^n) rfl (tateLevel 2 (e x) n)) := by
  intro e
  apply Subtype.ext
  let g := geometricSections (K := K) A
  change (g (pointAction A σ (x.val n))).toMul =
    (g (pointAction A σ (g.symm (g (x.val n))))).toMul
  rw [g.symm_apply_apply]

variable (L : A.left.Modules) [Scheme.Modules.IsInvertible L]
local notation "M" => (Scheme.Modules.pullback (pullback.fst A.hom β)).obj L

/-- On the integral theta form, the Galois action on both Tate point arguments
induces the ordinary cyclotomic action on its value. -/
theorem geometricThetaPairing_galois
    (hsymm : Nonempty (overPullback ι[Aₖ] M ≅ M)) (σ : K ≃ₐ[k] K) (x y : Tₐ) :
    geometricThetaPairing A M hsymm
      (tateModule.map (pointAction A σ) x) (tateModule.map (pointAction A σ) y) =
    tateModule.map (ℓ := 2) (Units.map σ.toRingHom.toMonoidHom).toAdditive
      (geometricThetaPairing A M hsymm x y) := by
  let e := tateModule.congr (ℓ := 2) (geometricSections (K := K) A)
  apply Subtype.ext
  funext n
  apply Additive.toMul.injective
  change (tateLevel 2 (thetaTatePairing Aₖ M hsymm
      (e (tateModule.map (pointAction A σ) x))
      (e (tateModule.map (pointAction A σ) y))) n).val.toMul =
    Units.map σ.toRingHom.toMonoidHom
      (tateLevel 2 (thetaTatePairing Aₖ M hsymm (e x) (e y)) n).val.toMul
  rw [thetaTatePairing_level, thetaTatePairing_level]
  let H := thetaTorsion Aₖ (2^n)
  change thetaPairing H M (2^n) (levelKilled A (2^n))
      (thetaAtLevel Aₖ n (2^n) rfl (tateLevel 2 (e (tateModule.map (pointAction A σ) x)) n))
      (thetaAtLevel Aₖ n (2^n) rfl (tateLevel 2 (e (tateModule.map (pointAction A σ) y)) n)) =
    Units.map σ.toRingHom.toMonoidHom
      (thetaPairing H M (2^n) (levelKilled A (2^n))
        (thetaAtLevel Aₖ n (2^n) rfl (tateLevel 2 (e x) n))
        (thetaAtLevel Aₖ n (2^n) rfl (tateLevel 2 (e y) n)))
  rw [geometricThetaAtLevel_galois A σ n x, geometricThetaAtLevel_galois A σ n y]
  exact thetaPairing_galois A L (2^n) σ _ _

end
end Fpt.MilneConstant.TateGraph
