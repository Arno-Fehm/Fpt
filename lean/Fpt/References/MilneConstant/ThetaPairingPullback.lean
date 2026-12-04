import Fpt.References.MilneConstant.ThetaTensorPairing
import Fpt.References.MilneConstant.TateThetaTranslationAut

/-! Functoriality of finite theta pairings under homomorphisms of abelian varieties. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement
universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k] {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B]
variable [IsAbelianVariety A] [IsAbelianVariety B] (f : A ⟶ B) [IsMonHom f]

private theorem translateSection_hom (x : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    translateSection x ≫ f = f ≫ translateSection (x ≫ f) := by
  simp [translateSection, MonObj.mul_comp, MonObj.comp_mul, ← Category.assoc]

def thetaTorsionHom (m : ℕ) (x : thetaTorsion A m) : thetaTorsion B m :=
  ⟨x.val ≫ f, by
    change (x.val ≫ f)^m = 1
    rw [← MonObj.pow_comp, show x.val^m = 1 from x.property, MonObj.one_comp]⟩

variable (m : ℕ) (L : B.left.Modules)
local notation "H" => thetaTorsion A m
local notation "J" => thetaTorsion B m

private def pullPair (x : H) (a : ThetaGroup J L)
    (ha : thetaProjection J L a = thetaTorsionHom f m x) : equivariantModuleAut f.left L :=
  ⟨(thetaTranslationAut A x.val, a.val.2), by
    change f.left ≫ a.val.2.asIso.inv.base = (translateSection x.val).left ≫ f.left
    have h : a.val.2.asIso.inv.base = (translateSection (thetaProjection J L a).val).left := a.property
    rw [h, ha]
    exact congrArg Over.Hom.left (translateSection_hom f x.val).symm⟩

private def pullLift (x : H) (a : ThetaGroup J L)
    (ha : thetaProjection J L a = thetaTorsionHom f m x) : ThetaGroup H (overPullback f L) :=
  ⟨(x, modulePullbackAut f.left L (pullPair f m L x a ha)), by
    change (modulePullbackAut f.left L _).asIso.inv.base = (translateSection x.val).left
    rw [modulePullbackAut_inv_base]
    rfl⟩

private theorem pullLift_commutator [L.IsInvertible] (x y : H) (a b : ThetaGroup J L)
    (ha : thetaProjection J L a = thetaTorsionHom f m x)
    (hb : thetaProjection J L b = thetaTorsionHom f m y) :
    thetaCommutator H _ (pullLift f m L x a ha) (pullLift f m L y b hb) =
      thetaCommutator J L a b := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  let : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  have : f.left.IsOver (Spec (.of k)) := ⟨f.w⟩
  apply moduleFieldScalar_vertical_injective H (overPullback f L)
  dsimp only
  rw [← thetaCommutator_moduleAut]
  exact modulePullbackAut_commutator_fieldScalar f.left L (pullPair f m L x a ha)
    (pullPair f m L y b hb) ((Commute.all x.val y.val).map (thetaTranslationAut A))
    _ (thetaCommutator_moduleAut J L a b)

/-- Pulling a line bundle back along a group homomorphism sends the theta
pairing to the pairing of the images of the two torsion points. -/
theorem thetaPairing_pullback [L.IsInvertible] (x y : H) :
    thetaPairing H (overPullback f L) m (fun u => u.property) x y =
      thetaPairing J L m (fun u => u.property) (thetaTorsionHom f m x) (thetaTorsionHom f m y) := by
  obtain ⟨a,ha⟩ := thetaProjection_surjective J L m (fun u => u.property) (thetaTorsionHom f m x)
  obtain ⟨b,hb⟩ := thetaProjection_surjective J L m (fun u => u.property) (thetaTorsionHom f m y)
  let e := (nonempty_pullback_tensorPow_iso f.left L m).some
  let a' := pullLift f m _ x a ha
  let b' := pullLift f m _ y b hb
  let z := thetaIsoLift H _ _ e a'
  let w := thetaIsoLift H _ _ e b'
  calc
    _ = thetaCommutator H _ z w := thetaPairing_projection H _ m _ z w
    _ = thetaCommutator H _ a' b' := thetaIsoLift_commutator H _ _ e a' b'
    _ = thetaCommutator J _ a b := pullLift_commutator f m _ x y a b ha hb
    _ = _ := ha ▸ hb ▸ (thetaPairing_projection J L m _ a b).symm
end
end Fpt.MilneConstant
