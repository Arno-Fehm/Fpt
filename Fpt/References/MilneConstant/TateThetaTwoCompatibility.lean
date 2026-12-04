import Fpt.References.MilneConstant.TateThetaIso
import Fpt.References.MilneConstant.TateThetaScalarTransport
import Fpt.References.MilneConstant.TateThetaTranslationAut

/-! Compatibility of theta commutators under the transition from `2m`- to `m`-torsion. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules
open scoped commutatorElement

universe u
noncomputable section
set_option quotPrecheck false

variable {k : Type u} [Field k]
variable (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
variable (M : A.left.Modules) [M.IsInvertible] (m : ℕ)

local notation "F" => (𝟙 A ^ (2 : ℕ)).left
local notation "H" => thetaTorsion A (2 * m)
local notation "J" => thetaTorsion A m
local notation "L" => M.tensorPow m
local notation "N" => M.tensorPow (2 * m)
local notation "P" => N ⊗ N

private theorem levelKilled (a : ℕ) (x : thetaTorsion A a) : x.val ^ a = 1 :=
  x.property

private def thetaLowerLift (x : H) (a : ThetaGroup J L)
    (ha : thetaProjection J L a = thetaTorsionTransition A 2 m x) :
    equivariantModuleAut F L :=
  ⟨(thetaTranslationAut A x.val, a.val.2), by
    change F ≫ a.val.2.asIso.inv.base = (translateSection x.val).left ≫ F
    have h : a.val.2.asIso.inv.base = (translateSection (thetaProjection J L a).val).left :=
      a.property
    rw [h, ha, thetaTorsionTransition_val]
    exact congrArg Over.Hom.left (translateSection_comp_npow A x.val 2).symm⟩

private def thetaPullbackLift
    (e : (Scheme.Modules.pullback F).obj L ≅ P) (x : H) (a : ThetaGroup J L)
    (ha : thetaProjection J L a = thetaTorsionTransition A 2 m x) : ThetaGroup H P :=
  ⟨(x, moduleIsoAut e (modulePullbackAut F L (thetaLowerLift A M m x a ha))), by
    change (moduleIsoAut e (modulePullbackAut F L
      (thetaLowerLift A M m x a ha))).asIso.inv.base = (translateSection x.val).left
    rw [moduleIsoAut_inv_base, modulePullbackAut_inv_base, thetaLowerLift, thetaTranslationAut_inv]⟩

private def thetaSquareLift (a : ThetaGroup H N) : ThetaGroup H P :=
  ⟨(thetaProjection H N a, moduleTensorAut N N ⟨(a.val.2, a.val.2), rfl⟩), by
    change (moduleTensorAut N N ⟨(a.val.2, a.val.2), rfl⟩).asIso.inv.base =
      (translateSection (thetaProjection H N a).val).left
    rw [moduleTensorAut_inv_base]
    exact a.property⟩

set_option maxHeartbeats 1000000 in
private theorem thetaPullbackLift_commutator
    (e : (Scheme.Modules.pullback F).obj L ≅ P) (x y : H) (a b : ThetaGroup J L)
    (ha : thetaProjection J L a = thetaTorsionTransition A 2 m x)
    (hb : thetaProjection J L b = thetaTorsionTransition A 2 m y) :
    thetaCommutator H P (thetaPullbackLift A M m e x a ha) (thetaPullbackLift A M m e y b hb) =
      thetaCommutator J L a b := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : (F).IsOver (Spec (.of k)) := ⟨(𝟙 A ^ (2 : ℕ)).w⟩
  let a' := thetaLowerLift A M m x a ha
  let b' := thetaLowerLift A M m y b hb
  let T := modulePullbackAut F L
  let c := thetaCommutator J L a b
  have hc : ⁅T a', T b'⁆ =
      (moduleAt A.left).mapAut _ (moduleFieldScalar ((Scheme.Modules.pullback F).obj L) c) :=
    modulePullbackAut_commutator_fieldScalar F L a' b'
      ((Commute.all x.val y.val).map (thetaTranslationAut A)) c
      (thetaCommutator_moduleAut J L a b)
  apply moduleFieldScalar_vertical_injective H P
  dsimp only
  rw [← thetaCommutator_moduleAut H P
    (thetaPullbackLift A M m e x a ha) (thetaPullbackLift A M m e y b hb)]
  change ⁅moduleIsoAut e (T a'), moduleIsoAut e (T b')⁆ = _
  exact (map_commutatorElement (moduleIsoAut e) (T a') (T b')).symm.trans
    ((congrArg (moduleIsoAut e) hc).trans (moduleIsoAut_fieldScalar e c))

private theorem thetaSquareLift_commutator (a b : ThetaGroup H N) :
    thetaCommutator H P (thetaSquareLift A M m a) (thetaSquareLift A M m b) =
      thetaCommutator H N a b ^ 2 := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  apply moduleFieldScalar_vertical_injective H P
  dsimp only
  rw [← thetaCommutator_moduleAut, pow_two]
  exact moduleTensorAut_commutator_fieldScalar N N
    ⟨(a.val.2, a.val.2), rfl⟩ ⟨(b.val.2, b.val.2), rfl⟩ _ _
    (thetaCommutator_moduleAut H N a b) (thetaCommutator_moduleAut H N a b)

/-- The finite theta pairing for a symmetric line bundle is compatible with the
two-adic transition. -/
theorem thetaPairing_two_transition
    (hsymm : Nonempty (overPullback ι[A] M ≅ M)) (x y : H) :
    thetaPairing J M m (levelKilled A m) (thetaTorsionTransition A 2 m x)
        (thetaTorsionTransition A 2 m y) =
      (thetaPairing H M (2 * m) (levelKilled A (2*m)) x y) ^ 2 := by
  obtain ⟨e⟩ := nonempty_iso_thetaLevel_pullback A M hsymm 2 m
  let e' : (N).tensorPow 2 ≅ P := whiskerLeftIso N (ρ_ N)
  let E := e ≪≫ e'
  obtain ⟨a, ha⟩ := thetaProjection_surjective J M m (levelKilled A m)
    (thetaTorsionTransition A 2 m x)
  obtain ⟨b, hb⟩ := thetaProjection_surjective J M m (levelKilled A m)
    (thetaTorsionTransition A 2 m y)
  obtain ⟨c, hc⟩ := thetaProjection_surjective H M (2 * m) (levelKilled A (2*m)) x
  obtain ⟨d, hd⟩ := thetaProjection_surjective H M (2 * m) (levelKilled A (2*m)) y
  rw [← ha, ← hb, ← hc, ← hd, thetaPairing_projection J M m _ a b,
    thetaPairing_projection H M (2*m) _ c d,
    ← thetaPullbackLift_commutator A M m E x y a b ha hb,
    ← thetaSquareLift_commutator A M m c d]
  exact thetaCommutator_eq_of_projection_eq H P _ _ _ _ hc.symm hd.symm

end
end Fpt.MilneConstant
