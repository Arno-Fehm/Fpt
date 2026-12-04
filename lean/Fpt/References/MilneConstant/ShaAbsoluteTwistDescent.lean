import Fpt.References.MilneConstant.ShaKummerDescent

/-! Finiteness of the twist from vanishing of the constant Tate module over
the splitting field, using the previously proved Selmer bound. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.Kummer
attribute [local instance] Classical.decEq
set_option maxHeartbeats 45000
set_option synthInstance.maxHeartbeats 5000
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k

theorem finite_primarySha_of_absoluteSplit
    (L : FiniteGaloisIntermediateField (F) (SeparableClosure (F)))
    [Algebra k L] [IsScalarTower k (F) L]
    (a b : F) (ha : a ≠ 0) (changeModel : WeierstrassCurve.VariableChange L)
    (constant : changeModel • (shortModel a b).map (algebraMap (F) L) = constantModel L)
    (vanish : Subsingleton (tateModule 2 (absoluteSha k (constantModel L)))) :
    Finite (primarySha a b) := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap k L).injective 3
  letI : Finite (selmerGroup a b ha) := Fpt.MilneSelmer.finite_global_selmer a b ha
  let e := tateModule.congr (ℓ:=2) (constantKernelEquivSha L)
  letI : Subsingleton (tateModule 2 (locallyTrivialUpstairs (1:F) 0 L)) :=
    ⟨fun x y => e.injective (vanish.elim (e x) (e y))⟩
  exact finite_primarySha_of_constant_local_tate L a b changeModel constant ha

end
end Fpt.MilneConstant.ShaTate
