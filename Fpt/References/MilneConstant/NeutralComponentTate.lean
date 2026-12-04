import Fpt.References.MilneConstant.FrobeniusScalarSubgroup
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Every point of a compatible dyadic division tower lies on the identity
component of a finite-type group scheme with finitely many components.  This
allows the scalar Frobenius subgroup, which can be disconnected, to be used
through its neutral component. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
set_option quotPrecheck false
variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
local notation "P" => (𝟙_ (Over (Spec (.of k))) ⟶ G)
local notation "cc" => ConnectedComponents G.left

private theorem left_translate_comp (x y : P) :
    AlgebraicGeometry.GrpObj.mulLeft G y ≫ AlgebraicGeometry.GrpObj.mulLeft G x =
      AlgebraicGeometry.GrpObj.mulLeft G (x*y) := by
  rw [AlgebraicGeometry.GrpObj.mulLeft_eq_mul, AlgebraicGeometry.GrpObj.mulLeft_eq_mul,
    AlgebraicGeometry.GrpObj.mulLeft_eq_mul, MonObj.comp_mul, ← Category.assoc,
    toUnit_unique (_ ≫ toUnit G) (toUnit G), Category.comp_id, ← _root_.mul_assoc, MonObj.comp_mul]

private theorem left_translate_one :
    AlgebraicGeometry.GrpObj.mulLeft G (1:P) = 𝟙 G := by
  rw [AlgebraicGeometry.GrpObj.mulLeft_eq_mul, MonObj.comp_one, _root_.one_mul]

/-- The action of rational points on the finite set of connected components. -/
def componentAction : P →* Equiv.Perm cc := by
  let act (x : P) := (AlgebraicGeometry.GrpObj.mulLeft G x).left.continuous.connectedComponentsMap
  have one (a : cc) : act 1 a = a := by
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe a
    change ConnectedComponents.mk ((AlgebraicGeometry.GrpObj.mulLeft G 1).left z) = _
    rw [left_translate_one]
    rfl
  have mul (x y : P) (a : cc) : act x (act y a) = act (x*y) a := by
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe a
    exact congrArg (fun f : G ⟶ G => ConnectedComponents.mk (f.left z)) (left_translate_comp G x y)
  let e (x : P) : Equiv.Perm cc :=
    { toFun := act x, invFun := act x⁻¹
      left_inv := fun a => (mul x⁻¹ x a).trans (by rw [inv_mul_cancel,one])
      right_inv := fun a => (mul x x⁻¹ a).trans (by rw [mul_inv_cancel,one]) }
  exact ⟨⟨e, Equiv.ext one⟩,fun x y => Equiv.ext fun a => (mul x y a).symm⟩

private theorem group_action_tate_trivial {A B : Type*} [CommGroup A] [Group B] [Finite B]
    (f : A →* B) (t : tateModule 2 (Additive A)) (n : ℕ) : f (t.1 n).toMul = 1 := by
  let m := Nat.card B
  let y := f (t.1 (n+m)).toMul
  have ht := tateModule.pow_zsmul_coe t (n+m)
  have hy : y^(2^(n+m):ℕ) = 1 := by
    have eq := congrArg (fun x : Additive A => f x.toMul) ht
    rw [← zpow_natCast]
    simpa [y] using eq
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp (orderOf_dvd_of_pow_eq_one hy)
  have bound : i ≤ m := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (ho ▸ orderOf_le_card (x:=y))
  have order : orderOf y ∣ 2^m := ho ▸ pow_dvd_pow 2 bound
  have eq := congrArg (fun x : Additive A => f x.toMul) (tateModule.pow_zsmul_coe_add t n m)
  have poweq : y ^ (2^m : ℕ) = f (t.1 n).toMul := by
    rw [← zpow_natCast]
    simpa [y] using eq
  exact poweq.symm.trans (orderOf_dvd_iff_pow_eq_one.mp order)

/-- The support of every term of a two-primary Tate tower belongs to the identity
component; disconnected components carry no such infinitely divisible tower. -/
theorem tatePoint_mem_neutral_component [IsCommMonObj G] [Finite cc]
    (t : tateModule 2 (Additive P)) (n : ℕ) (s : (𝟙_ (Over (Spec (.of k)))).left) :
    (t.1 n).toMul.left s ∈ connectedComponent (η[G].left s) := by
  have h := group_action_tate_trivial (componentAction G) t n
  let x := (t.1 n).toMul
  have hη : η[G] ≫ AlgebraicGeometry.GrpObj.mulLeft G x = x := by
    rw [AlgebraicGeometry.GrpObj.comp_mulLeft_eq_mul, toUnit_unit, Category.id_comp]
    change x * (1:P) = _
    exact mul_one _
  apply ConnectedComponents.coe_eq_coe'.mp
  have e := DFunLike.congr_fun h (ConnectedComponents.mk (η[G].left s))
  change (ConnectedComponents.mk ((η[G] ≫ AlgebraicGeometry.GrpObj.mulLeft G x).left s)) = _ at e
  exact (congrArg (fun f : P => ConnectedComponents.mk (f.left s)) hη.symm).trans e

end
end Fpt.MilneConstant.TateGraph
