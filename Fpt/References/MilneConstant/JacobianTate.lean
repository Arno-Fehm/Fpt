import Fpt.References.MilneConstant.PrimaryTate
import WeilConjectures.GroupTheory.TateModuleQuotient

/-! Frobenius-equivariant homomorphisms on the finite torsion of a Jacobian.

For a finite field and `ℓ = 2 ≠ char k`, the finite-level groups entering
the computation of `Ext¹(J,E)[2^n]` are the Frobenius-equivariant maps
`J[2^n] → E[2^n]`. A compatible family of these maps induces a
Frobenius-equivariant linear map `T₂J → T₂E`. We construct this map on the
Weil library's Tate modules of the two groups of geometric points. -/

namespace Fpt.MilneConstant.JacobianTate
open AddCommGroup
noncomputable section

abbrev torsion (A : Type*) [AddCommGroup A] (n : ℕ) :=
  AddSubgroup.torsionBy A ((2 : ℤ)^n)

variable {J E : Type*} [AddCommGroup J] [AddCommGroup E]

def inclusion {i j : ℕ} (h : i ≤ j) : torsion J i →+ torsion J j where
  toFun x := ⟨x.1, by
    change (2 : ℤ)^j • x.1 = 0
    rw [← Nat.sub_add_cancel h, pow_add, mul_smul, show (2 : ℤ)^i • x.1 = 0 from x.2, smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def action (j : J →+ J) (n : ℕ) : torsion J n →+ torsion J n :=
  (j.comp (torsion J n).subtype).codRestrict _ (fun x => AddSubgroup.apply_mem_torsionBy j x.2)

/-- Every additive map with domain `J[2^n]` lands in `E[2^n]` automatically. -/
theorem image_mem (n : ℕ) (f : torsion J n →+ E) (x : torsion J n) :
    f x ∈ torsion E n := by
  change (2 : ℤ)^n • f x = 0
  rw [← map_zsmul, show (2 : ℤ)^n • x = 0 from Subtype.ext x.2, map_zero]

/-- Frobenius-equivariant homomorphisms `J[2^n] → E[2^n]`. -/
def equivariantHom (j : J →+ J) (e : E →+ E) (n : ℕ) :
    AddSubgroup (torsion J n →+ E) where
  carrier := {f | ∀ x, f (action j n x) = e (f x)}
  zero_mem' := fun _ => (map_zero e).symm
  add_mem' {f g} hf hg x := by simp only [AddMonoidHom.add_apply, map_add, hf x, hg x]
  neg_mem' {f} hf x := by simp only [AddMonoidHom.neg_apply, map_neg, hf x]

instance finite_equivariantHom (j : J →+ J) (e : E →+ E) (n : ℕ)
    [Finite (torsion J n)] [Finite (torsion E n)] : Finite (equivariantHom j e n) :=
  Finite.of_injective
    (fun f : equivariantHom j e n => fun x : torsion J n => (⟨f.1 x,image_mem n f.1 x⟩ : torsion E n))
    (fun _ _ h => Subtype.ext (AddMonoidHom.ext (fun x =>
      congrArg (fun y : torsion E n => y.1) (congrFun h x))))

def restrict (j : J →+ J) (e : E →+ E) {m n : ℕ} (h : m ≤ n) :
    equivariantHom j e n →+ equivariantHom j e m where
  toFun f := ⟨f.1.comp (inclusion h), fun x => f.2 (inclusion h x)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {j : J →+ J} {e : E →+ E} (f : ∀ n : ℕ, equivariantHom j e n)

def Compatible : Prop := ∀ {m n : ℕ} (h : m ≤ n), restrict j e h (f n) = f m

private theorem value_compatible (compat : Compatible f) {m n : ℕ} (h : m ≤ n) (x : torsion J m) :
    (f n).1 (inclusion h x) = (f m).1 x :=
  congrArg (fun g : equivariantHom j e m => g.1 x) (compat h)

/-- A compatible family of homomorphisms of finite torsion groups induces
a `ℤ₂`-linear homomorphism of their integral Tate modules. -/
def linearMap (compat : Compatible f) : tateModule 2 J →ₗ[ℤ_[2]] tateModule 2 E where
  toFun t := ⟨fun n => (f n).1 (tateModule.toTorsionBy 2 J n t), fun n => image_mem n _ _,
    fun n => by
      rw [← map_zsmul]
      have h : (2 : ℤ) • tateModule.toTorsionBy 2 J (n+1) t =
          inclusion (Nat.le_succ n) (tateModule.toTorsionBy 2 J n t) :=
        Subtype.ext (tateModule.zsmul_coe_succ t n)
      change (f (n+1)).1 ((2 : ℤ) • tateModule.toTorsionBy 2 J (n+1) t) = _
      rw [h]
      exact value_compatible f compat _ _⟩
  map_add' s t := Subtype.ext (funext (fun n => by
    change (f n).1 (tateModule.toTorsionBy 2 J n (s+t)) = _ + _
    rw [map_add, map_add]))
  map_smul' c t := Subtype.ext (funext (fun n => by
    change (f n).1 (tateModule.toTorsionBy 2 J n (c • t)) = (c.appr n : ℤ) • _
    rw [← map_zsmul]
    rfl))

theorem linearMap_commutes (compat : Compatible f) (t : tateModule 2 J) :
    linearMap f compat (tateModule.map j t) = tateModule.map e (linearMap f compat t) :=
  Subtype.ext (funext (fun n => (f n).2 (tateModule.toTorsionBy 2 J n t)))

/-- When `J` is two-divisible, equality of a Tate homomorphism and a geometric
homomorphism modulo `2^n` implies equality on every point of `J[2^n]`. -/
theorem agree_on_torsion (compat : Compatible f) (divide : ∀ x : J, ∃ y : J, (2 : ℤ) • y = x) (n : ℕ)
    (g : J →+ E) (agree : ∀ t : tateModule 2 J, (linearMap f compat t).1 n = g (t.1 n)) :
    ∀ x : torsion J n, (f n).1 x = g x.1 := by
  intro x
  obtain ⟨t,rfl⟩ := tateModule.surjective_toTorsionBy divide n x
  exact agree t

end
end Fpt.MilneConstant.JacobianTate
