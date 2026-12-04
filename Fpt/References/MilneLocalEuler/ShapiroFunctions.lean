import Fpt.Section03.General.ContinuousKummer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.ZMod

/-! Functions on a discrete permutation set, with the pullback action;
restriction followed by evaluation at a point gives a character of its
stabilizer. This is the cochain map in degree-one Shapiro. -/

namespace Fpt.MilneLocalEuler.Shapiro
open Fpt.Kummer MulAction
noncomputable section

/-- The permutation module, with pullback action on functions. -/
def Functions (X : Type*) := X → ZMod 2

instance {X : Type*} : AddCommGroup (Functions X) := inferInstanceAs (AddCommGroup (X → ZMod 2))
instance {X : Type*} : TopologicalSpace (Functions X) := inferInstanceAs (TopologicalSpace (X → ZMod 2))
instance {X : Type*} : IsTopologicalAddGroup (Functions X) :=
  inferInstanceAs (IsTopologicalAddGroup (X → ZMod 2))
instance {X : Type*} [Finite X] : DiscreteTopology (Functions X) :=
  inferInstanceAs (DiscreteTopology (X → ZMod 2))

instance {G X : Type*} [Group G] [MulAction G X] : DistribMulAction G (Functions X) where
  smul g f x := f (g⁻¹ • x)
  one_smul f := funext fun x => by change f ((1 : G)⁻¹ • x) = f x; simp
  mul_smul g h f := funext fun x => by change f ((g*h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x)); simp [mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] theorem smul_apply {G X : Type*} [Group G] [MulAction G X]
    (g : G) (f : Functions X) (x : X) : (g • f) x = f (g⁻¹ • x) := rfl

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

instance : ContinuousSMul G (Functions X) := by
  constructor
  change Continuous (fun p : G × (X → ZMod 2) => fun x : X => p.2 (p.1⁻¹ • x))
  apply continuous_pi
  intro x
  have he : Continuous (fun p : (X → ZMod 2) × X => p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun y => continuous_apply y
  exact he.comp (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))

/-- Continuous additive characters of a multiplicatively written group. -/
abbrev Character (H : Type*) [Group H] [TopologicalSpace H] :=
  Additive (H →ₜ* Multiplicative (ZMod 2))

theorem cocycle_at_one (c : cocycles G (Functions X)) : c.val 1 = 0 := by
  simpa only [one_mul, one_smul, left_eq_add] using c.property.2 1 1

def evaluateCocycles (x : X) : cocycles G (Functions X) →+ Character (stabilizer G x) where
  toFun c := Additive.ofMul {
    toFun g := Multiplicative.ofAdd (c.val g.val x)
    map_one' := by change c.val 1 x = 0; rw [cocycle_at_one]; rfl
    map_mul' g h := by
      change c.val (g.val*h.val) x = c.val g.val x + c.val h.val x
      have e : g.val⁻¹ • x = x := (g⁻¹).property
      exact (congrFun (c.property.2 g.val h.val) x).trans (by change _ + c.val h.val (g.val⁻¹ • x) = _; rw [e])
    continuous_toFun := (continuous_apply x).comp (c.property.1.comp continuous_subtype_val) }
  map_zero' := by apply ContinuousMonoidHom.ext; intro g; rfl
  map_add' a b := by apply ContinuousMonoidHom.ext; intro g; rfl

theorem evaluate_coboundary (x : X) (b : Functions X) :
    evaluateCocycles x (coboundary G (Functions X) b) = 0 := by
  apply ContinuousMonoidHom.ext
  intro g
  change b (g.val⁻¹ • x) - b x = 0
  rw [show g.val⁻¹ • x = x from (g⁻¹).property, sub_self]

def evaluate (x : X) : continuousHOne G (Functions X) →+ Character (stabilizer G x) :=
  QuotientAddGroup.lift _ (evaluateCocycles x) (by rintro _ ⟨b,rfl⟩; exact evaluate_coboundary x b)

@[simp] theorem evaluate_mk (x : X) (c : cocycles G (Functions X)) :
    evaluate x (QuotientAddGroup.mk' _ c) = evaluateCocycles x c := rfl

end
end Fpt.MilneLocalEuler.Shapiro
