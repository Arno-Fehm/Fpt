import Fpt.References.MilneLocalEuler.ShapiroFunctions
import Mathlib.Tactic.Group

/-! Shapiro on a transitive discrete G-set. Fix a representative r and a
transporter t(x) with t(x)r=x. A stabilizer character gives the cocycle
at (g,x) by evaluation on t(x)⁻¹ g t(g⁻¹x). Changing the representatives
of a cocycle only changes this formula by a coboundary. -/

namespace Fpt.MilneLocalEuler.Shapiro
open Fpt.Kummer MulAction
noncomputable section
attribute [local instance] Classical.decEq

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
  [IsPretransitive G X]

private def transporter (r x : X) : G := if x = r then 1 else (exists_smul_eq G r x).choose

private theorem transporter_smul (r x : X) : transporter (G := G) r x • r = x := by
  by_cases hx : x = r
  · simp [transporter,hx]
  · simpa only [transporter,ite_eq_right hx] using (exists_smul_eq G r x).choose_spec

private theorem transporter_base (r : X) : transporter (G := G) r r = 1 := by simp [transporter]

/-- The stabilizer element obtained by lifting the edge from `g⁻¹ • x` to `x`. -/
def transfer (r : X) (g : G) (x : X) : stabilizer G r :=
  ⟨(transporter r x)⁻¹ * g * transporter r (g⁻¹ • x), by
    change ((transporter r x)⁻¹ * g * transporter r (g⁻¹ • x)) • r = r
    simp only [mul_smul, transporter_smul, smul_inv_smul]
    exact inv_smul_eq_iff.mpr (transporter_smul r x).symm⟩

/-- Representatives for the orbit and the factorization of their translates. -/
theorem exists_transversal (r : X) : ∃ t : X → G, (∀ x, t x • r = x) ∧
    ∀ g x, g * t (g⁻¹ • x) = t x * (transfer r g x).val := by
  refine ⟨transporter r,transporter_smul r,?_⟩
  intro g x
  change g * transporter r (g⁻¹ • x) =
    transporter r x * ((transporter r x)⁻¹ * g * transporter r (g⁻¹ • x))
  group

theorem transfer_mul (r x : X) (g h : G) :
    transfer r (g*h) x = transfer r g x * transfer r h (g⁻¹ • x) := by
  apply Subtype.ext
  change _ * (g*h) * transporter r ((g*h)⁻¹ • x) =
    (_ * g * transporter r (g⁻¹ • x)) * ((transporter r (g⁻¹ • x))⁻¹ * h * _)
  rw [mul_inv_rev, mul_smul]
  group

private theorem transfer_continuous (r x : X) : Continuous (fun g : G => transfer r g x) := by
  have h : Continuous (fun g : G => transporter (G := G) r (g⁻¹ • x)) :=
    (continuous_of_discreteTopology (f := transporter (G := G) r)).comp (continuous_inv.smul continuous_const)
  exact ((continuous_const.mul continuous_id).mul h).subtype_mk _

theorem transfer_continuous_pair (r : X) : Continuous (fun p : G × X => transfer r p.1 p.2) := by
  have tr : Continuous (transporter (G:=G) r) := continuous_of_discreteTopology
  exact (((tr.comp continuous_snd).inv.mul continuous_fst).mul
    (tr.comp (continuous_fst.inv.smul continuous_snd))).subtype_mk _

def inducedCocycle (r : X) (χ : Character (stabilizer G r)) : cocycles G (Functions X) :=
  ⟨fun g x => (χ.toMul (transfer r g x)).toAdd, by
    change Continuous (fun g : G => fun x : X => (χ.toMul (transfer r g x)).toAdd)
    exact continuous_pi fun x => χ.toMul.continuous.comp (transfer_continuous r x), by
    intro g h
    funext x
    change (χ.toMul (transfer r (g*h) x)).toAdd =
      (χ.toMul (transfer r g x)).toAdd + (χ.toMul (transfer r h (g⁻¹ • x))).toAdd
    rw [transfer_mul, map_mul]
    rfl⟩

theorem evaluate_induced (r : X) (χ : Character (stabilizer G r)) :
    evaluateCocycles r (inducedCocycle r χ) = χ := by
  apply ContinuousMonoidHom.ext
  intro g
  change χ.toMul (transfer r g.val r) = χ.toMul g
  apply congrArg χ.toMul
  apply Subtype.ext
  change (transporter r r)⁻¹ * g.val * transporter r (g.val⁻¹ • r) = _
  rw [show g.val⁻¹ • r = r from (g⁻¹).property, transporter_base]
  simp

private theorem evaluate_injective (r : X) : Function.Injective (evaluate (G := G) r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range v
  have he : ∀ h : stabilizer G r, c.val h.val r = 0 := fun h =>
    congrArg (fun χ : Character (stabilizer G r) => (χ.toMul h).toAdd) hv
  apply (QuotientAddGroup.eq_zero_iff c).mpr
  let b : Functions X := fun x => -(c.val (transporter r x) x)
  refine ⟨b,Subtype.ext (funext fun g => funext fun x => ?_)⟩
  let y := g⁻¹ • x
  let h := transfer r g x
  have prod : g * transporter r y = transporter r x * h.val := by
    change g * transporter r y = transporter r x * ((transporter r x)⁻¹ * g * transporter r y)
    group
  have hc : c.val g x + c.val (transporter r y) y = c.val (transporter r x) x := by
    have left := congrFun (c.property.2 g (transporter r y)) x
    have right := congrFun (c.property.2 (transporter r x) h.val) x
    change c.val (g * transporter r y) x = c.val g x + c.val (transporter r y) y at left
    change c.val (transporter r x * h.val) x =
      c.val (transporter r x) x + c.val h.val ((transporter (G := G) r x)⁻¹ • x) at right
    rw [show (transporter (G := G) r x)⁻¹ • x = r from inv_smul_eq_iff.mpr (transporter_smul r x).symm,
      he h, add_zero] at right
    exact left.symm.trans ((congrArg (fun k => c.val k x) prod).trans right)
  change -(c.val (transporter r y) y) - -(c.val (transporter r x) x) = c.val g x
  rw [← hc]
  abel

/-- Evaluation at one point identifies H¹ of a transitive permutation
module with continuous characters of its stabilizer. -/
def transitiveEquiv (r : X) : continuousHOne G (Functions X) ≃+ Character (stabilizer G r) :=
  AddEquiv.ofBijective (evaluate r) ⟨evaluate_injective r,fun χ =>
    ⟨QuotientAddGroup.mk' _ (inducedCocycle r χ),evaluate_induced r χ⟩⟩

@[simp] theorem transitiveEquiv_apply (r : X) (v : continuousHOne G (Functions X)) :
    transitiveEquiv r v = evaluate r v := rfl

end
end Fpt.MilneLocalEuler.Shapiro
