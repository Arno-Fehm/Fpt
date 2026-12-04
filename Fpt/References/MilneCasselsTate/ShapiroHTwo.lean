import Fpt.References.MilneLocalEuler.Shapiro
import Fpt.References.MilneTate.WeilTwo
import Fpt.References.PoonenStoll.ContinuousHTwo

/-! Degree-two Shapiro detection for continuous cocycles with values in
a sign permutation module. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler.Shapiro Fpt.MilneTate Fpt.PoonenStoll.Connecting MulAction
noncomputable section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
  [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [Finite X]

private def evalSign (r : X) : Functions X →+ MuTwo where
  toFun f := f r
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restrict to a point stabilizer and evaluate a sign-valued function
at that point. -/
def stabilizerHTwo (r : X) : hTwo G (Functions X) →+ hTwo (stabilizer G r) MuTwo :=
  mapHTwo (⟨(stabilizer G r).subtype,continuous_subtype_val⟩ : stabilizer G r →ₜ* G)
    (evalSign r) continuous_of_discreteTopology (fun g f => by
      change f (g.val⁻¹ • r) = f r
      rw [show g.val⁻¹ • r = r from (g⁻¹).property])

section Transitive
variable [IsPretransitive G X] (r : X)

private theorem continuous_transfer (t : X → G)
    (fac : ∀ g x, g * t (g⁻¹ • x) = t x * (transfer r g x).val) (x : X) :
    Continuous (fun g : G => transfer r g x) := by
  have eq : (fun g : G => (transfer r g x).val) = fun g => (t x)⁻¹ * (g * t (g⁻¹ • x)) := by
    funext g
    rw [fac,inv_mul_cancel_left]
  apply continuous_induced_rng.mpr
  change Continuous (fun g : G => (transfer r g x).val)
  rw [eq]
  exact continuous_const.mul (continuous_id.mul (continuous_of_discreteTopology.comp
    (continuous_inv.smul continuous_const)))

/-- A degree-two cocycle on an orbit admits a continuous primitive if
its restriction evaluated at the base point admits one. -/
theorem transitive_stabilizerHTwo_injective :
    Function.Injective (stabilizerHTwo (G := G) r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,Functions X) →+ _).range z
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
  let bit : MuTwo → ZMod 2 := fun z => z
  let v : C(stabilizer G r,ZMod 2) :=
    ⟨fun h => bit (b h), (continuous_of_discreteTopology (f := bit)).comp b.continuous⟩
  have eqb (g h : stabilizer G r) : v g + v h - v (g*h) = u.val (g.val,h.val) r :=
    congrArg (fun c : twoCocycles (stabilizer G r) MuTwo => c.val (g,h)) hb
  obtain ⟨t,move,fac⟩ := exists_transversal (G := G) r
  let c : C(G,Functions X) := ⟨fun g x =>
    u.val (g,t (g⁻¹ • x)) x - u.val (t x,(transfer r g x).val) x + v (transfer r g x), by
      change Continuous (fun g : G => fun x : X => _)
      apply continuous_pi
      intro x
      have h₁ : Continuous (fun g : G => u.val (g,t (g⁻¹ • x)) x) :=
        (continuous_apply x).comp (u.val.continuous.comp (continuous_id.prodMk
          (continuous_of_discreteTopology.comp (continuous_inv.smul continuous_const))))
      have h₂ : Continuous (fun g : G => u.val (t x,(transfer r g x).val) x) :=
        (continuous_apply x).comp (u.val.continuous.comp (continuous_const.prodMk
          (continuous_subtype_val.comp (continuous_transfer r t fac x))))
      have h₃ : Continuous (fun g : G => v (transfer r g x)) :=
        v.continuous.comp (continuous_transfer r t fac x)
      exact (h₁.sub h₂).add h₃⟩
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨c,Subtype.ext (ContinuousMap.ext (fun ⟨g,h⟩ => funext (fun x => ?_)))⟩
  let y := g⁻¹ • x
  let w := h⁻¹ • y
  let a := transfer r g x
  let d := transfer r h y
  have hw : (g*h)⁻¹ • x = w := by simp only [w,y,mul_inv_rev,mul_smul]
  have hr : (t x)⁻¹ • x = r := inv_smul_eq_iff.mpr (move x).symm
  have coc (g h l : G) (x : X) :
      u.val (g,h) x + u.val (g*h,l) x = u.val (h,l) (g⁻¹ • x) + u.val (g,h*l) x :=
    congrFun (u.property g h l) x
  have E₁ := coc g h (t w) x
  have E₂ := coc g (t y) d.val x
  have E₃ := coc (t x) a.val d.val x
  have E₀ := eqb a d
  have sg : g*t y = t x*a.val := fac g x
  have sh : h*t w = t y*d.val := fac h y
  rw [sh] at E₁
  rw [sg] at E₂
  rw [hr] at E₃
  change (u.val (g,t y) x - u.val (t x,a.val) x + v a) +
    (u.val (h,t w) y - u.val (t y,d.val) y + v d) -
    (u.val (g*h,t ((g*h)⁻¹ • x)) x -
      u.val (t x,(transfer r (g*h) x).val) x + v (transfer r (g*h) x)) = u.val (g,h) x
  rw [hw,transfer_mul]
  change _ + _ - (u.val (g*h,t w) x - u.val (t x,a.val*d.val) x + v (a*d)) = _
  change _ + _ = u.val (h,t w) y + _ at E₁
  change _ + _ = u.val (t y,d.val) y + _ at E₂
  linear_combination E₂ - E₃ - E₁ + E₀
end Transitive
end
end Fpt.MilneCasselsTate
