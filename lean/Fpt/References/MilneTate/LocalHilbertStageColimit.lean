import Fpt.References.MilneTate.LocalHilbertStageInjection

/-! Universal property of the continuous Brauer group as the filtered
union of finite relative H² groups with ordinary Galois inflation. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll
noncomputable section
variable {K : Type} [Field K]

theorem inflation_transition {E J : Stage K} (h : E ≤ J) (x : finiteHTwo E) :
    inflation J ((transition h).onClasses x) = inflation E x := by
  obtain ⟨z,rfl⟩ := project_surjective E x
  rw [(transition h).project_natural,inflation_project,inflation_project,(transition h).inflate_natural]

/-- Every compatible family of homomorphisms on the finite relative
Brauer groups extends uniquely to the absolute continuous Brauer group. -/
theorem existsUnique_extend {A : Type*} [AddCommGroup A] (I : (E : Stage K) → finiteHTwo E →+ A)
    (hc : ∀ {E J : Stage K} (h : E ≤ J) (x : finiteHTwo E), I J ((transition h).onClasses x) = I E x) :
    ∃! q : Brauer.Group K →+ A, ∀ (E : Stage K) (y : finiteHTwo E), q (inflation E y) = I E y := by
  let e (x : Brauer.Group K) := (exists_inflated_class x).choose
  let y (x : Brauer.Group K) := (exists_inflated_class x).choose_spec.choose
  have represents (x : Brauer.Group K) : inflation (e x) (y x) = x :=
    (exists_inflated_class x).choose_spec.choose_spec
  let q (x : Brauer.Group K) := I (e x) (y x)
  have eq (E : Stage K) (a : finiteHTwo E) : q (inflation E a) = I E a := by
    let F := e (inflation E a)
    let b := y (inflation E a)
    let J := F ⊔ E
    have hF : F ≤ J := le_sup_left
    have hE : E ≤ J := le_sup_right
    have same : (transition hF).onClasses b = (transition hE).onClasses a := by
      apply inflation_injective J
      rw [inflation_transition,inflation_transition]
      exact represents _
    exact (hc hF b).symm.trans ((congrArg (I J) same).trans (hc hE a))
  let Q : Brauer.Group K →+ A := {
    toFun := q
    map_zero' := by
      let E := e 0
      simpa only [map_zero] using eq E 0
    map_add' := fun x w => by
      let J := e x ⊔ e w
      have hx : e x ≤ J := le_sup_left
      have hw : e w ≤ J := le_sup_right
      let a := (transition hx).onClasses (y x)
      let b := (transition hw).onClasses (y w)
      have ea : inflation J a = x := (inflation_transition hx _).trans (represents x)
      have eb : inflation J b = w := (inflation_transition hw _).trans (represents w)
      rw [← ea,← eb,← map_add,eq,eq,eq,map_add] }
  refine ⟨Q,eq,fun f hf => AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨E,z,rfl⟩ := exists_inflated_class x
  exact (hf E z).trans (eq E z).symm

end
end Fpt.MilneTate.BrauerStage
