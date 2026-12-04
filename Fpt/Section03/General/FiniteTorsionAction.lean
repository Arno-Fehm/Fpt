import Fpt.Section03.General.LocalThreeAction
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Group.Basic

/-! A faithful finite permutation image for a Galois module with three
nonzero points, retaining the original action and the open kernel. -/

namespace Fpt.JointImage
noncomputable section
variable (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V]

abbrev finiteActionImage := (MulAction.toPermHom G V).range

instance imageDistribAction : DistribMulAction (finiteActionImage G V) V where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := by
    obtain ⟨σ,hσ⟩ := g.property
    change g.val 0=0
    rw [←hσ]
    exact smul_zero σ
  smul_add g x y := by
    obtain ⟨σ,hσ⟩ := g.property
    change g.val (x+y)=g.val x+g.val y
    rw [←hσ]
    exact smul_add σ x y

abbrev finiteRepresentation : G →* finiteActionImage G V := (MulAction.toPermHom G V).rangeRestrict

theorem finiteRepresentation_surj : Function.Surjective (finiteRepresentation G V) :=
  MonoidHom.rangeRestrict_surjective _

theorem finiteRepresentation_smul (g : G) (x : V) : finiteRepresentation G V g • x=g • x := rfl

private def nonzeroPermutation (g : finiteActionImage G V) : Equiv.Perm {v : V // v≠0} where
  toFun v := ⟨g • v.val,fun he => v.property (by rw [← inv_smul_smul g v.val,he,smul_zero])⟩
  invFun v := ⟨g⁻¹ • v.val,fun he => v.property (by rw [← smul_inv_smul g v.val,he,smul_zero])⟩
  left_inv x := Subtype.ext (inv_smul_smul ..)
  right_inv x := Subtype.ext (smul_inv_smul ..)

private def permutationRepresentation : (finiteActionImage G V) →* Equiv.Perm {v : V // v≠0} where
  toFun := nonzeroPermutation G V
  map_one' := by ext x; apply one_smul
  map_mul' x y := by ext t; apply mul_smul

/-- The original Galois action yields a faithful action on the three nonzero points. -/
def finiteImageThreeAction (labels : {v : V // v≠0} ≃ Fin 3)
    (horbit : ∀ x y : V, x≠0 → y≠0 → ∃ g : G, g • x=y) :
    LocalThreeAction (finiteActionImage G V) V := by
  let ρ := permutationRepresentation G V
  let f := labels.permCongrHom.toMonoidHom.comp ρ
  refine ⟨labels,f,?_,?_,?_⟩
  · intro g h e
    have eqr : ρ g=ρ h := labels.permCongrHom.injective e
    apply Subtype.ext
    ext x
    by_cases hx : x=0
    · change g • x=h • x
      simp [hx]
    · exact congrArg Subtype.val (DFunLike.congr_fun eqr ⟨x,hx⟩)
  · intro g x
    change g • x.val=(labels.symm (labels ((ρ g) (labels.symm (labels x))))).val
    simp
    rfl
  · intro i j
    obtain ⟨g,he⟩ := horbit (labels.symm i).val (labels.symm j).val
      (labels.symm i).property (labels.symm j).property
    refine ⟨finiteRepresentation G V g,?_⟩
    change labels ((ρ (finiteRepresentation G V g)) (labels.symm i))=j
    rw [← labels.apply_symm_apply j]
    apply congrArg labels (Subtype.ext he)

theorem open_finiteRepresentation_kernel [Finite V] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul G V] :
    IsOpen ((finiteRepresentation G V).ker : Set G) := by
  classical
  have hop (x : V) : IsOpen ({g : G | g • x=x}) :=
    (isOpen_discrete ({x} : Set V)).preimage (continuous_id.smul (continuous_const : Continuous (fun _ : G => x)))
  have he : ((finiteRepresentation G V).ker : Set G)=⋂ x : V, {g : G | g • x=x} := by
    ext g
    rw [Set.mem_iInter]
    change finiteRepresentation G V g=1 ↔ ∀ x : V, g • x=x
    constructor
    · intro hg x
      simp [←finiteRepresentation_smul G V g x,hg]
    · intro h
      apply Subtype.ext
      exact Equiv.ext h
  rw [he]
  exact isOpen_iInter_of_finite hop

end
end Fpt.JointImage
