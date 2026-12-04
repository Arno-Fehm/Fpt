import Fpt.Section03.General.ContinuousKummer
import Mathlib.Topology.Algebra.Group.Subgroup

/-! Torsion in continuous one-cocycles is the space of continuous cocycles
in the torsion module. The identification carries the restricted boundary
to the ordinary boundary for the module killed by two. -/
namespace Fpt.Kummer
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The group action preserves the kernel of doubling. -/
instance : DistribMulAction G (torsionTwo A) where
  smul g x := ⟨g • x.val,by
    change 2 • (g • x.val) = 0
    rw [← smul_comm g (2 : ℕ),show 2 • x.val = 0 from x.property,smul_zero]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

variable (G A) [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul G A]

instance : ContinuousSMul G (torsionTwo A) where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
    : Continuous (fun z : G × torsionTwo A => z.1 • z.2.val)).subtype_mk _

def torsionCocyclesEquiv : torsionTwo (cocycles G A) ≃+ cocycles G (torsionTwo A) where
  toFun z := ⟨fun g => ⟨z.val.val g,congrArg (fun c : cocycles G A => c.val g) z.property⟩,
    z.val.property.1.subtype_mk _,fun g h => Subtype.ext (z.val.property.2 g h)⟩
  invFun c := ⟨⟨fun g => (c.val g).val,continuous_subtype_val.comp c.property.1,
    fun g h => congrArg Subtype.val (c.property.2 g h)⟩,
    Subtype.ext (funext (fun g => (c.val g).property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The Kummer cochain model of H¹(E[2]) is the usual continuous Galois H¹. -/
def hOneTwoEquivContinuous : HOneTwo (coboundary G A) ≃+ continuousHOne G (torsionTwo A) := by
  apply QuotientAddGroup.congr _ _ (torsionCocyclesEquiv G A)
  ext v
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩

end
end Fpt.Kummer
