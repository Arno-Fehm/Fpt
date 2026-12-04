import Fpt.References.MilneCasselsTate.KummerObstruction
import Fpt.References.PoonenStoll.ContinuousHTwo

/-! Identification of the Kummer obstruction group with ordinary continuous
H² of the finite-level torsion module. -/
namespace Fpt.MilneCasselsTate
open Fpt.PoonenStoll.Connecting
noncomputable section

abbrev torsionModule (A : Type*) [AddCommGroup A] (m : ℕ) :=
  (nsmulAddMonoidHom (α := A) m).ker

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

instance (priority := low) torsionModuleAction (m : ℕ) : DistribMulAction G (torsionModule A m) where
  smul g x := ⟨g • x.val, by
    change m • (g • x.val) = 0
    rw [← smul_comm g m, show m • x.val = 0 from x.property, smul_zero]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul G A]

instance (priority := low) torsionModuleContinuousAction (m : ℕ) :
    ContinuousSMul G (torsionModule A m) where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd) :
    Continuous (fun z : G × torsionModule A m => z.1 • z.2.val)).subtype_mk _

variable (G A) (m : ℕ)
private def torsionTwoCocyclesEquiv :
    kernelTwo G (nsmulAddMonoidHom (α := A) m) ≃+ twoCocycles G (torsionModule A m) where
  toFun z := ⟨⟨fun s => ⟨z.val.val s, z.property s.1 s.2⟩,
    z.val.val.continuous.subtype_mk _⟩, fun g h t => Subtype.ext (z.val.property g h t)⟩
  invFun z := ⟨⟨⟨fun s => (z.val s).val, continuous_subtype_val.comp z.val.continuous⟩,
    fun g h t => congrArg Subtype.val (z.property g h t)⟩, fun g h => (z.val (g,h)).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable [DiscreteTopology A]

/-- Kernel-valued cochains give exactly the usual H²(G,A[m]): this
identification takes the Kummer defect to a cocycle with values in A[m]. -/
def torsionHTwoEquiv :
    torsionHTwo G A m ≃+ hTwo G (torsionModule A m) := by
  apply QuotientAddGroup.congr _ _ (torsionTwoCocyclesEquiv G A m)
  ext z
  constructor
  · rintro ⟨u, ⟨c,rfl⟩, rfl⟩
    let d : C(G,torsionModule A m) :=
      ⟨fun g => ⟨c.val g,c.property g⟩,c.val.continuous.subtype_mk _⟩
    exact ⟨d,rfl⟩
  · rintro ⟨c,rfl⟩
    let d : kernelOne G (nsmulAddMonoidHom (α := A) m) :=
      ⟨⟨fun g => (c g).val, continuous_subtype_val.comp c.continuous⟩,fun g => (c g).property⟩
    exact ⟨_,⟨d,rfl⟩,rfl⟩

end
end Fpt.MilneCasselsTate
