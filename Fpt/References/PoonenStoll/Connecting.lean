import Fpt.Section03.General.ContinuousKummer
import Mathlib.Topology.ContinuousMap.Algebra

/-! The continuous connecting map used in the homogeneous-space definition of the
Cassels–Tate pairing (Poonen–Stoll, §3.1). For a surjection from divisors of degree
zero to divisor classes, its value on a 1-cocycle is the differential of any
continuous cochain lifting it, taken modulo differentials of kernel-valued
cochains. We retain the kernel as a subgroup of the original coefficient module. -/

namespace Fpt.PoonenStoll.Connecting
noncomputable section
open Fpt.Kummer

variable {G D A : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D]
  [DistribMulAction G D] [ContinuousSMul G D]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]

/-- Inhomogeneous continuous 2-cocycles, with additive coefficients. -/
def twoCocycles (G D : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D] [DistribMulAction G D] :
    AddSubgroup C(G × G, D) where
  carrier := {u | ∀ g h t : G, u (g,h) + u (g*h,t) = g • u (h,t) + u (g,h*t)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    intro g h t
    simp only [ContinuousMap.add_apply, smul_add]
    rw [add_add_add_comm, hu, hv, add_add_add_comm]
  neg_mem' {u} hu := by
    intro g h t
    simpa only [ContinuousMap.neg_apply, smul_neg, ← neg_add] using congrArg Neg.neg (hu g h t)

/-- Differential of a continuous 1-cochain. Its cocycle equation is d² = 0. -/
def differential : C(G,D) →+ twoCocycles G D where
  toFun f := ⟨⟨fun (g,h) => f g + g • f h - f (g*h),
    (f.continuous.comp continuous_fst |>.add
      (continuous_fst.smul (f.continuous.comp continuous_snd))).sub
      (f.continuous.comp (continuous_fst.mul continuous_snd))⟩, by
    intro g h t
    change (f g + g • f h - f (g*h)) + (f (g*h) + (g*h) • f t - f (g*h*t)) = _
    change _ = g • (f h + h • f t - f (h*t)) + (f g + g • f (h*t) - f (g*(h*t)))
    rw [smul_sub, smul_add, mul_smul, mul_assoc]
    abel⟩
  map_zero' := by ext; simp
  map_add' f k := by
    ext ⟨g,h⟩
    change (f g + k g) + g • (f h + k h) - (f (g*h) + k (g*h)) =
      (f g + g • f h - f (g*h)) + (k g + g • k h - k (g*h))
    rw [smul_add]
    abel

variable (G) (π : D →+ A)

/-- Continuous 1-cochains with values in the kernel of π. -/
def kernelOne : AddSubgroup C(G,D) where
  carrier := {f | ∀ g, π (f g) = 0}
  zero_mem' := by simp
  add_mem' {f k} hf hk := by intro g; simp [hf g, hk g]
  neg_mem' {f} hf := by intro g; simp [hf g]

/-- Continuous 2-cocycles with values in the kernel of π. -/
def kernelTwo : AddSubgroup (twoCocycles G D) where
  carrier := {u | ∀ g h, π (u.val (g,h)) = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by intro g h; simp [hu g h, hv g h]
  neg_mem' {u} hu := by intro g h; simp [hu g h]

variable {G} (equivariance : ∀ (g : G) (x : D), π (g • x) = g • π x)

/-- The kernel-coefficient coboundary map. -/
def kernelDifferential : kernelOne G π →+ kernelTwo G π :=
  (differential.comp (kernelOne G π).subtype).codRestrict _ (by
    intro f g h
    change π (f.val g + g • f.val h - f.val (g*h)) = 0
    rw [map_sub, map_add, equivariance, f.property g, f.property h, f.property (g*h)]
    simp)

/-- Continuous H² with coefficients in the kernel. -/
abbrev kernelHTwo := (kernelTwo G π) ⧸ (kernelDifferential π equivariance).range

/-- The 2-cocycle calculated from one choice of lift of a 1-cocycle. -/
def liftDefect (z : cocycles G A) (f : C(G,D)) (hf : ∀ g, π (f g) = z.val g) :
    kernelTwo G π :=
  ⟨differential f, fun g h => by
    change π (f g + g • f h - f (g*h)) = 0
    rw [map_sub, map_add, equivariance, hf, hf, hf, z.property.2, sub_self]⟩

omit [ContinuousSMul G A] in
/-- The class of the connecting cocycle is independent of the chosen lift. -/
theorem class_independent (z : cocycles G A) (f k : C(G,D))
    (hf : ∀ g, π (f g) = z.val g) (hk : ∀ g, π (k g) = z.val g) :
    QuotientAddGroup.mk' (kernelDifferential π equivariance).range
        (liftDefect π equivariance z f hf) =
      QuotientAddGroup.mk' _ (liftDefect π equivariance z k hk) := by
  apply sub_eq_zero.mp
  rw [← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  let l : kernelOne G π :=
    ⟨f-k, fun g => by simp [hf g, hk g]⟩
  refine ⟨l, Subtype.ext ?_⟩
  exact map_sub differential f k

/-- A cocycle is also a continuous 1-cochain. -/
def asCochain (w : cocycles G D) : C(G,D) := ⟨w.val, w.property.1⟩

@[simp] theorem differential_asCochain (w : cocycles G D) :
    differential (asCochain w) = 0 := by
  apply Subtype.ext
  ext ⟨g,h⟩
  change w.val g + g • w.val h - w.val (g*h) = 0
  rw [w.property.2, sub_self]

variable [DiscreteTopology A] (onto : Function.Surjective π)

private def chosenLift (z : cocycles G A) : C(G,D) :=
  ⟨fun g => (onto (z.val g)).choose,
    (continuous_of_discreteTopology (f := fun a : A => (onto a).choose)).comp z.property.1⟩

omit [ContinuousMul G] [IsTopologicalAddGroup D] [DistribMulAction G D]
  [ContinuousSMul G D] [ContinuousSMul G A] in
private theorem chosenLift_spec (z : cocycles G A) (g : G) :
    π (chosenLift π onto z g) = z.val g := (onto (z.val g)).choose_spec

/-- The boundary of a 1-cocycle has a canonical cohomology class. -/
def connectingCocycles : cocycles G A →+ kernelHTwo π equivariance where
  toFun z := QuotientAddGroup.mk' _ (liftDefect π equivariance z _ (chosenLift_spec π onto z))
  map_zero' := by
    let h : ∀ g, π ((0 : C(G,D)) g) = (0 : cocycles G A).val g := fun g => π.map_zero
    refine (class_independent π equivariance 0 _ 0 _ h).trans ?_
    have hzero : liftDefect π equivariance 0 0 h = 0 := Subtype.ext differential.map_zero
    rw [hzero, map_zero]
  map_add' x y := by
    let f := chosenLift π onto x
    let k := chosenLift π onto y
    have h (g : G) : π ((f+k) g) = (x+y).val g := by
      change π (f g + k g) = x.val g + y.val g
      rw [map_add, chosenLift_spec, chosenLift_spec]
    refine (class_independent π equivariance (x+y) _ (f+k) _ h).trans ?_
    rw [← map_add]
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext (map_add differential f k))

omit [ContinuousSMul G A] in
/-- Compute the boundary using any specified continuous lift. -/
theorem connectingCocycles_eq (z : cocycles G A) (f : C(G,D))
    (hf : ∀ g, π (f g) = z.val g) :
    connectingCocycles π equivariance onto z =
      QuotientAddGroup.mk' _ (liftDefect π equivariance z f hf) :=
  class_independent π equivariance z _ f _ hf

omit [ContinuousSMul G A] in
/-- The connecting class vanishes precisely when the original cocycle lifts to
a continuous cocycle, as opposed to just a 1-cochain. -/
theorem connectingCocycles_eq_zero_iff (z : cocycles G A) :
    connectingCocycles π equivariance onto z = 0 ↔
      ∃ w : cocycles G D, ∀ g, π (w.val g) = z.val g := by
  constructor
  · intro h
    let f := chosenLift π onto z
    have hf := chosenLift_spec π onto z
    rw [connectingCocycles_eq π equivariance onto z f hf, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨k,hk⟩ := h
    have deq : differential k.val = differential f := congrArg Subtype.val hk
    have hz : differential (f-k.val) = 0 := by rw [map_sub, deq, sub_self]
    refine ⟨⟨fun g => (f-k.val) g, (f-k.val).continuous, ?_⟩, ?_⟩
    · intro g h
      have he := congrArg (fun u : twoCocycles G D => u.val (g,h)) hz
      exact (sub_eq_zero.mp he).symm
    · intro g
      change π (f g - k.val g) = z.val g
      rw [map_sub, k.property g, sub_zero, hf]
  · rintro ⟨w,hw⟩
    rw [connectingCocycles_eq π equivariance onto z (asCochain w) hw]
    have he : liftDefect π equivariance z (asCochain w) hw = 0 :=
      Subtype.ext (differential_asCochain w)
    rw [he, map_zero]

/-- The continuous connecting map H¹(G,A) → H²(G,ker π). Changing the
representative by a coboundary leaves the obstruction class unchanged. -/
def connecting : continuousHOne G A →+ kernelHTwo π equivariance :=
  QuotientAddGroup.lift _ (connectingCocycles π equivariance onto) (by
    rintro z ⟨P,rfl⟩
    obtain ⟨Q,hQ⟩ := onto P
    apply (connectingCocycles_eq_zero_iff π equivariance onto _).mpr
    refine ⟨coboundary G D Q, fun g => ?_⟩
    change π (g • Q - Q) = g • P - P
    rw [map_sub, equivariance, hQ])

/-- Exactness on representatives for the connecting map in continuous H¹. -/
theorem connecting_eq_zero_iff (z : cocycles G A) :
    connecting π equivariance onto (QuotientAddGroup.mk' _ z) = 0 ↔
      ∃ w : cocycles G D, ∀ g, π (w.val g) = z.val g :=
  connectingCocycles_eq_zero_iff π equivariance onto z

end
end Fpt.PoonenStoll.Connecting
