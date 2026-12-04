import Fpt.References.PoonenStoll.ContinuousHTwo

/-! Pushing the Picard obstruction forward along a continuous equivariant
homomorphism from principal divisors to function classes. -/

namespace Fpt.PoonenStoll.Connecting
noncomputable section

variable {G D A E : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D]
  [DistribMulAction G D] [ContinuousSMul G D]
  [AddCommGroup A] [DistribMulAction G A]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [DistribMulAction G E] [ContinuousSMul G E]

variable (π : D →+ A) (eπ : ∀ (g : G) (d : D), π (g • d) = g • π d)

/-- Action restricted to the kernel, with values still expressed in the
original coefficient module. -/
def kernelSmul (g : G) (d : π.ker) : π.ker :=
  ⟨g • d.val, by rw [AddMonoidHom.mem_ker, eπ, AddMonoidHom.mem_ker.mp d.property, smul_zero]⟩

variable (f : π.ker →+ E) (hf : Continuous f)
  (ef : ∀ (g : G) (d : π.ker), f (kernelSmul π eπ g d) = g • f d)

private def kernelPair (u : kernelTwo G π) (s : G × G) : π.ker :=
  ⟨u.val.val s, u.property s.1 s.2⟩

private def kernelPoint (u : kernelOne G π) (g : G) : π.ker :=
  ⟨u.val g, u.property g⟩

/-- Apply a coefficient homomorphism to a kernel-valued continuous 2-cocycle. -/
def mapKernelCocycles : kernelTwo G π →+ twoCocycles G E where
  toFun u := ⟨⟨fun s => f (kernelPair π u s),
    hf.comp (u.val.val.continuous.subtype_mk fun s => u.property s.1 s.2)⟩, by
    intro g h t
    change f (kernelPair π u (g,h)) + f (kernelPair π u (g*h,t)) =
      g • f (kernelPair π u (h,t)) + f (kernelPair π u (g,h*t))
    rw [← map_add, ← ef, ← map_add]
    exact congrArg f (Subtype.ext (u.val.property g h t))⟩
  map_zero' := by
    apply Subtype.ext
    exact ContinuousMap.ext fun _ => f.map_zero
  map_add' u v := by
    apply Subtype.ext
    exact ContinuousMap.ext fun s => f.map_add (kernelPair π u s) (kernelPair π v s)

/-- A coefficient homomorphism out of the kernel induces a homomorphism
from the Picard obstruction group to ordinary H² with those coefficients. -/
def mapKernelCoeffs : kernelHTwo π eπ →+ hTwo G E :=
  QuotientAddGroup.map _ _ (mapKernelCocycles π eπ f hf ef) (by
    rintro u ⟨k,rfl⟩
    let c : C(G,E) := ⟨fun g => f (kernelPoint π k g),
      hf.comp (k.val.continuous.subtype_mk fun g => k.property g)⟩
    refine ⟨c, Subtype.ext (ContinuousMap.ext fun ⟨g,h⟩ => ?_)⟩
    change f (kernelPoint π k g) + g • f (kernelPoint π k h) - f (kernelPoint π k (g*h)) =
      f (kernelPair π (kernelDifferential π eπ k) (g,h))
    rw [← ef, ← f.map_add, ← f.map_sub]
    rfl)

@[simp] theorem mapKernelCoeffs_mk (u : kernelTwo G π) :
    mapKernelCoeffs π eπ f hf ef (QuotientAddGroup.mk' _ u) =
      QuotientAddGroup.mk' _ (mapKernelCocycles π eπ f hf ef u) := rfl

end
end Fpt.PoonenStoll.Connecting
