import Fpt.References.PoonenStoll.BoundaryNaturality
import Fpt.References.PoonenStoll.KernelCoefficients

/-! Compatibility between restriction of a Picard obstruction and its image
in H² of functions modulo constants. On the coefficient groups this says
that a generator of a principal divisor pulls back to a generator of the
pulled-back divisor, up to a scalar. -/

namespace Fpt.PoonenStoll.Connecting.PresentationMap
noncomputable section

variable {G H D E A B U V : Type*}
  [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D]
  [DistribMulAction G D] [ContinuousSMul G D]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [DistribMulAction H E] [ContinuousSMul H E]
  [AddCommGroup A] [TopologicalSpace A] [DistribMulAction G A]
  [AddCommGroup B] [TopologicalSpace B] [DistribMulAction H B]
  [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U] [DistribMulAction G U]
  [ContinuousSMul G U]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction H V]
  [ContinuousSMul H V]

variable {π : D →+ A} {ρ : E →+ B} (m : PresentationMap G H π ρ)
  (eπ : ∀ (g : G) (d : D), π (g • d) = g • π d)
  (eρ : ∀ (h : H) (e : E), ρ (h • e) = h • ρ e)

/-- Restriction on the coefficient subgroups of principal divisors. -/
def onCoefficientKernel : π.ker →+ ρ.ker :=
  (m.divisors.comp π.ker.subtype).codRestrict _ (fun d => by
    change ρ (m.divisors d.val) = 0
    rw [m.commutes, AddMonoidHom.mem_ker.mp d.property, map_zero])

/-- The two ways of passing a global divisor obstruction to the local group
of function classes agree whenever the coefficient square commutes. -/
theorem mapKernelCoeffs_natural (f : π.ker →+ U) (hf : Continuous f)
    (ef : ∀ (g : G) (d : π.ker), f (kernelSmul π eπ g d) = g • f d)
    (k : ρ.ker →+ V) (hk : Continuous k)
    (ek : ∀ (h : H) (e : ρ.ker), k (kernelSmul ρ eρ h e) = h • k e)
    (res : U →+ V) (hres : Continuous res)
    (eres : ∀ (h : H) (u : U), res (m.group h • u) = h • res u)
    (square : ∀ d : π.ker, res (f d) = k (m.onCoefficientKernel d))
    (x : kernelHTwo π eπ) :
    mapHTwo (⟨m.group,m.group_continuous⟩ : H →ₜ* G) res hres eres
        (mapKernelCoeffs π eπ f hf ef x) =
      mapKernelCoeffs ρ eρ k hk ek (m.onKernelHTwo eπ eρ x) := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (kernelDifferential π eπ).range x
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact ContinuousMap.ext fun ⟨g,h⟩ =>
    square ⟨u.val.val (m.group g,m.group h), u.property (m.group g) (m.group h)⟩

end
end Fpt.PoonenStoll.Connecting.PresentationMap
