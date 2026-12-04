import Fpt.References.MilneLocalEuler.Shapiro
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Galois.Infinite

/-! An open subgroup of a Krull Galois group is topologically isomorphic
to the Galois group over its finite fixed field. Thus the continuous
characters appearing in Shapiro can be computed over that field. -/

namespace Fpt.MilneLocalEuler.Shapiro
noncomputable section
open scoped Topology

variable {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]

private theorem continuous_fixingEquiv (E : IntermediateField K S) :
    Continuous E.fixingSubgroupEquiv := by
  apply continuous_of_continuousAt_one E.fixingSubgroupEquiv.toMonoidHom (continuousAt_def.mpr ?_)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨D,hD,hN⟩ := hN
  let b := Module.finBasis E D
  let U (i : Fin (Module.finrank E D)) : Subgroup Gal(S/K) :=
    MulAction.stabilizer Gal(S/K) ((b i : D) : S)
  have ho : IsOpen (⋂ i, (U i : Set Gal(S/K))) :=
    isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  apply mem_nhds_iff.mpr
  refine ⟨Subtype.val ⁻¹' (⋂ i, (U i : Set Gal(S/K))), ?_, ho.preimage continuous_subtype_val,
    Set.mem_iInter.mpr (fun i => (U i).one_mem)⟩
  intro g hg
  apply hN
  have e : (E.fixingSubgroupEquiv g).toAlgHom.comp D.val = D.val := by
    apply AlgHom.toLinearMap_injective
    apply b.ext
    intro i
    exact Set.mem_iInter.mp hg i
  exact (IntermediateField.mem_fixingSubgroup_iff D _).mpr
    (fun x hx => DFunLike.congr_fun e ⟨x,hx⟩)

/-- The usual fixing-subgroup isomorphism preserves the Krull topologies. -/
def fixingGaloisEquiv (E : IntermediateField K S) :
    E.fixingSubgroup ≃ₜ* Gal(S/E) := by
  let e := E.fixingSubgroupEquiv
  have h : Continuous e := continuous_fixingEquiv E
  have : CompactSpace E.fixingSubgroup :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed E).isCompact
  exact { e with
    continuous_toFun := h
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousClosed h h.isClosedMap).continuous_invFun }

private def subgroupCongr {G : Type*} [Group G] [TopologicalSpace G]
    {H J : Subgroup G} (h : H = J) : H ≃ₜ* J := by
  subst J
  exact ContinuousMulEquiv.refl H

private theorem subgroupCongr_val {G : Type*} [Group G] [TopologicalSpace G]
    {H J : Subgroup G} (h : H = J) (g : H) : (subgroupCongr h g).val = g.val := by
  subst J
  rfl

private theorem fixedField_fixing (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K))) :
    (IntermediateField.fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField (⟨H,H.isClosed_of_isOpen ho⟩ : ClosedSubgroup Gal(S/K))

theorem finite_fixedField (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K))) :
    FiniteDimensional K (IntermediateField.fixedField H) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by rwa [fixedField_fixing H ho])

/-- The fixed field of an open subgroup realizes that subgroup as an
absolute Galois group when `S` is a separable closure. -/
def openSubgroupGaloisEquiv (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K))) :
    H ≃ₜ* Gal(S/IntermediateField.fixedField H) := by
  exact (subgroupCongr (fixedField_fixing H ho).symm).trans (fixingGaloisEquiv _)

@[simp] theorem openSubgroupGaloisEquiv_apply (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K)))
    (g : H) (t : S) : (openSubgroupGaloisEquiv H ho g) t = g.val t :=
  congrArg (fun σ : Gal(S/K) => σ t) (subgroupCongr_val (fixedField_fixing H ho).symm g)

/-- Transport a continuous character along a topological group isomorphism. -/
def characterCongr {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (e : G ≃ₜ* H) : Character G ≃+ Character H where
  toFun χ := Additive.ofMul (χ.toMul.comp (e.symm : H →ₜ* G))
  invFun ψ := Additive.ofMul (ψ.toMul.comp (e : G →ₜ* H))
  left_inv χ := by
    apply ContinuousMonoidHom.ext
    intro g
    exact congrArg χ.toMul (e.symm_apply_apply g)
  right_inv ψ := by
    apply ContinuousMonoidHom.ext
    intro h
    exact congrArg ψ.toMul (e.apply_symm_apply h)
  map_add' χ ψ := by apply ContinuousMonoidHom.ext; intro h; rfl

end
end Fpt.MilneLocalEuler.Shapiro
