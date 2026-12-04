import Fpt.References.BrauerReciprocity.ScalarHThreeCyclic
import Fpt.References.BrauerReciprocity.ScalarHThreeDescent
import Fpt.References.BrauerReciprocity.ScalarHThreeDifference
import Fpt.References.BrauerReciprocity.ScalarHThreeRational
import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup

/-! # Degree-three descent across the profinite integers

The difference associated to Frobenius has kernel the original coefficient module
and uniquely divisible cokernel. This gives degree-three vanishing from geometric
degrees two and three, without a divisibility assumption on the coefficients. -/

open TauCeti TauCeti.ContCohomology ClassFormation

namespace Fpt.BrauerReciprocity

noncomputable section
universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal]
  (e : (G ⧸ N) ≃ₜ* Multiplicative ZHat)

private def sequenceCoordinates : DiscreteCoind G N M ≃+ periodicSequences M :=
  ((coindUntwistEquiv N).trans (LocallyConstant.congrLeftₗ ℤ e.toHomeomorph).toAddEquiv).trans
    zHatPeriodEquiv

private theorem sequenceCoordinates_apply (f : DiscreteCoind G N M) (i : ℕ) :
    (sequenceCoordinates N e f).val i =
      coindUntwist N f (e.symm ((Multiplicative.ofAdd (1 : ZHat)) ^ i)) := rfl

private def frobeniusDiff (s : G) : DiscreteCoind G N M →+ DiscreteCoind G N M :=
  (coindFrobenius N s).toAddMonoidHom - AddMonoidHom.id _

private theorem diff_smul (s g : G) (f : DiscreteCoind G N M) :
    frobeniusDiff N s (g • f) = g • frobeniusDiff N s f := by
  change coindFrobenius N s (g • f) - g • f = g • (coindFrobenius N s f - f)
  rw [map_smul, smul_sub]

private theorem coordinates_diff (s : G) (hs : e (QuotientGroup.mk s) =
    (Multiplicative.ofAdd (1 : ZHat))⁻¹) (f : DiscreteCoind G N M) :
    sequenceCoordinates N e (frobeniusDiff N s f) = periodDifference (sequenceCoordinates N e f) := by
  apply Subtype.ext
  funext i
  change (sequenceCoordinates N e (coindFrobenius N s f - f)).val i = _
  rw [map_sub]
  change (sequenceCoordinates N e (coindFrobenius N s f)).val i - (sequenceCoordinates N e f).val i =
    (sequenceCoordinates N e f).val (i + 1) - (sequenceCoordinates N e f).val i
  congr 1
  rw [sequenceCoordinates_apply, sequenceCoordinates_apply, coindUntwist_frobenius]
  congr 1
  apply e.injective
  simp [hs, pow_succ']

private theorem diff_ker (s : G) (hs : e (QuotientGroup.mk s) =
    (Multiplicative.ofAdd (1 : ZHat))⁻¹) :
    (frobeniusDiff (M := M) N s).ker = (DiscreteCoind.unit G N M).toAddMonoidHom.range := by
  ext f
  constructor
  · intro h
    have hzero := (coordinates_diff N e s hs f).symm.trans
      ((congrArg (sequenceCoordinates N e) (AddMonoidHom.mem_ker.mp h)).trans (map_zero _))
    let c := sequenceCoordinates N e f
    have step (i : ℕ) : c.val (i + 1) = c.val i :=
      sub_eq_zero.mp (congrArg (fun y : periodicSequences M ↦ y.val i) hzero)
    have hc (i : ℕ) : c.val i = c.val 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (step i).trans ih
    refine ⟨c.val 0, (sequenceCoordinates N e).injective (Subtype.ext (funext fun i ↦ ?_))⟩
    change (sequenceCoordinates N e (DiscreteCoind.unit G N M (c.val 0))).val i = c.val i
    rw [sequenceCoordinates_apply, coindUntwist_unit]
    exact (hc i).symm
  · rintro ⟨m, rfl⟩
    apply (sequenceCoordinates N e).injective
    rw [map_zero, coordinates_diff N e s hs]
    apply Subtype.ext
    funext i
    change (sequenceCoordinates N e (DiscreteCoind.unit G N M m)).val (i + 1) -
      (sequenceCoordinates N e (DiscreteCoind.unit G N M m)).val i = 0
    rw [sequenceCoordinates_apply, sequenceCoordinates_apply, coindUntwist_unit]
    exact sub_self _

private def cokernelCoordinates (s : G) (hs : e (QuotientGroup.mk s) =
    (Multiplicative.ofAdd (1 : ZHat))⁻¹) :
    (DiscreteCoind G N M ⧸ (frobeniusDiff N s).range) ≃+
      periodicSequences M ⧸ (periodDifference (A := M)).range :=
  QuotientAddGroup.congr _ _ (sequenceCoordinates N e) (by
    ext y
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨_, (coordinates_diff N e s hs f).symm⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨f, rfl⟩ := (sequenceCoordinates N e).surjective p
      exact ⟨_, ⟨f, rfl⟩, coordinates_diff N e s hs f⟩)

variable [TotallyDisconnectedSpace G]

include e
/-- For a closed normal subgroup with quotient the profinite integers, geometric
vanishing in degrees two and three implies arithmetic vanishing in degree three. -/
theorem hThree_of_procyclic_quotient (closed : IsClosed (N : Set G))
    [Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ N M))]
    [Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ N M))] :
    Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G M)) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd (1 : ZHat))⁻¹)
  have hs' : e (QuotientGroup.mk s) = (Multiplicative.ofAdd (1 : ZHat))⁻¹ := by simp [hs]
  let D := frobeniusDiff (M := M) N s
  let I := D.range
  have hinv (g : G) (x : DiscreteCoind G N M) (hx : x ∈ I) : g • x ∈ I := by
    obtain ⟨f, rfl⟩ := hx
    exact ⟨g • f, diff_smul N s g f⟩
  letI := I.quotientDistribMulAction hinv
  have : ContinuousAdd (DiscreteCoind G N M) := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (DiscreteCoind G N M ⧸ I) := I.quotientDistribMulAction_continuousSMul hinv
  let E := cokernelCoordinates (M := M) N e s hs'
  letI : Module ℚ (DiscreteCoind G N M ⧸ I) :=
    rationalModuleOfDivisibility fun d hd ↦ by
      have h := periodDifference_cokernel_uniquelyDivisible (A := M) d hd
      constructor
      · intro x y heq
        apply E.injective
        exact h.1 (by simpa only [map_nsmul] using congrArg E heq)
      · intro x
        obtain ⟨y, hy⟩ := h.2 (E x)
        exact ⟨E.symm y, E.injective (by simpa only [map_nsmul, AddEquiv.apply_symm_apply] using hy)⟩
  let U := (DiscreteCoind.unit G N M).toAddMonoidHom.range
  have hker : D.ker = U := diff_ker N e s hs'
  let d : CoindQuotient G N M →+ DiscreteCoind G N M := QuotientAddGroup.lift U D hker.ge
  have hd (f : DiscreteCoind G N M) : d (CoindQuotient.mk G N M f) = D f := rfl
  apply subsingleton_hThree_of_coinduced_resolution N closed M
    (DiscreteCoind G N M ⧸ I)
  exact {
    incl := d
    proj := QuotientAddGroup.mk' I
    incl_equivariant := fun g q ↦ by
      obtain ⟨f, rfl⟩ := CoindQuotient.mk_surjective q
      rw [← CoindQuotient.mk_smul, hd, hd]
      exact diff_smul N s g f
    proj_equivariant := fun _ _ ↦ rfl
    incl_injective := (injective_iff_map_eq_zero d).mpr (fun q h ↦ by
      obtain ⟨f, rfl⟩ := CoindQuotient.mk_surjective q
      apply CoindQuotient.mk_eq_zero_iff.mpr
      change f ∈ U
      rw [← hker]
      exact h)
    proj_surjective := QuotientAddGroup.mk'_surjective _
    exact := fun y ↦ by
      change QuotientAddGroup.mk y = (0 : DiscreteCoind G N M ⧸ I) ↔ _
      rw [QuotientAddGroup.eq_zero_iff]
      constructor
      · rintro ⟨f, rfl⟩
        exact ⟨CoindQuotient.mk G N M f, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨f, rfl⟩ := CoindQuotient.mk_surjective q
        exact ⟨f, rfl⟩ }

end
end Fpt.BrauerReciprocity
