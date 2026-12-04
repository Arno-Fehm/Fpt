import Fpt.Section03.General.ContinuousKummer
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic

/-! Finiteness of the restriction kernel in degree one. For a normal subgroup N
of finite index, a class in the kernel is represented by a cocycle vanishing
on N. Its values lie in the N-invariants, and it is killed by the index of N.
This is the descent of finiteness used after passing to a constant model. -/
namespace Fpt.Kummer
noncomputable section
open QuotientAddGroup

variable {G A : Type*} [Group G] [TopologicalSpace G] [AddCommGroup A]
  [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]

/-- The points defined over the fixed field of N. -/
def fixedBySubgroup (N : Subgroup G) (A : Type*) [AddCommGroup A] [DistribMulAction G A] :
    AddSubgroup A where
  carrier := {a | ∀ n : N, n.val • a = a}
  zero_mem' := fun _ => smul_zero _
  add_mem' hx hy n := by rw [smul_add,hx n,hy n]
  neg_mem' hx n := by rw [smul_neg,hx n]

/-- Restrict a continuous crossed homomorphism to a subgroup. -/
def restrictCocycle (N : Subgroup G) : cocycles G A →+ cocycles N A where
  toFun z := ⟨fun n => z.val n.val,z.property.1.comp continuous_subtype_val,fun g h => z.property.2 g.val h.val⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction on actual continuous H¹, induced by restricting the cocycles. -/
def restrictHOne (N : Subgroup G) : continuousHOne G A →+ continuousHOne N A :=
  QuotientAddGroup.map _ _ (restrictCocycle N) (by
    rintro z ⟨a,rfl⟩
    exact ⟨a,rfl⟩)

private abbrev vanishing (N : Subgroup G) := (restrictCocycle (A:=A) N).ker

omit [ContinuousSMul G A] in
private theorem vanishes {N : Subgroup G} (z : vanishing (A:=A) N) (n : N) :
    z.val.val n.val = 0 := congrFun (congrArg Subtype.val z.property) n

omit [ContinuousSMul G A] in
private theorem coset_value {N : Subgroup G} [N.Normal] (z : vanishing (A:=A) N)
    {g h : G} (he : QuotientGroup.mk' N g = QuotientGroup.mk' N h) : z.val.val g = z.val.val h := by
  let n : N := ⟨g⁻¹*h,QuotientGroup.eq.mp he⟩
  have hn : g*n.val = h := by simp [n]
  rw [← hn,z.val.property.2,vanishes z n,smul_zero,add_zero]

omit [ContinuousSMul G A] in
private theorem cocycle_value_fixed {N : Subgroup G} [N.Normal] (z : vanishing (A:=A) N) (g : G) :
    z.val.val g ∈ fixedBySubgroup N A := by
  intro n
  have he : QuotientGroup.mk' N (n.val*g) = QuotientGroup.mk' N g := by simp
  simpa only [z.val.property.2,vanishes z n,zero_add] using coset_value z he

private def reprCoset (N : Subgroup G) [N.Normal] (t : G ⧸ N) : G :=
  ((QuotientGroup.mk'_surjective N) t).choose

omit [TopologicalSpace G] in
private theorem reprCoset_spec (N : Subgroup G) [N.Normal] (t : G ⧸ N) :
    QuotientGroup.mk' N (reprCoset N t) = t := ((QuotientGroup.mk'_surjective N) t).choose_spec

private def descendValues (N : Subgroup G) [N.Normal] :
    vanishing (A:=A) N →+ ((G ⧸ N) → fixedBySubgroup N A) where
  toFun z t := ⟨z.val.val (reprCoset N t), cocycle_value_fixed z _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [ContinuousSMul G A] in
private theorem descendValues_injective (N : Subgroup G) [N.Normal] :
    Function.Injective (descendValues (A:=A) N) := by
  intro z z' he
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let t := QuotientGroup.mk' N g
  have h := congrArg Subtype.val (congrFun he t)
  exact (coset_value z (reprCoset_spec N t)).symm.trans (h.trans (coset_value z' (reprCoset_spec N t)))

private def classOfVanishing (N : Subgroup G) :
    vanishing (A:=A) N →+ (restrictHOne (A:=A) N).ker :=
  ((mk' (coboundary G A).range).comp (vanishing (A:=A) N).subtype).codRestrict _ (by
    intro z
    change mk' _ (restrictCocycle N z.val) = 0
    rw [z.property,map_zero])

private theorem classOfVanishing_surjective (N : Subgroup G) :
    Function.Surjective (classOfVanishing (A:=A) N) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := mk'_surjective _ x
  change mk' _ (restrictCocycle N z) = 0 at hx
  obtain ⟨a,ha⟩ := (eq_zero_iff _).mp hx
  let z' := z-coboundary G A a
  have hz' : z' ∈ vanishing (A:=A) N := by
    change restrictCocycle N (z-coboundary G A a) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ha.symm
  refine ⟨⟨z',hz'⟩,Subtype.ext ?_⟩
  change mk' _ (z-coboundary G A a) = mk' _ z
  have hb : mk' (coboundary G A).range (coboundary G A a) = 0 :=
    (eq_zero_iff _).mpr ⟨a,rfl⟩
  rw [map_sub,hb,sub_zero]

private theorem index_annihilates (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (z : vanishing (A:=A) N) :
    Fintype.card (G ⧸ N) • (classOfVanishing N z) = 0 := by
  classical
  let s := ∑ t : G ⧸ N, z.val.val (reprCoset N t)
  have hs (g : G) : Fintype.card (G ⧸ N) • z.val.val g + g • s = s := by
    have hh := Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk' N g))
      (fun t : G ⧸ N => z.val.val (reprCoset N t))
    have eqn (t : G ⧸ N) : z.val.val (reprCoset N ((QuotientGroup.mk' N g)*t)) =
        z.val.val g + g • z.val.val (reprCoset N t) := by
      rw [← z.val.property.2]
      apply coset_value z
      rw [reprCoset_spec,map_mul,reprCoset_spec]
    change ∑ t : G ⧸ N, z.val.val (reprCoset N ((QuotientGroup.mk' N g)*t)) = s at hh
    simpa only [eqn,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,← Finset.smul_sum,s] using hh
  apply Subtype.ext
  change Fintype.card (G ⧸ N) • mk' _ z.val = 0
  rw [← map_nsmul]
  apply (eq_zero_iff _).mpr
  refine ⟨-s,Subtype.ext <| funext fun g => ?_⟩
  change g • (-s)-(-s) = Fintype.card (G ⧸ N) • z.val.val g
  rw [smul_neg,sub_neg_eq_add]
  calc
    _ = s-g • s := by abel
    _ = _ := (eq_sub_of_add_eq (hs g)).symm

/-- Restriction to a finite-index normal subgroup kills a cohomology class
only if the index annihilates that class. -/
theorem index_nsmul_eq_zero_of_restrict (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (x : continuousHOne G A) (hx : restrictHOne N x=0) : N.index • x=0 := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  let y : (restrictHOne (A:=A) N).ker := ⟨x,hx⟩
  obtain ⟨z,hz⟩ := classOfVanishing_surjective N y
  have he := index_annihilates N z
  rw [hz] at he
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  exact congrArg Subtype.val he

/-- The continuous H¹ restriction kernel is finite if the subgroup is normal
of finite index and its invariant points form a finitely generated group. -/
theorem finite_restriction_kernel (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    [Module.Finite ℤ (fixedBySubgroup N A)] : Finite (restrictHOne (A:=A) N).ker := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  have : Module.Finite ℤ (vanishing (A:=A) N) :=
    Module.Finite.of_injective (descendValues (A:=A) N).toIntLinearMap (descendValues_injective N)
  have : Module.Finite ℤ (restrictHOne (A:=A) N).ker :=
    Module.Finite.of_surjective (classOfVanishing (A:=A) N).toIntLinearMap (classOfVanishing_surjective (A:=A) N)
  have : AddGroup.FG (restrictHOne (A:=A) N).ker := Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  obtain ⟨z,rfl⟩ := classOfVanishing_surjective N x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,Fintype.card_pos,index_annihilates N z⟩

/-- If restriction takes a group of locally trivial classes into a finite
group upstairs, the group downstairs is finite as well. -/
theorem finite_of_finite_restriction (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    [Module.Finite ℤ (fixedBySubgroup N A)] (S : AddSubgroup (continuousHOne G A))
    (S' : AddSubgroup (continuousHOne N A)) [Finite S']
    (compat : ∀ x ∈ S, restrictHOne N x ∈ S') : Finite S := by
  let f : S →+ S' := ((restrictHOne N).comp S.subtype).codRestrict S' (fun x => compat x x.property)
  have := finite_restriction_kernel (A:=A) N
  have : Finite f.ker := Finite.of_injective (fun x : f.ker =>
    (⟨x.val.val,congrArg Subtype.val x.property⟩ : (restrictHOne (A:=A) N).ker))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : (restrictHOne (A:=A) N).ker => y.val) h)))
  exact f.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩

end
end Fpt.Kummer
