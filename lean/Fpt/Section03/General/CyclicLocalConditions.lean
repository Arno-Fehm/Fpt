import Fpt.Section03.General.FrobeniusCohomology
import Fpt.Section03.General.FiniteRestriction

/-! Cohomology classes which are trivial on the kernel of a cyclic quotient
are detected by their value on a lift of a generator. This gives the
upper bound on a common local condition for two good-reduction twists. -/
namespace Fpt.Kummer
noncomputable section
open QuotientAddGroup Fpt.JointImage.ThreePointAction
variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [DistribMulAction G V] [ContinuousSMul G V]

private def cocycleAt (g : G) : cocycles G V →+ V where
  toFun z := z.val g
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluating a continuous cocycle modulo coboundaries at one group element. -/
def evaluateClass (g : G) : continuousHOne G V →+ V ⧸ (difference (V:=V) g).range :=
  QuotientAddGroup.map _ _ (cocycleAt g) (by
    rintro z ⟨v,rfl⟩
    exact ⟨v,rfl⟩)

theorem evaluateClass_on_inertia (I : Subgroup G) (g : G)
    (det : ∀ w : cocycles G V, (∀ h : I, w.val h.val=0) → w.val g=0 → ∀ x, w.val x=0)
    (triv : ∀ h : I, ∀ v : V, h.val • v=v) :
    Function.Injective ((evaluateClass (V:=V) g).comp (restrictHOne (A:=V) I).ker.subtype) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro q hq
  obtain ⟨z,hz⟩ := mk'_surjective (coboundary G V).range q.val
  have hn : mk' (coboundary I V).range (restrictCocycle I z)=0 := by
    change restrictHOne I (mk' (coboundary G V).range z)=0
    rw [hz]
    exact q.property
  obtain ⟨u,hu⟩ := (eq_zero_iff _).mp hn
  have zero_on (h : I) : z.val h.val=0 := by
    have he := congrArg (fun w : cocycles I V => w.val h) hu
    change h.val • u-u=z.val h.val at he
    rw [triv,sub_self] at he
    exact he.symm
  have hc : mk' (difference (V:=V) g).range (z.val g)=0 := by
    change evaluateClass g (mk' (coboundary G V).range z)=0
    rw [hz]
    exact hq
  obtain ⟨v,hv⟩ := (eq_zero_iff _).mp hc
  let w := z-coboundary G V v
  have wg : w.val g=0 := sub_eq_zero.mpr hv.symm
  have wn (h : I) : w.val h.val=0 := by
    change z.val h.val-(h.val • v-v)=0
    rw [zero_on,triv,sub_self,sub_self]
  apply AddSubgroup.mem_bot.mpr
  apply Subtype.ext
  rw [←hz]
  apply (eq_zero_iff z).mpr
  exact ⟨v,Subtype.ext (funext fun x => (sub_eq_zero.mp (det w wn wg x)).symm)⟩

variable {D : Type*} [Group D] (ρ : G →* D) (g : G)

theorem evaluateClass_injective_on_kernel
    (gen : ∀ x : G, ∃ n : ℕ, ρ x=(ρ g)^n)
    (triv : ∀ h : ρ.ker, ∀ v : V, h.val • v=v) :
    Function.Injective ((evaluateClass (V:=V) g).comp (restrictHOne (A:=V) ρ.ker).ker.subtype) := by
  apply evaluateClass_on_inertia ρ.ker g _ triv
  intro w wn wg
  have wp (n : ℕ) : w.val (g^n)=0 := by
    induction n with
    | zero =>
      have he := w.property.2 1 1
      simpa using he
    | succ n ih => rw [pow_succ,w.property.2,ih,wg,smul_zero,add_zero]
  have allzero (x : G) : w.val x=0 := by
    obtain ⟨n,hn⟩ := gen x
    let j : ρ.ker := ⟨x*(g^n)⁻¹,by change ρ (x*(g^n)⁻¹)=1; simp [hn]⟩
    have he := w.property.2 j.val (g^n)
    rw [wn,wp,smul_zero,add_zero] at he
    simpa [j] using he
  exact allzero

theorem card_cyclic_local_kernel_le [Finite V]
    (gen : ∀ x : G, ∃ n : ℕ, ρ x=(ρ g)^n)
    (triv : ∀ h : ρ.ker, ∀ v : V, h.val • v=v) :
    Nat.card (restrictHOne (A:=V) ρ.ker).ker ≤ Nat.card (difference (V:=V) g).ker := by
  let d := difference (V:=V) g
  have eqc : Nat.card (V ⧸ d.range)=Nat.card d.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=d.range))
    rw [←AddSubgroup.index_eq_card,AddSubgroup.index_mul_card,AddSubgroup.card_ker_mul_card_range]
  exact (Nat.card_le_card_of_injective _ (evaluateClass_injective_on_kernel ρ g gen triv)).trans_eq eqc

end
end Fpt.Kummer
