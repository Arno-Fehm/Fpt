import Fpt.Section03.General.FiniteFrobenius
import Fpt.Section03.General.FiniteTorsionAction
import Fpt.Section03.General.ThreePointAction
import Fpt.Section03.General.WildInertia

/-! Continuous H¹ of a finite-field absolute Galois group with a finite
discrete module is the group of Frobenius coinvariants. -/

namespace Fpt.ResidueGalois
noncomputable section
open Fpt.Kummer Fpt.JointImage Fpt.JointImage.ThreePointAction Filter Topology
variable (k : Type*) [Field k] [Fintype k]
variable (V : Type*) [AddCommGroup V] [Finite V] [TopologicalSpace V] [DiscreteTopology V]
  [DistribMulAction (SeparableClosure k ≃ₐ[k] SeparableClosure k) V]
  [ContinuousSMul (SeparableClosure k ≃ₐ[k] SeparableClosure k) V]

abbrev GaloisGroup (k : Type*) [Field k] := SeparableClosure k ≃ₐ[k] SeparableClosure k

theorem open_cocycle_affine_kernel {G A : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] (c : cocycles G A) :
    IsOpen ((affineAction c.val c.property.2).ker : Set G) := by
  let A := affineAction c.val c.property.2
  have eq : (A.ker : Set G)=⋂ x, (fun g : G => c.val g+g • x) ⁻¹' {x} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    change A g=1 ↔ ∀ x, c.val g+g • x=x
    exact ⟨fun e x => DFunLike.congr_fun e x,fun h => Equiv.ext h⟩
  change IsOpen (A.ker:Set G)
  rw [eq]
  apply isOpen_iInter_of_finite
  intro x
  exact (isOpen_discrete _).preimage (c.property.1.add (continuous_id.smul continuous_const))

private def evaluate : cocycles (GaloisGroup k) V →+ V where
  toFun c := c.val (frob k (SeparableClosure k))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evaluation_injective : Function.Injective (evaluate k V) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro c hc
  let F := frob k (SeparableClosure k)
  let A := affineAction c.val c.property.2
  have h0 : (A F) 0=0 := by
    change c.val F+F • (0:V)=0
    rw [smul_zero,add_zero]
    exact hc
  have fix (n : ℕ) : (A F ^ n) (0:V)=0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,h0]
  apply AddSubgroup.mem_bot.mpr (Subtype.ext (funext fun g => ?_))
  obtain ⟨n,hn⟩ := pow_in_quotient k A (open_cocycle_affine_kernel c) g
  have hz := (congrArg (fun t : Equiv.Perm V => t 0) hn).trans (fix n)
  change c.val g+g • (0:V)=0 at hz
  simpa using hz

private def translateFrob (u : V) : Equiv.Perm V where
  toFun x := u+frob k (SeparableClosure k) • x
  invFun y := (frob k (SeparableClosure k))⁻¹ • (y-u)
  left_inv x := by simp
  right_inv y := by simp

theorem continuous_on_cosets {G D A : Type*} [Group G] [Group D] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace A] (f : G →* D) (ho : IsOpen (f.ker : Set G))
    (h : D → A) : Continuous (fun g => h (f g)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have U : (fun y : G => y*g⁻¹) ⁻¹' (f.ker : Set G) ∈ 𝓝 g :=
    (ho.preimage (continuous_id.mul_const _)).mem_nhds (by change f (g*g⁻¹)=1; simp)
  apply (continuousAt_const (y:=h (f g))).congr_of_eventuallyEq
  filter_upwards [U] with y hy
  change f (y*g⁻¹)=1 at hy
  have he : f y=f g := mul_inv_eq_one.mp (by simpa using hy)
  exact congrArg h he

private theorem evaluation_surjective : Function.Surjective (evaluate k V) := by
  classical
  intro u
  let G := GaloisGroup k
  let F := frob k (SeparableClosure k)
  let δ := translateFrob k V u
  obtain ⟨A,hA,hd⟩ := exists_frob_hom k δ
  let h := MulAction.toPermHom G V
  have hh : IsOpen (h.ker : Set G) := by
    have he : h.ker=(finiteRepresentation G V).ker := by
      ext g
      change h g=1 ↔ finiteRepresentation G V g=1
      constructor
      · intro e
        apply Subtype.ext
        exact e
      · intro e
        exact congrArg (fun z : finiteActionImage G V => z.val) e
    rw [he]
    exact open_finiteRepresentation_kernel G V
  let γ := A.prod h
  have ho : IsOpen (γ.ker : Set G) := by
    have he : (γ.ker : Set G)=(A.ker : Set G)∩h.ker := by ext g; exact Prod.ext_iff
    rw [he]
    exact hA.inter hh
  have iteration (n : ℕ) (x : V) : (δ^n) x=(δ^n) 0+(F^n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' δ,pow_succ' F,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
      change u+F • ((δ^n) x)=u+F • ((δ^n) 0)+(F*F^n) • x
      rw [ih,smul_add,mul_smul,add_assoc]
  have act (g : G) (x : V) : A g x=A g 0+g • x := by
    obtain ⟨n,he⟩ := pow_in_quotient k γ ho g
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change A g=(A F)^n at h₁
    change h g=(h F)^n at h₂
    rw [hd] at h₁
    have eg : g • x=(F^n) • x := DFunLike.congr_fun (h₂.trans (map_pow h F n).symm) x
    rw [h₁,eg,iteration]
  let c : cocycles G V := ⟨fun g => A g 0,continuous_on_cosets A hA (fun τ => τ 0),
    fun g j => by
      change (A (g*j)) 0=A g 0+g • (A j 0)
      rw [map_mul,Equiv.Perm.mul_apply]
      exact act g (A j 0)⟩
  refine ⟨c,?_⟩
  change A F 0=u
  rw [hd]
  change u+F • (0:V)=u
  simp

/-- A continuous finite-module cocycle is uniquely specified by its arbitrary
value on arithmetic Frobenius. -/
def cocycleEvaluation : cocycles (GaloisGroup k) V ≃+ V :=
  AddEquiv.ofBijective _ ⟨evaluation_injective k V,evaluation_surjective k V⟩

/-- Under Frobenius evaluation the coboundaries become (F−1)V. -/
def hOneEquivCoinvariants : continuousHOne (GaloisGroup k) V ≃+
    V ⧸ (difference (V:=V) (frob k (SeparableClosure k))).range := by
  let e := cocycleEvaluation k V
  apply QuotientAddGroup.congr (coboundary (GaloisGroup k) V).range _ e
  ext v
  constructor
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,rfl⟩

/-- Finite Frobenius coinvariants have the same cardinal as Frobenius invariants. -/
theorem card_hOne : Nat.card (continuousHOne (GaloisGroup k) V) =
    Nat.card (difference (V:=V) (frob k (SeparableClosure k))).ker := by
  rw [Nat.card_congr (hOneEquivCoinvariants k V).toEquiv]
  let d := difference (V:=V) (frob k (SeparableClosure k))
  change Nat.card (V ⧸ d.range)=Nat.card d.ker
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=d.range))
  rw [←AddSubgroup.index_eq_card,AddSubgroup.index_mul_card,AddSubgroup.card_ker_mul_card_range]

/-- A point of a finite Galois module is rational as soon as Frobenius fixes it. -/
theorem fixed_of_frob (v : V) (hv : (frob k (SeparableClosure k)) • v=v) :
    ∀ g : GaloisGroup k, g • v=v := by
  let G := GaloisGroup k
  let F := frob k (SeparableClosure k)
  let ρ := finiteRepresentation G V
  have fixed (n : ℕ) : (ρ F)^n • v=v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_smul,ih]; exact hv
  intro g
  obtain ⟨n,hn⟩ := pow_in_quotient k ρ (open_finiteRepresentation_kernel G V) g
  change ρ g • v=v
  rw [hn]
  exact fixed n

end
end Fpt.ResidueGalois
