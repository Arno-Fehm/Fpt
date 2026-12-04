import Fpt.Section03.General.LocalExtensions
import Fpt.Section03.General.RamificationGroups

/-! A finite Galois group of a local field of characteristic three which
has no nontrivial odd-order normal subgroup and no nontrivial cyclic normal
subgroup is abelian. This excludes the affine images A₄ and S₄. -/

namespace Fpt.LocalRamification
noncomputable section
open IsLocalRing CompletedPlace

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation L Γ) (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x)

private theorem tame_kernel_wild [IsDiscreteValuationRing v.integer] {π : v.integer} (hp : Irreducible π)
    (σ : inertia v hv) (ht : angular v hv σ.val (Units.mk0 (π:L) (by simpa using hp.ne_zero))=1) :
    σ.val∈wild v hv := by
  intro x hx
  let xp := Units.mk0 x hx
  let p := Units.mk0 (π:L) (by simpa using hp.ne_zero)
  obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp hx
  let iu := Units.map v.integer.subtype.toMonoidHom u
  have hdecomp : xp=iu*p^n := by
    apply Units.ext
    simpa [xp,iu,p,Units.smul_def,Algebra.smul_def,Algebra.algebraMap_ofSubring] using he
  apply (angular_eq_one_iff v hv σ.val xp).mp
  rw [hdecomp,map_mul,map_zpow,show angular v hv σ.val iu=1 from angular_integral_unit v hv σ u,
    show angular v hv σ.val p=1 from ht,one_zpow,one_mul]

private theorem cyclic_endomorphisms {A : Type*} [Group A] [IsCyclic A] (f g : A→*A) (x : A) :
    f (g x)=g (f x) := by
  obtain ⟨t,gen⟩ := IsCyclic.exists_generator (α:=A)
  obtain ⟨i,hi⟩ := gen (f t)
  obtain ⟨j,hj⟩ := gen (g t)
  obtain ⟨n,rfl⟩ := gen x
  simp only [map_zpow,←hi,←hj]
  congr 1
  rw [← zpow_mul,← zpow_mul,mul_comm i j]

private theorem residue_aut_comm {F : Type*} [Field F] [Finite F] (f g : RingAut F) : f*g=g*f := by
  ext x
  by_cases hx : x=0
  · simp [hx]
  · have he := cyclic_endomorphisms (Units.map f.toMonoidHom) (Units.map g.toMonoidHom) (Units.mk0 x hx)
    exact congrArg Units.val he

include hv in
theorem galois_obstruction [Finite (L ≃ₐ[K] L)] [CharP L 3] [IsDiscreteValuationRing v.integer]
    [Finite (ResidueField v.integer)] (hodd : ∀ N : Subgroup (L ≃ₐ[K] L), N.Normal → Odd (Nat.card N) → N=⊥)
    (hcyc : ∀ N : Subgroup (L ≃ₐ[K] L), N.Normal → IsCyclic N → N=⊥) : ∀ g h : (L ≃ₐ[K] L), g*h=h*g := by
  have hw := hodd _ (wild_normal v hv) (wild_odd v hv)
  obtain ⟨π,hp⟩ := IsDiscreteValuationRing.exists_irreducible v.integer
  let p := Units.mk0 (π:L) (by simpa using hp.ne_zero)
  let ψ := tameCharacter v hv p
  have hker : ψ.ker=⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    have hm := tame_kernel_wild v hv hp σ hσ
    rw [hw,Subgroup.mem_bot] at hm
    exact Subgroup.mem_bot.mpr (Subtype.ext hm)
  have ht := isCyclic_of_injective ψ ((MonoidHom.ker_eq_bot_iff ψ).mp hker)
  have hi := hcyc (inertia v hv) inferInstance ht
  have hinj : Function.Injective (residueAction v hv) := (MonoidHom.ker_eq_bot_iff _).mp hi
  intro g h
  apply hinj
  rw [map_mul,map_mul,residue_aut_comm]

end
end Fpt.LocalRamification

namespace Fpt.CompletedPlace
noncomputable section
variable {k : Type} [Field k] [Finite k] [CharP k 3]

theorem local_galois_obstruction (ν : FinitePlace k) (L : Type*) [Field L]
    [Algebra (FieldAt (some ν : Place k)) L] [FiniteDimensional (FieldAt (some ν : Place k)) L]
    (hodd : ∀ N : Subgroup (L ≃ₐ[FieldAt (some ν : Place k)] L), N.Normal → Odd (Nat.card N) → N=⊥)
    (hcyc : ∀ N : Subgroup (L ≃ₐ[FieldAt (some ν : Place k)] L), N.Normal → IsCyclic N → N=⊥) :
    ∀ g h : L ≃ₐ[FieldAt (some ν : Place k)] L, g*h=h*g := by
  let K := FieldAt (some ν : Place k)
  let : CharP K 3 := ((inclusion (some ν : Place k)).charP_iff_charP 3).mp inferInstance
  let : CharP L 3 := ((algebraMap K L).charP_iff_charP 3).mp inferInstance
  obtain ⟨w,hr,hfin,hval⟩ := finite_extension_valuation ν L
  exact LocalRamification.galois_obstruction w hval hodd hcyc

end
end Fpt.CompletedPlace
