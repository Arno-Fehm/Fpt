import Fpt.References.MilneConstant.SupersingularTate
import Fpt.References.MilneConstant.FrobeniusFactor

/-! Frobenius-equivariant Tate maps from a Jacobian to the constant curve.
Only the factor on which `F²=(-3)^h` contributes. A finite list of maps to
and from the constant curve which gives the identity up to isogeny on this
factor suffices for rational Tate realization. -/
namespace Fpt.MilneConstant.Supersingular
open Fpt.CharThree AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] [IsSepClosed K]
variable {J : Type*} [AddCommGroup J]
local notation "R" => ℤ_[2]
local notation "T" => tateModule 2

/-- A nonzero integer multiple belonging to a two-adic submodule may be
replaced by a power of two. -/
theorem clear_integer {M : Type*} [AddCommGroup M] [Module R M]
    (S : Submodule R M) (x : M) (d : ℕ) (hd : d≠0) (hx : (d:R) • x ∈ S) :
    ∃ r : ℕ, (2:ℤ)^r • x ∈ S := by
  have hn : (d:R)≠0 := Nat.cast_ne_zero.mpr hd
  let a := PadicInt.unitCoeff hn
  have mult : (d:R)=(a:R) * (2:R)^(d:R).valuation := PadicInt.unitCoeff_spec hn
  have hg := S.smul_mem (↑a⁻¹ : R) hx
  rw [mult, mul_smul, ← mul_smul, Units.inv_mul, one_smul] at hg
  refine ⟨(d:R).valuation,?_⟩
  have cast : (((2:ℤ)^(d:R).valuation : ℤ) : R)=(2:R)^(d:R).valuation := by push_cast; rfl
  rwa [← Int.cast_smul_eq_zsmul R,cast]

private theorem precompose_mem (a : J →+ E K) (H : AddSubgroup (J →+ E K))
    (i : Kˣ) (hi : (i:K)^2 = -1)
    (closed : ∀ g ∈ coordinateRingOfEndomorphisms i hi, g.comp a ∈ H)
    (u : T (E K) →ₗ[R] T (E K)) :
    u.comp (tateModule.map a) ∈ Submodule.span R (tateModule.map (ℓ:=2) '' (H : Set (J →+ E K))) := by
  let S := Submodule.span R (tateModule.map (ℓ:=2) '' (H : Set (J →+ E K)))
  let pre : (T (E K) →ₗ[R] T (E K)) →ₗ[R] (T J →ₗ[R] T (E K)) :=
    { toFun := fun f => f.comp (tateModule.map a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have all : Submodule.span R (tateModule.map (ℓ:=2) ''
      (coordinateRingOfEndomorphisms i hi : Set (AddMonoid.End (E K)))) ≤ S.comap pre := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact Submodule.subset_span ⟨g.comp a,closed g hg,rfl⟩
  rw [tate_endomorphism_span i hi] at all
  exact all (Submodule.mem_top : u ∈ ⊤)

/-- A rational splitting of the matching Frobenius factor through powers of
the constant curve proves the Tate spanning condition. No restriction is
needed on any other Frobenius factor or on the degree of the isogeny. -/
theorem span_of_factor_maps {ι : Type*} [Fintype ι] (j : J →+ J) (h : ℕ)
    (a : ι → J →+ E K) (b : ι → E K →+ J) (d : ℕ) (hd : d≠0)
    (split : ∀ t : T J, (d:R) • t - ∑ l, tateModule.map (b l) (tateModule.map (a l) t) ∈
      LinearMap.range (frobeniusDifference j h))
    (i : Kˣ) (hi : (i:K)^2 = -1) (H : AddSubgroup (J →+ E K))
    (closed : ∀ l g, g ∈ coordinateRingOfEndomorphisms i hi → g.comp (a l) ∈ H)
    (f : T J →ₗ[R] T (E K))
    (equiv : ∀ t, f (tateModule.map j t) = tateModule.map (constantFrobenius (K:=K)^h) (f t)) :
    ∃ r : ℕ, (2:ℤ)^r • f ∈ Submodule.span R (tateModule.map (ℓ:=2) '' (H : Set (J →+ E K))) := by
  apply clear_integer _ _ d hd
  let summand (l : ι) := (f.comp (tateModule.map (b l))).comp (tateModule.map (a l))
  have eq : (d:R) • f = ∑ l, summand l := by
    apply LinearMap.ext
    intro t
    have ht : f ((d:R) • t - ∑ l, tateModule.map (b l) (tateModule.map (a l) t))=0 :=
      range_frobeniusDifference_le_ker j h f equiv (split t)
    rw [map_sub,map_smul,map_sum,sub_eq_zero] at ht
    simpa only [LinearMap.smul_apply, LinearMap.sum_apply, summand, LinearMap.comp_apply] using ht
  rw [eq]
  exact Submodule.sum_mem _ (fun l _ => precompose_mem (a l) H i hi (closed l) _)

end
end Fpt.MilneConstant.Supersingular
