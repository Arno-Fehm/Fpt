import Fpt.Section03.General.LocalResidue
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! For an invariant valuation, the wild subgroup fixes the leading
term of every field element. In characteristic three this subgroup has
odd order: an involution would negate its own nonzero difference. -/

namespace Fpt.LocalRamification
noncomputable section
open IsLocalRing

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation L Γ) (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x)

include hv

def wild (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ x : L, x≠0 → v (σ x-x)<v x}
  one_mem' := by intro x hx; simpa [hx] using (zero_lt_iff.mpr ((map_ne_zero v).mpr hx))
  mul_mem' := by
    intro σ τ hσ hτ x hx
    have e : (σ*τ) x-x=σ (τ x-x)+(σ x-x) := by simp
    rw [e]
    exact (v.map_add ..).trans_lt (max_lt ((hv σ _).symm ▸ hτ x hx) (hσ x hx))
  inv_mem' := by
    intro σ hσ x hx
    have h := hσ (σ⁻¹ x) ((map_ne_zero σ⁻¹).mpr hx)
    have he : σ (σ⁻¹ x)=x := σ.apply_symm_apply x
    rw [he,hv] at h
    rwa [← neg_sub x (σ⁻¹ x),v.map_neg]

theorem wild_normal : (wild v hv).Normal where
  conj_mem σ hσ g := by
    intro x hx
    have he : (g*σ*g⁻¹) x-x=g (σ (g⁻¹ x)-g⁻¹ x) := by
      change g (σ (g⁻¹ x))-x=_
      rw [map_sub,show g (g⁻¹ x)=x from g.apply_symm_apply x]
    rw [he,hv,←hv g⁻¹ x]
    exact hσ _ ((map_ne_zero g⁻¹).mpr hx)

theorem wild_odd [CharP L 3] [Finite (L ≃ₐ[K] L)] : Odd (Nat.card (wild v hv)) := by
  by_contra ho
  have hd : 2∣Nat.card (wild v hv) := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
  obtain ⟨γ,hγ⟩ := exists_prime_orderOf_dvd_card' (G:=wild v hv) 2 hd
  have he : γ^2=1 := hγ ▸ pow_orderOf_eq_one γ
  have hγ' : γ.val^2=1 := congrArg Subtype.val he
  have hg : γ.val=1 := by
    ext x
    by_contra hn
    have hx : γ.val x-x≠0 := sub_ne_zero.mpr hn
    have h := γ.property _ hx
    have hpow : γ.val (γ.val x)=x := by
      change (γ.val^2) x=x
      rw [hγ']; rfl
    have e : γ.val (γ.val x-x)-(γ.val x-x)=γ.val x-x := by
      rw [map_sub,hpow]
      linear_combination (x-γ.val x)*(CharP.cast_eq_zero L 3)
    exact (ne_of_lt h) (congrArg v e)
  have ha : γ=1 := Subtype.ext hg
  simp [ha] at hγ

/-- The residue action of every isometry over the base field. -/
def integersAction (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x) : (L ≃ₐ[K] L) →* RingAut v.integer where
  toFun σ :=
    { toFun := fun x => ⟨σ x,by rw [Valuation.mem_integer_iff,hv]; exact x.property⟩
      invFun := fun x => ⟨σ⁻¹ x,by rw [Valuation.mem_integer_iff,hv]; exact x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_add' := fun x y => Subtype.ext (map_add σ ..)
      map_mul' := fun x y => Subtype.ext (map_mul σ ..) }
  map_one' := by ext x; rfl
  map_mul' := by intros; ext x; rfl

def residueAction (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x) : (L ≃ₐ[K] L) →* RingAut (ResidueField v.integer) :=
  (ResidueField.mapAut).comp (integersAction v hv)

theorem residueAction_apply (σ : (L ≃ₐ[K] L)) (x : v.integer) :
    residueAction v hv σ (residue v.integer x)=residue v.integer (integersAction v hv σ x) := rfl

abbrev inertia (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x) := (residueAction v hv).ker

/-- The quotient σ(x)/x as a unit of the valuation ring. -/
def ratio (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x) (σ : (L ≃ₐ[K] L)) (x : Lˣ) : v.integerˣ where
  val := ⟨σ x/x,by rw [Valuation.mem_integer_iff,map_div₀,hv,div_self ((map_ne_zero v).mpr x.ne_zero)]⟩
  inv := ⟨x/σ x,by rw [Valuation.mem_integer_iff,map_div₀,hv,div_self ((map_ne_zero v).mpr x.ne_zero)]⟩
  val_inv := Subtype.ext (by change σ (x:L)/x*((x:L)/σ x)=1; field_simp)
  inv_val := Subtype.ext (by change (x:L)/σ x*(σ x/x)=1; field_simp)

/-- The action on the leading term of a nonzero field element. -/
def angular (hv : ∀ (σ : (L ≃ₐ[K] L)) (x : L), v (σ x)=v x) (σ : (L ≃ₐ[K] L)) : Lˣ →* (ResidueField v.integer)ˣ :=
  (Units.map (residue v.integer).toMonoidHom).comp
    { toFun := ratio v hv σ
      map_one' := by apply Units.ext; apply Subtype.ext; change σ (1:L)/1=1; simp
      map_mul' := fun x y => by
        apply Units.ext; apply Subtype.ext
        change σ ((x:L)*y)/((x:L)*y)=σ x/x*(σ y/y)
        rw [map_mul]; ring }

theorem angular_eq_one_iff (σ : (L ≃ₐ[K] L)) (x : Lˣ) :
    angular v hv σ x=1 ↔ v (σ x-x)<v x := by
  rw [Units.ext_iff]
  change residue v.integer (ratio v hv σ x).val=1 ↔ _
  rw [←map_one (residue v.integer),←sub_eq_zero,←map_sub,
    IsLocalRing.residue_eq_zero_iff,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  change v (σ x/x-1)<1 ↔ _
  rw [show σ (x:L)/x-1=(σ x-x)/x by field_simp,map_div₀,div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr x.ne_zero))]

theorem angular_cocycle (σ τ : (L ≃ₐ[K] L)) (x : Lˣ) :
    angular v hv (σ*τ) x =
      Units.map (residueAction v hv σ).toMonoidHom (angular v hv τ x)*angular v hv σ x := by
  apply Units.ext
  change residue v.integer (ratio v hv (σ*τ) x).val=
    residueAction v hv σ (residue v.integer (ratio v hv τ x).val)*residue v.integer (ratio v hv σ x).val
  rw [residueAction_apply,←map_mul]
  apply congrArg
  apply Subtype.ext
  change σ (τ (x:L))/x=σ (τ (x:L)/x)*(σ x/x)
  rw [map_div₀]
  field_simp

/-- The tame inertia character at any chosen nonzero element. -/
def tameCharacter (x : Lˣ) : inertia v hv →* (ResidueField v.integer)ˣ where
  toFun σ := angular v hv σ.val x
  map_one' := by
    apply (angular_eq_one_iff ..).mpr
    simpa using (zero_lt_iff.mpr ((map_ne_zero v).mpr x.ne_zero))
  map_mul' σ τ := by
    change angular v hv (σ.val*τ.val) x=_
    rw [angular_cocycle,show residueAction v hv σ.val=1 from σ.property]
    apply mul_comm

theorem angular_integral_unit (σ : inertia v hv) (u : v.integerˣ) :
    angular v hv σ.val (Units.map v.integer.subtype.toMonoidHom u)=1 := by
  let x := Units.map v.integer.subtype.toMonoidHom u
  have e : (ratio v hv σ.val x).val*u.val=integersAction v hv σ.val u.val := by
    apply Subtype.ext
    change σ.val (x:L)/x*(x:L)=σ.val (x:L)
    field_simp
  have hu : residue v.integer u.val ≠ 0 := (u.isUnit.map (residue v.integer)).ne_zero
  apply Units.ext
  change residue v.integer (ratio v hv σ.val x).val=1
  apply mul_right_cancel₀ hu
  rw [one_mul,←map_mul,e,←residueAction_apply,show residueAction v hv σ.val=1 from σ.property]
  rfl

end
end Fpt.LocalRamification
