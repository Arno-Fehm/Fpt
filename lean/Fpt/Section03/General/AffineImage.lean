import Fpt.Section03.General.ThreePointAction
import Mathlib.GroupTheory.SemidirectProduct

/-! The Galois group cut out by one or two cocycles is a subgroup of the
actual semidirect product of translations and linear permutations. -/
namespace Fpt.JointImage
noncomputable section
variable (Γ V : Type*) [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]

def multiplicativeAction : Γ →* MulAut (Multiplicative V) where
  toFun g := {
    toFun := fun x => Multiplicative.ofAdd (g • x.toAdd)
    invFun := fun x => Multiplicative.ofAdd (g⁻¹ • x.toAdd)
    left_inv := by intro x; simp
    right_inv := by intro x; simp
    map_mul' := by intro x y; change g • (x.toAdd+y.toAdd) = g • x.toAdd+g • y.toAdd; exact smul_add .. }
  map_one' := by ext x; apply Multiplicative.toAdd.injective; exact one_smul Γ x.toAdd
  map_mul' := by intro g h; ext x; apply Multiplicative.toAdd.injective; exact mul_smul g h _

abbrev AffineGroup := Multiplicative V ⋊[multiplicativeAction Γ V] Γ

variable {Γ V} {G : Type*} [Group G] (ρ : G →* Γ)

def affineHom (c : G → V) (hc : Crossed ρ c) : G →* AffineGroup Γ V where
  toFun g := ⟨Multiplicative.ofAdd (c g),ρ g⟩
  map_one' := by
    have hz : c 1=0 := by have h := hc 1 1; simpa using h.symm
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd hz) (map_one _)
  map_mul' g h := SemidirectProduct.ext (congrArg Multiplicative.ofAdd (hc g h)) (map_mul _ _ _)

def jointAffineHom (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b) :
    G →* AffineGroup Γ (V×V) :=
  affineHom ρ (fun g => (a g,b g)) (fun g h => Prod.ext (ha g h) (hb g h))

/-- The actual joint cocycle homomorphism surjects onto
`(V × V) ⋊ Γ`; combined with the Krull correspondence its image is the
Galois group of the extension defined by the two classes. -/
theorem jointAffineHom_surjective (E : ThreePointAction Γ V) (hr : Function.Surjective ρ)
    (two : ∀ x : V, (2:ℕ) • x=0) (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (an : ¬Principal ρ a) (bn : ¬Principal ρ b) (ab : ¬Principal ρ fun g => a g-b g) :
    Function.Surjective (jointAffineHom ρ a b ha hb) := by
  rintro ⟨⟨x,y⟩,σ⟩
  obtain ⟨g,hg,ag,bg⟩ := lift_coordinates ρ hr a b ha hb
    (independent_kernel_surj ρ hr E.full two (E.hOne two) a b ha hb an bn ab) σ x y
  exact ⟨g,SemidirectProduct.ext (congrArg Multiplicative.ofAdd (Prod.ext ag bg)) hg⟩

section Abelian
variable {D : Type*} [CommGroup D]

/-- A surjective difference `g−1` kills all translations in any abelian
quotient, by the semidirect product's conjugation identity. -/
theorem map_translations_eq_one (f : AffineGroup Γ V →* D) (g : Γ)
    (hs : Function.Surjective (fun x : V => g • x-x)) (a : V) :
    f (SemidirectProduct.inl (Multiplicative.ofAdd a))=1 := by
  obtain ⟨w,rfl⟩ := hs a
  have he := congrArg f (SemidirectProduct.inl_aut (φ := multiplicativeAction Γ V) g (Multiplicative.ofAdd w))
  have same : f (SemidirectProduct.inl (Multiplicative.ofAdd (g • w))) =
      f (SemidirectProduct.inl (Multiplicative.ofAdd w)) := by
    have rhs : f (SemidirectProduct.inr g * SemidirectProduct.inl (Multiplicative.ofAdd w) *
        SemidirectProduct.inr g⁻¹) = f (SemidirectProduct.inl (Multiplicative.ofAdd w)) := by
      rw [map_mul,map_mul,map_inv,map_inv]
      exact mul_inv_cancel_comm _ _
    simpa only [multiplicativeAction,MonoidHom.coe_mk,OneHom.coe_mk,MulEquiv.coe_mk,
      Equiv.coe_fn_mk,toAdd_ofAdd] using he.trans rhs
  dsimp only
  rw [ofAdd_sub,map_div,map_div,same,div_self']

/-- The sole quadratic character of the Galois group of two
independent cocycles is the sign on the root permutation field. -/
theorem unique_affine_sign (E : ThreePointAction Γ V) [Finite V]
    (f : AffineGroup Γ (V×V) →* ℤˣ) (surj : Function.Surjective f) :
    f=(Equiv.Perm.sign.comp E.galois.toMonoidHom).comp SemidirectProduct.rightHom := by
  obtain ⟨g,_,hd⟩ := E.exists_cycle
  have pair : Function.Surjective (fun v : V×V => g • v-v) := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := hd a
    obtain ⟨y,hy⟩ := hd b
    exact ⟨(x,y),Prod.ext hx hy⟩
  have decomp (s : AffineGroup Γ (V×V)) : f s=f (SemidirectProduct.inr s.right) := by
    calc
      f s = f (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right) :=
        congrArg f (SemidirectProduct.inl_left_mul_inr_right s).symm
      _ = f (SemidirectProduct.inr s.right) := by
        have hz : f (SemidirectProduct.inl s.left)=1 := by
          simpa only [ofAdd_toAdd] using map_translations_eq_one f g pair s.left.toAdd
        rw [map_mul,hz,one_mul]
  let r := (f.comp SemidirectProduct.inr).comp E.galois.symm.toMonoidHom
  have hs : Function.Surjective r := by
    intro z
    obtain ⟨s,hs⟩ := surj z
    exact ⟨E.galois s.right,by simpa [r] using (decomp s).symm.trans hs⟩
  have eq := Equiv.Perm.eq_sign_of_surjective_hom hs
  apply MonoidHom.ext
  intro s
  have he := DFunLike.congr_fun eq (E.galois s.right)
  simpa [r,←decomp] using he

end Abelian
end
end Fpt.JointImage
