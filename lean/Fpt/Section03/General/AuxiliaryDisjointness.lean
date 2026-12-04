import Fpt.Section03.General.AffineImage
import Fpt.Section03.General.GaloisDisjointness

/-! The auxiliary abelian extension splits from the two nonabelian
extensions because its inertia is trivial at both distinguished places,
whereas the two independent sign characters ramify separately. -/
namespace Fpt.JointImage
noncomputable section
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V] [Finite V]

def affineSign (E : ThreePointAction Γ V) : AffineGroup Γ (V×V) →* ℤˣ :=
  (Equiv.Perm.sign.comp E.galois.toMonoidHom).comp SemidirectProduct.rightHom

theorem abelian_affine_factors_sign (E : ThreePointAction Γ V) {D : Type*} [CommGroup D]
    (f : AffineGroup Γ (V×V) →* D) : ∃ u : ℤˣ →* D, f=u.comp (affineSign E) := by
  obtain ⟨g,_,hd⟩ := E.exists_cycle
  have pair : Function.Surjective (fun v : V×V => g • v-v) := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := hd a
    obtain ⟨y,hy⟩ := hd b
    exact ⟨(x,y),Prod.ext hx hy⟩
  let m := (f.comp SemidirectProduct.inr).comp E.galois.symm.toMonoidHom
  obtain ⟨u,hu⟩ := abelian_factors_sign m
  refine ⟨u,MonoidHom.ext (fun s => ?_)⟩
  have hz : f (SemidirectProduct.inl s.left)=1 := by
    simpa only [ofAdd_toAdd] using map_translations_eq_one f g pair s.left.toAdd
  have he := DFunLike.congr_fun hu (E.galois s.right)
  calc
    f s = f (SemidirectProduct.inl s.left * SemidirectProduct.inr s.right) :=
      congrArg f (SemidirectProduct.inl_left_mul_inr_right s).symm
    _ = f (SemidirectProduct.inr s.right) := by rw [map_mul,hz,one_mul]
    _ = (u.comp (affineSign E)) s := by simpa [m,affineSign] using he

/-- Simultaneous restriction from the compositum to both root-field
factors and a further abelian extension is onto. The two displayed inertia
elements implement the separated ramification of the sign fields. -/
theorem auxiliary_disjoint (E : ThreePointAction Γ V) {G U : Type*} [Group G] [CommGroup U]
    (r : G →* AffineGroup Γ (V×V)) (s : G →* SThree) (t : G →* U)
    (hrs : Function.Surjective (r.prod s)) (ht : Function.Surjective t)
    (τ₁ τ₂ : G) (t₁ : t τ₁=1) (t₂ : t τ₂=1)
    (r₁ : affineSign E (r τ₁) = -1) (s₁ : Equiv.Perm.sign (s τ₁)=1)
    (r₂ : affineSign E (r τ₂) = 1) (s₂ : Equiv.Perm.sign (s τ₂) = -1) :
    Function.Surjective ((r.prod s).prod t) := by
  let R := r.prod s
  let H := R.ker.map t
  let q := QuotientGroup.mk' H
  have ker : R.ker≤(q.comp t).ker := by
    intro g hg
    exact (QuotientGroup.eq_one_iff _).mpr ⟨g,hg,rfl⟩
  let v : {v : G →* (U ⧸ H) // R.ker≤v.ker} := ⟨q.comp t,ker⟩
  let f := R.liftOfSurjective hrs v
  have hf : f.comp R=q.comp t := R.liftOfRightInverse_comp _ _ v
  let l := MonoidHom.inl (AffineGroup Γ (V×V)) SThree
  let m := MonoidHom.inr (AffineGroup Γ (V×V)) SThree
  obtain ⟨a,ha⟩ := abelian_affine_factors_sign E (f.comp l)
  obtain ⟨b,hb⟩ := abelian_factors_sign (f.comp m)
  have factors (g : G) : q (t g)=a (affineSign E (r g))*b (Equiv.Perm.sign (s g)) := by
    have prod : l (r g)*m (s g)=R g := by ext <;> simp [l,m,R]
    calc
      q (t g) = f (R g) := (DFunLike.congr_fun hf g).symm
      _ = f (l (r g))*f (m (s g)) := by rw [←prod,map_mul]
      _ = _ := congrArg₂ (·*·) (DFunLike.congr_fun ha (r g)) (DFunLike.congr_fun hb (s g))
  have one_a : a (-1)=1 := by simpa only [t₁,r₁,s₁,map_one,mul_one] using (factors τ₁).symm
  have one_b : b (-1)=1 := by simpa only [t₂,r₂,s₂,map_one,one_mul] using (factors τ₂).symm
  have zero {w : ℤˣ →* (U ⧸ H)} (hw : w (-1)=1) (z : ℤˣ) : w z=1 := by
    rcases Int.units_eq_one_or z with rfl|rfl
    · exact map_one w
    · exact hw
  apply product_surjective_of_kernel R t hrs
  apply top_unique
  intro u _
  obtain ⟨g,rfl⟩ := ht u
  apply (QuotientGroup.eq_one_iff _).mp
  change q (t g)=1
  rw [factors,zero one_a,zero one_b,one_mul]

end
end Fpt.JointImage
