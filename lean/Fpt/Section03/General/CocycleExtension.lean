import Fpt.Section03.General.JointImage

/-! The simultaneous Frobenius coordinates in Proposition 3.11.
Inflation–restriction and the lift from the fiber above a prescribed
linear-part automorphism are proved explicitly on cocycles. -/
namespace Fpt.JointImage
noncomputable section
variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]
  (ρ : G →* Γ)

/-- A crossed homomorphism for the action inflated along ρ. -/
def Crossed (c : G → V) : Prop := ∀ g h, c (g*h) = c g + ρ g • c h

def Principal (c : G → V) : Prop := ∃ a : V, ∀ g, c g = ρ g • a - a

/-- A cocycle vanishing on the kernel descends to the quotient. If H¹ of
that quotient vanishes, its class on the whole group is zero. -/
theorem principal_of_vanishes_on_kernel (surj : Function.Surjective ρ)
    (hOne : ∀ c : Γ → V, (∀ g h, c (g*h)=c g+g • c h) → ∃ a : V, ∀ g, c g=g • a-a)
    (c : G → V) (hc : Crossed ρ c) (vanish : ∀ h ∈ ρ.ker, c h=0) : Principal ρ c := by
  let sectionMap : Γ → G := fun g => (surj g).choose
  have sec (g : Γ) : ρ (sectionMap g)=g := (surj g).choose_spec
  have same {a b : G} (he : ρ a=ρ b) : c a=c b := by
    have hker : ρ (a*b⁻¹)=1 := by simp [he]
    have h : c (a*b⁻¹)=0 := vanish _ hker
    have h' := hc (a*b⁻¹) b
    simpa only [inv_mul_cancel_right,h,hker,one_smul,zero_add] using h'
  let f (g : Γ) := c (sectionMap g)
  have fmul (g h : Γ) : f (g*h)=f g+g • f h := by
    have eq : ρ (sectionMap (g*h))=ρ (sectionMap g*sectionMap h) := by simp [sec]
    exact (same eq).trans (by simpa only [sec] using hc (sectionMap g) (sectionMap h))
  obtain ⟨a,ha⟩ := hOne f fmul
  exact ⟨a,fun g => (same (sec (ρ g)).symm).trans (ha (ρ g))⟩

private theorem at_one {c : G → V} (hc : Crossed ρ c) : c 1=0 := by
  have h := hc 1 1
  simpa using h.symm

private theorem at_inverse {c : G → V} (hc : Crossed ρ c) (g : G) :
    ρ g • c g⁻¹ = -c g := by
  have h := hc g g⁻¹
  rw [mul_inv_cancel,at_one ρ hc] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private theorem at_conjugate {c : G → V} (hc : Crossed ρ c) (g h : G) (hh : h ∈ ρ.ker) :
    c (g*h*g⁻¹)=ρ g • c h := by
  have hr : ρ h=1 := hh
  rw [hc,hc g h,map_mul,hr,mul_one,at_inverse ρ hc]
  abel

private def joint (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b) : AddSubgroup (V×V) where
  carrier := {z | ∃ h ∈ ρ.ker, (a h,b h)=z}
  zero_mem' := ⟨1,ρ.ker.one_mem,Prod.ext (at_one ρ ha) (at_one ρ hb)⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    refine ⟨x*y,ρ.ker.mul_mem hx hy,?_⟩
    have e : ρ x=1 := hx
    simp [ha x y,hb x y,e]
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    have e : ρ x=1 := hx
    refine ⟨x⁻¹,ρ.ker.inv_mem hx,Prod.ext ?_ ?_⟩
    · change a x⁻¹ = -a x
      simpa only [e,one_smul] using at_inverse ρ ha x
    · change b x⁻¹ = -b x
      simpa only [e,one_smul] using at_inverse ρ hb x

/-- The global classes of a, b are independent precisely when the
three nonzero linear combinations over F₂ are nonprincipal. Given
the S₃ action, the restricted pair then realizes every coordinate. -/
theorem independent_kernel_surj (surj : Function.Surjective ρ) (full : FullAction Γ V)
    (two : ∀ x : V, (2:ℕ) • x=0)
    (hOne : ∀ c : Γ → V, (∀ g h, c (g*h)=c g+g • c h) → ∃ x : V, ∀ g, c g=g • x-x)
    (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (an : ¬Principal ρ a) (bn : ¬Principal ρ b) (ab : ¬Principal ρ (fun g => a g-b g)) :
    ∀ x y : V, ∃ h ∈ ρ.ker, a h=x ∧ b h=y := by
  let J := joint ρ a b ha hb
  have nonzero (f : G → V) (hf : Crossed ρ f) (hn : ¬Principal ρ f) : ∃ h ∈ ρ.ker, f h≠0 := by
    by_contra! h
    exact hn (principal_of_vanishes_on_kernel ρ surj hOne f hf h)
  obtain ⟨x,hx,hax⟩ := nonzero a ha an
  obtain ⟨y,hy,hby⟩ := nonzero b hb bn
  have hdiff : Crossed ρ (fun g => a g-b g) := by
    intro g h
    dsimp only
    rw [ha,hb,smul_sub]
    abel
  obtain ⟨z,hz,hz'⟩ := nonzero _ hdiff ab
  have stable (σ : Γ) (w : V×V) (hw : w∈J) : (σ • w.1,σ • w.2) ∈ J := by
    obtain ⟨g,rfl⟩ := surj σ
    obtain ⟨h,hh,rfl⟩ := hw
    refine ⟨g*h*g⁻¹,Subgroup.Normal.conj_mem inferInstance h hh g,?_⟩
    exact Prod.ext (at_conjugate ρ ha g h hh) (at_conjugate ρ hb g h hh)
  have jt : J=⊤ := full_of_independent full two J stable
    ⟨(a x,b x),⟨x,hx,rfl⟩,hax⟩ ⟨(a y,b y),⟨y,hy,rfl⟩,hby⟩ ⟨(a z,b z),⟨z,hz,rfl⟩,sub_ne_zero.mp hz'⟩
  intro u v
  obtain ⟨h,hh,he⟩ := (show (u,v)∈J from jt ▸ trivial)
  exact ⟨h,hh,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- A prescribed Galois automorphism can be lifted with any two
cocycle-coordinate values, in particular values representing zero and a
nonzero unramified class at a transposition. -/
theorem lift_coordinates (surj : Function.Surjective ρ) (a b : G → V)
    (ha : Crossed ρ a) (hb : Crossed ρ b)
    (kernelCoordinates : ∀ x y : V, ∃ h ∈ ρ.ker, a h=x ∧ b h=y)
    (σ : Γ) (x y : V) : ∃ g : G, ρ g=σ ∧ a g=x ∧ b g=y := by
  obtain ⟨g,rfl⟩ := surj σ
  obtain ⟨h,hh,ha',hb'⟩ := kernelCoordinates (x-a g) (y-b g)
  have e : ρ h=1 := hh
  refine ⟨h*g,by simp [e],?_,?_⟩
  · simp [ha h g,ha',e]
  · simp [hb h g,hb',e]

end
end Fpt.JointImage
