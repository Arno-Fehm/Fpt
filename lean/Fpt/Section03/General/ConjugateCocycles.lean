import Fpt.Section03.General.AffineImage

/-! A conjugate Frobenius representative gives identical conclusions
for the cohomology classes. On a cyclic finite quotient, its one
evaluation detects whether the restricted cocycle is principal. -/
namespace Fpt.JointImage
noncomputable section
open ThreePointAction

variable {G Γ V : Type*} [Group G] [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]

theorem conjugate_difference (h g : Γ) (x : V) :
    h • (difference g x)=difference (h*g*h⁻¹) (h • x) := by
  change h • (g • x-x)=(h*g*h⁻¹) • (h • x)-h • x
  simp [smul_sub,mul_smul]

theorem conjugate_smul_mem (h g : Γ) (x : V) :
    h • x∈(difference (V:=V) (h*g*h⁻¹)).range ↔ x∈(difference g).range := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨h⁻¹ • v,?_⟩
    apply (MulAction.injective h)
    change h • (difference g (h⁻¹ • v))=h • x
    rw [conjugate_difference,smul_inv_smul,hv]
  · rintro ⟨v,rfl⟩
    exact ⟨h • v,(conjugate_difference h g v).symm⟩

theorem conjugate_coinvariants (h g : Γ) :
    Nat.card (V ⧸ (difference (V:=V) (h*g*h⁻¹)).range)=Nat.card (V ⧸ (difference g).range) := by
  let f := DistribMulAction.toAddEquiv V h
  have eq : (difference (V:=V) g).range.map f.toAddMonoidHom=(difference (h*g*h⁻¹)).range := by
    ext y
    obtain ⟨x,rfl⟩ := f.surjective y
    change (∃ v, v∈(difference g).range ∧ f v=f x) ↔ _
    rw [show f x=h • x from rfl,conjugate_smul_mem]
    exact ⟨fun ⟨v,hv,eq⟩ => f.injective eq ▸ hv,fun hv => ⟨x,hv,rfl⟩⟩
  exact (Nat.card_congr (QuotientAddGroup.congr _ _ f eq).toEquiv).symm

theorem conjugate_cocycle_mem (ρ : G →* Γ) (c : G → V) (hc : Crossed ρ c) (h g : G) :
    c (h*g*h⁻¹)∈(difference (ρ (h*g*h⁻¹))).range ↔ c g∈(difference (ρ g)).range := by
  let q := h*g*h⁻¹
  have comm : q*h=h*g := by simp [q]
  have val := hc q h
  rw [comm,hc h g] at val
  have expr : c q=ρ h • c g-difference (ρ q) (c h) := by
    change c q=ρ h • c g-(ρ q • c h-c h)
    calc
      c q = (c h+ρ h • c g)-ρ q • c h := eq_sub_of_add_eq val.symm
      _ = _ := by abel
  change c q∈_ ↔ _
  let R := (difference (V:=V) (ρ q)).range
  have off : difference (ρ q) (c h)∈R := ⟨c h,rfl⟩
  have shift (x : V) : x-difference (ρ q) (c h)∈R ↔ x∈R :=
    ⟨fun hx => by simpa only [sub_add_cancel] using R.add_mem hx off,fun hx => R.sub_mem hx off⟩
  change c q∈R ↔ _
  rw [expr,shift]
  simpa only [R,q,map_mul,map_inv] using conjugate_smul_mem (ρ h) (ρ g) (c g)

/-- Any two cocycles on a cyclic quotient agreeing at a generator
agree everywhere, including when that quotient is realized only
via a homomorphism from a larger group. -/
theorem principal_restriction_iff {H D : Type*} [Group H] [Group D]
    (ρ : G →* Γ) (c : G → V) (hc : Crossed ρ c) (r : G →* D) (u : H →* G) (t : H)
    (detect : ∀ x y : G, r x=r y → ρ x=ρ y ∧ c x=c y)
    (gen : ∀ w : H, ∃ n : ℕ, r (u w)=(r (u t))^n) :
    Principal (ρ.comp u) (fun w => c (u w)) ↔ c (u t)∈(difference (ρ (u t))).range := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(hv t).symm⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,fun w => ?_⟩
    have iter (n : ℕ) : c ((u t)^n)=ρ ((u t)^n) • v-v := by
      induction n with
      | zero =>
        have h := hc 1 1
        simp at h
        simp [h]
      | succ n ih =>
        rw [pow_succ,hc,ih,←hv,map_mul]
        change ρ (u t^n) • v-v+ρ (u t^n) • (ρ (u t) • v-v)=_
        simp only [smul_sub,mul_smul]
        abel
    obtain ⟨n,hn⟩ := gen w
    obtain ⟨hr,he⟩ := detect (u w) ((u t)^n) (by simpa only [map_pow] using hn)
    change c (u w)=ρ (u w) • v-v
    rw [he,hr,iter]

end
end Fpt.JointImage
