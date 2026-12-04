import Fpt.Section03.General.AuxiliaryDisjointness

/-! The simultaneous Galois element in the common-twist proof. This
specifies the Frobenius element before applying the global prime
distribution theorem. -/
namespace Fpt.JointImage
noncomputable section
variable {G Γ Δ V W U : Type*} [Group G] [Group Γ] [Group Δ]
  [AddCommGroup V] [DistribMulAction Γ V] [Finite V]
  [AddCommGroup W] [DistribMulAction Δ W] [Finite W] [CommGroup U]

theorem prescribed_in_compositum (E : ThreePointAction Γ V) (F : ThreePointAction Δ W)
    (ρ : G →* Γ) (π : G →* Δ) (t : G →* U) (hr : Function.Surjective ρ)
    (hp : Function.Surjective π) (ht : Function.Surjective t)
    (two : ∀ x : V, (2:ℕ) • x=0) (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (an : ¬Principal ρ a) (bn : ¬Principal ρ b) (ab : ¬Principal ρ fun g => a g-b g)
    (τ₁ τ₂ : G) (t₁ : t τ₁=1) (t₂ : t τ₂=1)
    (r₁ : Equiv.Perm.sign (E.galois (ρ τ₁)) = -1) (s₁ : Equiv.Perm.sign (F.galois (π τ₁)) = 1)
    (r₂ : Equiv.Perm.sign (E.galois (ρ τ₂)) = 1) (s₂ : Equiv.Perm.sign (F.galois (π τ₂)) = -1) :
    ∃ g : G, a g=0 ∧ b g∉(ThreePointAction.difference (V := V) (ρ g)).range ∧
      Nat.card (V ⧸ (ThreePointAction.difference (V := V) (ρ g)).range)=2 ∧
      (∀ w : W, π g • w=w → w=0) ∧ Function.Surjective (fun w : W => π g • w-w) ∧ t g=1 := by
  let r := jointAffineHom ρ a b ha hb
  let s := F.galois.toMonoidHom.comp π
  have rs := jointAffineHom_surjective ρ E hr two a b ha hb an bn ab
  have ps : Function.Surjective s := F.galois.surjective.comp hp
  have dist : Equiv.Perm.sign.comp s ≠ (affineSign E).comp r := by
    intro h
    have eq := DFunLike.congr_fun h τ₁
    change Equiv.Perm.sign (F.galois (π τ₁))=Equiv.Perm.sign (E.galois (ρ τ₁)) at eq
    rw [s₁,r₁] at eq
    exact (by decide : (1:ℤˣ)≠ -1) eq
  have prs := disjoint_of_distinct_signs r s rs ps (affineSign E) (unique_affine_sign E) dist
  have full := auxiliary_disjoint E r s t prs ht τ₁ τ₂ t₁ t₂ r₁ s₁ r₂ s₂
  obtain ⟨v,az,bnz,card⟩ := E.prescribed_transposition ρ hr two a b ha hb an bn ab
  obtain ⟨w,nofix,surdiff⟩ := F.exists_cycle
  obtain ⟨g,hg⟩ := full ((r v,F.galois w),1)
  have rg : r g=r v := congrArg (fun z => z.1.1) hg
  have same : ρ g=ρ v := congrArg SemidirectProduct.right rg
  have ea : a g=a v := congrArg (fun z : AffineGroup Γ (V×V) => z.left.toAdd.1) rg
  have eb : b g=b v := congrArg (fun z : AffineGroup Γ (V×V) => z.left.toAdd.2) rg
  have ew : π g=w := F.galois.injective (congrArg (fun z => z.1.2) hg)
  exact ⟨g,ea.trans az,by simpa only [eb,same] using bnz,by simpa only [same] using card,
    by simpa only [ew] using nofix,by simpa only [ew] using surdiff,congrArg Prod.snd hg⟩

end
end Fpt.JointImage
