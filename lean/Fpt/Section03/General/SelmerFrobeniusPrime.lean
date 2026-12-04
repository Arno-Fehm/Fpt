import Fpt.References.RosenChebotarev
import Fpt.Section03.General.PrescribedFrobenius
import Fpt.Section03.General.ConjugateCocycles
import Fpt.Section03.General.FrobeniusSquares

/-! The prime in the common-twist proof. Rosen's theorem is applied to
the finite Galois field simultaneously recording the two cocycles, both
root actions and the old quadratic radicals. -/
namespace Fpt.JointImage
noncomputable section
open Polynomial Fpt.Rosen Fpt.CompletedPlace ThreePointAction

variable {k : Type} [Field k] [Finite k] [CharP k 3] {L : Type*} [Field L]
  [Algebra (RatFunc k) L] [Algebra (Polynomial k) L] [Algebra k L]
  [IsScalarTower (Polynomial k) (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
  [FunctionField k L] [IsGalois (RatFunc k) L]
  [Algebra L (SeparableClosure (RatFunc k))] [IsScalarTower (RatFunc k) L (SeparableClosure (RatFunc k))]
  {Γ Δ V W U : Type*} [Group Γ] [Group Δ] [CommGroup U]
  [AddCommGroup V] [DistribMulAction Γ V] [Finite V]
  [AddCommGroup W] [DistribMulAction Δ W] [Finite W]

local notation "G" => Gal(L/RatFunc k)

/-- The two distinct sign elements are provided by separated
discriminant primes. The same new prime realizes the prescribed
cocycle coordinates and every local square condition. -/
theorem selmer_frobenius_prime (E : ThreePointAction Γ V) (F : ThreePointAction Δ W)
    (ρ : G →* Γ) (π : G →* Δ) (t : G →* U)
    (hr : Function.Surjective ρ) (hp : Function.Surjective π) (ht : Function.Surjective t)
    (two : ∀ x : V, (2:ℕ) • x=0) (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (an : ¬Principal ρ a) (bn : ¬Principal ρ b) (ab : ¬Principal ρ (fun g => a g-b g))
    (τ₁ τ₂ : G) (t₁ : t τ₁=1) (t₂ : t τ₂=1)
    (r₁ : Equiv.Perm.sign (E.galois (ρ τ₁)) = -1) (s₁ : Equiv.Perm.sign (F.galois (π τ₁)) = 1)
    (r₂ : Equiv.Perm.sign (E.galois (ρ τ₂)) = 1) (s₂ : Equiv.Perm.sign (F.galois (π τ₂)) = -1)
    {ι : Type*} [Fintype ι] (old : ι → Polynomial k) (monic : ∀ i, (old i).Monic)
    (irr : ∀ i, Irreducible (old i)) {c : k} (ns : ¬IsSquare c)
    (const : ∃ y : L, y^2=algebraMap (Polynomial k) L (C c) ∧ ∀ g : G, t g=1 → g y=y)
    (roots : ∀ i, ∃ y : L, y^2=algebraMap (Polynomial k) L (old i) ∧ ∀ g : G, t g=1 → g y=y)
    (bad : Polynomial k) (hbad : bad≠0) (lower : ℕ) :
    ∃ (σ : G) (v : FrobeniusPrime k L σ), lower≤v.polynomial.natDegree ∧ ¬v.polynomial∣bad ∧
      Even v.polynomial.natDegree ∧ IsSquare (polynomialMap (none : Place k) v.polynomial) ∧
      (∀ i, IsSquare (polynomialMap (some (CharThree.primePlace (irr i)) : Place k) v.polynomial)) ∧
      a σ=0 ∧ b σ∉(difference (V:=V) (ρ σ)).range ∧ Nat.card (V ⧸ (difference (V:=V) (ρ σ)).range)=2 ∧
      (∀ w : W, π σ • w=w → w=0) ∧ Function.Surjective (fun w : W => π σ • w-w) ∧
      t σ=1 ∧ LocalFrobenius σ v.irreducible := by
  classical
  obtain ⟨σ,zero,nonzero,card,fixed,sur,aux⟩ :=
    prescribed_in_compositum E F ρ π t hr hp ht two a b ha hb an bn ab τ₁ τ₂ t₁ t₂ r₁ s₁ r₂ s₂
  let avoid := bad*∏ i, old i
  have av : avoid≠0 := mul_ne_zero hbad (Finset.prod_ne_zero_iff.mpr (fun i _ => (irr i).ne_zero))
  obtain ⟨v,large,good,_,loc⟩ := chebotarev_9_13A k L σ avoid av lower
  have different (i : ι) : ¬v.polynomial∣old i := fun d =>
    good (d.trans (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) bad))
  obtain ⟨y,hy,fy⟩ := const
  obtain ⟨even,inf,oldSquare⟩ := v.auxiliary_squares old monic irr different ns
    ⟨y,hy,fy σ aux⟩ (fun i => by obtain ⟨z,hz,fz⟩ := roots i; exact ⟨z,hz,fz σ aux⟩)
  exact ⟨σ,v,large,fun d => good (d.trans (dvd_mul_right ..)),even,inf,oldSquare,zero,nonzero,card,
    fixed,sur,aux,loc⟩

/-- For the completion embedding used in elliptic localization, the
marked cocycle becomes principal at this prime and the independent
cocycle remains nonprincipal. This accounts for conjugation of
Frobenius when the embeddings of separable closures are fixed. -/
theorem localize_frobenius_pair (ρ : G →* Γ) (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (σ : G) (v : FrobeniusPrime k L σ) (loc : LocalFrobenius σ v.irreducible)
    (za : a σ=0) (nonzero : b σ∉(difference (V:=V) (ρ σ)).range) :
    let r := (AlgEquiv.restrictNormalHom L).comp (placeRestriction (CharThree.primePlace v.irreducible)).toMonoidHom
    Principal (ρ.comp r) (fun w => a (r w)) ∧ ¬Principal (ρ.comp r) (fun w => b (r w)) := by
  let r := (AlgEquiv.restrictNormalHom L).comp (placeRestriction (CharThree.primePlace v.irreducible)).toMonoidHom
  obtain ⟨h,t,hit,gen,_⟩ := loc
  have cyc (w) : ∃ n : ℕ, (MonoidHom.id G) (r w)=((MonoidHom.id G) (r t))^n := gen w
  have check (c : G → V) (hc : Crossed ρ c) :
      Principal (ρ.comp r) (fun w => c (r w)) ↔ c σ∈(difference (V:=V) (ρ σ)).range := by
    rw [principal_restriction_iff ρ c hc (MonoidHom.id G) r t
      (fun x y e => ⟨congrArg ρ e,congrArg c e⟩) cyc]
    change r t=h*σ*h⁻¹ at hit
    rw [hit,conjugate_cocycle_mem ρ c hc h σ]
  exact ⟨(check a ha).mpr (za ▸ zero_mem _),fun p => nonzero ((check b hb).mp p)⟩

end
end Fpt.JointImage
