import Fpt.Section03.General.ChebotarevSelection
import Fpt.Section03.General.ConjugateCocycles

/-! The prime of the Selmer-lowering argument. Its completion detects
the two independent cocycles, has the prescribed action on the other
two-torsion module, and preserves all old local square conditions. -/
namespace Fpt.JointImage
noncomputable section
open Polynomial Fpt.Rosen Fpt.CompletedPlace ThreePointAction
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000



variable {k : Type} [Field k] [Finite k] [CharP k 3]
  {Γ Δ V W U : Type*} [Group Γ] [Group Δ] [Group U]
  [AddCommGroup V] [DistribMulAction Γ V] [AddCommGroup W] [DistribMulAction Δ W]

/-- The data to be detected are a pair of affine cocycles, the second
root-module action, and the restriction to the auxiliary field. -/
def fullRepresentation (ρ : AbsGroup k →* Γ) (π : AbsGroup k →* Δ) (s : AbsGroup k →* U)
    (a b : AbsGroup k → V) (ha : Crossed ρ a) (hb : Crossed ρ b) :=
  ((jointAffineHom ρ a b ha hb).prod π).prod s

omit [Finite k] [CharP k 3] in
theorem fullRepresentation_open (ρ : AbsGroup k →* Γ) (π : AbsGroup k →* Δ) (s : AbsGroup k →* U)
    (a b : AbsGroup k → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (hoρ : IsOpen (ρ.ker : Set (AbsGroup k))) (hoπ : IsOpen (π.ker : Set (AbsGroup k)))
    (hos : IsOpen (s.ker : Set (AbsGroup k)))
    (hoa : IsOpen {g | a g=0}) (hob : IsOpen {g | b g=0}) :
    IsOpen ((fullRepresentation ρ π s a b ha hb).ker : Set (AbsGroup k)) := by
  have eq : ((fullRepresentation ρ π s a b ha hb).ker : Set (AbsGroup k)) =
      (({g | a g=0} ∩ {g | b g=0}) ∩ (ρ.ker : Set (AbsGroup k))) ∩
        (π.ker : Set (AbsGroup k)) ∩ (s.ker : Set (AbsGroup k)) := by
    ext g
    change (((jointAffineHom ρ a b ha hb g,π g),s g)=1) ↔ _
    simp only [Prod.ext_iff,Prod.fst_one,Prod.snd_one,Set.mem_inter_iff,Set.mem_ofPred_eq,SetLike.mem_coe,
      MonoidHom.mem_ker]
    have first : jointAffineHom ρ a b ha hb g=1 ↔ (a g=0 ∧ b g=0) ∧ ρ g=1 := by
      constructor
      · intro h
        exact ⟨⟨congrArg (fun z : AffineGroup Γ (V×V) => z.left.toAdd.1) h,
          congrArg (fun z : AffineGroup Γ (V×V) => z.left.toAdd.2) h⟩,congrArg SemidirectProduct.right h⟩
      · rintro ⟨⟨za,zb⟩,zr⟩
        exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (Prod.ext za zb)) zr
    rw [first]
  rw [eq]
  exact (((hoa.inter hob).inter hoρ).inter hoπ).inter hos

private theorem cyclic_pair_effects {G H N : Type*} [Group G] [Group H] [Group N]
    (ρ : G →* Γ) (π : G →* Δ) (a b : G → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (r : G →* N) (u : H →* G) (g h : G) (t : H)
    (detect : ∀x y, r x=r y → ρ x=ρ y ∧ a x=a y ∧ b x=b y ∧ π x=π y)
    (hit : r (u t)=r (h*g*h⁻¹)) (gen : ∀w, ∃ n : ℕ, r (u w)=(r (u t))^n)
    (ag : a g=0) (bg : b g∉(difference (V:=V) (ρ g)).range)
    (one : Nat.card (V ⧸ (difference (V:=V) (ρ g)).range)=2)
    (noFixed : ∀ z : W, π g • z=z → z=0) (sur : Function.Surjective (fun z : W => π g • z-z)) :
    Principal (ρ.comp u) (fun w => a (u w)) ∧ ¬Principal (ρ.comp u) (fun w => b (u w)) ∧
      Nat.card (V ⧸ (difference (V:=V) (ρ (u t))).range)=2 ∧
      (∀ z : W, π (u t) • z=z → z=0) ∧ Function.Surjective (fun z : W => π (u t) • z-z) ∧
      (∀ w, ∃ n : ℕ, ρ (u w)=(ρ (u t))^n ∧ π (u w)=(π (u t))^n) := by
  let q := h*g*h⁻¹
  obtain ⟨hr,ea,eb,hπ⟩ := detect (u t) q hit
  have ap := principal_restriction_iff ρ a ha r u t (fun x y e => ⟨(detect x y e).1,(detect x y e).2.1⟩) gen
  have bp := principal_restriction_iff ρ b hb r u t (fun x y e => ⟨(detect x y e).1,(detect x y e).2.2.1⟩) gen
  have am : a (u t)∈(difference (V:=V) (ρ (u t))).range := by
    rw [hr,ea]
    apply (conjugate_cocycle_mem ρ a ha h g).mpr
    rw [ag]; exact zero_mem _
  have bm : b (u t)∉(difference (V:=V) (ρ (u t))).range := by
    rw [hr,eb]
    exact fun m => bg ((conjugate_cocycle_mem ρ b hb h g).mp m)
  refine ⟨ap.mpr am,fun pr => bm (bp.mp pr),?_,?_,?_,?_⟩
  · rw [hr,show ρ q=ρ h*ρ g*(ρ h)⁻¹ by simp [q],conjugate_coinvariants]
    exact one
  · intro z hz
    have hx : π g • ((π h)⁻¹ • z)=(π h)⁻¹ • z := by
      rw [hπ] at hz
      change π (h*g*h⁻¹) • z=z at hz
      simpa only [map_mul,map_inv,mul_smul,inv_smul_smul] using congrArg ((π h)⁻¹ • ·) hz
    exact (MulAction.injective (π h)⁻¹) (by simpa using noFixed _ hx)
  · intro z
    obtain ⟨x,hx⟩ := sur ((π h)⁻¹ • z)
    change π g • x-x=(π h)⁻¹ • z at hx
    refine ⟨π h • x,?_⟩
    rw [hπ,show π q=π h*π g*(π h)⁻¹ by simp [q]]
    exact (conjugate_difference (π h) (π g) x).symm.trans (by
      change π h • (π g • x-x)=z
      rw [hx,smul_inv_smul])
  · intro w
    obtain ⟨n,hn⟩ := gen w
    rw [←map_pow] at hn
    obtain ⟨hρ,_,_,hπ'⟩ := detect _ _ hn
    exact ⟨n,hρ.trans (map_pow ρ _ _),hπ'.trans (map_pow π _ _)⟩

/-- The actions, localized cocycles, and inertia captured by a cyclic decomposition group. -/
def PairCyclicAt {G H N : Type*} [Group G] [Group H] [Group N]
    (ρ : G →* Γ) (π : G →* Δ) (a b : G → V) (r : G →* N) (u : H →* G) (I : Subgroup H) : Prop :=
  Principal (ρ.comp u) (fun w => a (u w)) ∧ ¬Principal (ρ.comp u) (fun w => b (u w)) ∧
    ∃ t : H, Nat.card (V ⧸ (difference (V:=V) (ρ (u t))).range)=2 ∧
      (∀ z : W, π (u t) • z=z → z=0) ∧ Function.Surjective (fun z : W => π (u t) • z-z) ∧
      (∀ w, ∃ n : ℕ, ρ (u w)=(ρ (u t))^n ∧ π (u w)=(π (u t))^n) ∧ I≤(r.comp u).ker

/-- The two cohomology restrictions are computed in the completion
at the selected prime. The congruence at the old finite primes and the
condition at infinity refer to this same monic generator. -/
theorem lowering_prime (ρ : AbsGroup k →* Γ) (π : AbsGroup k →* Δ) (s : AbsGroup k →* U)
    (a b : AbsGroup k → V) (ha : Crossed ρ a) (hb : Crossed ρ b)
    (ho : IsOpen ((fullRepresentation ρ π s a b ha hb).ker : Set (AbsGroup k)))
    (g : AbsGroup k) (ag : a g=0) (bg : b g∉(difference (V:=V) (ρ g)).range)
    (one : Nat.card (V ⧸ (difference (V:=V) (ρ g)).range)=2)
    (noFixed : ∀ z : W, π g • z=z → z=0) (sur : Function.Surjective (fun z : W => π g • z-z)) (sg : s g=1)
    {ι : Type*} [Fintype ι] (old : ι → Polynomial k) (monic : ∀ i, (old i).Monic)
    (irr : ∀ i, Irreducible (old i)) {c : k} (ns : ¬IsSquare c)
    (const : DetectedPrime.RadicalDetected s (C c)) (roots : ∀ i, DetectedPrime.RadicalDetected s (old i))
    (bad : Polynomial k) (hbad : bad≠0) (lower : ℕ) :
    ∃ (P : Polynomial k) (hi : Irreducible P), P.Monic ∧ lower≤P.natDegree ∧ ¬P∣bad ∧ Even P.natDegree ∧
      IsSquare (polynomialMap (none : Place k) P) ∧
      (∀ i, IsSquare (polynomialMap (some (CharThree.primePlace (irr i)) : Place k) P)) ∧
      PairCyclicAt (W:=W) ρ π a b (fullRepresentation ρ π s a b ha hb)
        (placeRestriction (CharThree.primePlace hi)).toMonoidHom (absoluteInertia (CharThree.primePlace hi)) := by
  classical
  let r := fullRepresentation ρ π s a b ha hb
  have detect (x y : AbsGroup k) (e : r x=r y) : ρ x=ρ y ∧ a x=a y ∧ b x=b y ∧ π x=π y ∧ s x=s y :=
    ⟨congrArg (fun z => z.1.1.right) e,congrArg (fun z => z.1.1.left.toAdd.1) e,
      congrArg (fun z => z.1.1.left.toAdd.2) e,congrArg (fun z => z.1.2) e,congrArg Prod.snd e⟩
  have ker : r.ker≤s.ker := by
    intro w hw
    change s w=1
    change ((jointAffineHom ρ a b ha hb w,π w),s w)=(1,1) at hw
    exact congrArg (fun z : (AffineGroup Γ (V×V) × Δ) × U => z.2) hw
  obtain ⟨P,hi,hm,large,good,even,inf,os,h,t,hit,gen,inert⟩ :=
    prime_with_old_squares r s ho ker g sg old monic irr ns const roots bad hbad lower
  refine ⟨P,hi,hm,large,good,even,inf,os,?_⟩
  let u := (placeRestriction (CharThree.primePlace hi)).toMonoidHom
  obtain ⟨ap,bp,nc,nf,diff,powers⟩ := cyclic_pair_effects ρ π a b ha hb r u g h t
    (fun x y ex => ⟨(detect x y ex).1,(detect x y ex).2.1,(detect x y ex).2.2.1,(detect x y ex).2.2.2.1⟩)
    hit gen ag bg one noFixed sur
  exact ⟨ap,bp,t,nc,nf,diff,powers,inert⟩

end
end Fpt.JointImage
