import Fpt.References.MilneCasselsTate.RelaxedShapiroLocalization
import Fpt.References.MilneCasselsTate.RelaxedScalarLocalization
import Fpt.References.MilneCasselsTate.RelaxedRootFibers
import Fpt.References.MilneCasselsTate.RootFiberLocalOrder
import Fpt.References.MilneCasselsTate.LocalTateHalving
import Mathlib.Data.Finset.Option
import Mathlib.RingTheory.UniqueFactorizationDomain.ClassGroup

/-! The characteristic-three rank-one Selmer condition gives exact
relaxed image order on an enlarged finite set. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.MilneSelmer
open Fpt.MilneCasselsTate Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.MilneTate AlgebraicCurve MulAction
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] [CharP k 3] [Finite k] (a b : RatFunc k)
local notation "F" => RatFunc k
local notation "Sg" => SeparableClosure (RatFunc k)
local notation "G" => Gal(SeparableClosure (RatFunc k)/RatFunc k)
local notation "W" => shortModel a b
local notation "V" => GeometricTwo (shortModel a b)
local notation "X" => NonzeroPoints V
local notation "Ω" => orbitRel.Quotient G X
local notation "C" => globalH a b

private local instance : NeZero (2 : Sg) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff Sg 3 2).mp h; omega⟩

private theorem bound_of_unit_embedding {A B R : Type*} [Finite B] [Finite R]
    {m n : ℕ} (f : A → B × R) (injective : Function.Injective f)
    (count : Nat.card A = 2 ^ n) (bound : Nat.card B ≤ 2 ^ m) :
    2 ^ n ≤ 2 ^ m * Nat.card R := by
  calc
    _ = Nat.card A := count.symm
    _ ≤ Nat.card (B × R) := Nat.card_le_card_of_injective f injective
    _ = Nat.card B * Nat.card R := Nat.card_prod B R
    _ ≤ _ := Nat.mul_le_mul_right _ bound

private theorem order_eq_of_bounds {m n h r : ℕ} (upper : r ^ 2 ≤ h)
    (scalarBound : 2 ^ n ≤ 2 ^ m * r) (localBound : 4 ^ m * h ≤ (2 ^ n) ^ 2) :
    h = r ^ 2 := by
  apply le_antisymm _ upper
  apply le_of_mul_le_mul_left (a := 4 ^ m) _ (pow_pos (by decide : 0 < (4 : ℕ)) _)
  calc
    4 ^ m * h ≤ (2 ^ n) ^ 2 := localBound
    _ ≤ (2 ^ m * r) ^ 2 := Nat.pow_le_pow_left scalarBound _
    _ = 4 ^ m * r ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]; rfl

omit [Finite k] in
private theorem localization_on_relaxed_injective (ha : a ≠ 0)
    (size : Nat.card ↥(selmerGroup a b ha) = 2) (t : ↥(selmerGroup a b ha)) (ht : t ≠ 0)
    (T : Finset (Fpt.Place k)) (p : Fpt.Place k) (pT : p ∈ T)
    (detect : localization a b p t.val ≠ 0)
    (x y : C) (hx : ∀ q ∉ T, localization a b q x ∈ localKummer a b q)
    (hy : ∀ q ∉ T, localization a b q y ∈ localKummer a b q)
    (hxy : ∀ q : T, localization a b q.val x = localization a b q.val y) : x = y := by
  have localMem (q : Fpt.Place k) : localization a b q (x-y) ∈ localKummer a b q := by
    rw [map_sub]
    by_cases hq : q ∈ T
    · rw [hxy ⟨q,hq⟩, sub_self]
      exact (localKummer a b q).zero_mem
    · exact (localKummer a b q).sub_mem (hx q hq) (hy q hq)
  have hxys : x-y ∈ selmerGroup a b ha := by
    have h := Selmer.mem_group.mpr localMem
    rw [selmer_eq a b ha] at h
    exact h
  let z : selmerGroup a b ha := ⟨x-y,hxys⟩
  have cases : z = 0 ∨ z = t := by
    by_cases hz : z = 0
    · exact Or.inl hz
    · obtain ⟨w, _, hw⟩ := (Nat.card_eq_two_iff' (0 : selmerGroup a b ha)).mp size
      exact Or.inr ((hw z hz).trans (hw t ht).symm)
  rcases cases with hz | hz
  · exact sub_eq_zero.mp (congrArg Subtype.val hz)
  · exact False.elim (detect (by
      rw [← show z.val = t.val from congrArg Subtype.val hz]
      change localization a b p (x-y) = 0
      rw [map_sub, hxy ⟨p,pT⟩, sub_self]))

/-- Enlarging the finite set to contain infinity, every bad place and
a detector for the Selmer generator gives exact relaxed image order. -/
theorem rankOne_relaxedImage_card_square (ha : a ≠ 0)
    (size : Nat.card ↥(selmerGroup a b ha) = 2) (t : ↥(selmerGroup a b ha)) (ht : t ≠ 0)
    (T : Finset (Fpt.Place k)) (infT : none ∈ T)
    (badT : ∀ ν ∈ badPlaces a b, (some ν : Fpt.Place k) ∈ T)
    (p : Fpt.Place k) (pT : p ∈ T) (detect : localization a b p t.val ≠ 0) :
    Nat.card (∀ q : T, localH a b q) =
      Nat.card ↥(Selmer.relaxedImage (localization a b) (localKummer a b) T) ^ 2 := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let R := Selmer.relaxedImage (localization a b) (localKummer a b) T
  let I := ∀ q : T, localH a b q
  let (q : Fpt.Place k) : Finite (localH a b q) :=
    (elliptic_localH_card q ((shortModel a b).map (inclusion q))).1
  let tate := tateSystem k
  have upper : Nat.card R ^ 2 ≤ Nat.card I :=
    Selmer.relaxedImage_card_square_le (localization a b) (localKummer a b) T
      (finiteTatePairing a b) (fun q => tate.perfect q _ inferInstance)
      (tate.reciprocity a b ha) (fun q => tate.self_orthogonal q _ inferInstance)
  have three := three_geometric_nonzero W
  let : Finite X := Nat.finite_of_card_ne_zero (three.trans_ne (by decide))
  let : Fintype X := Fintype.ofFinite _
  let : Fintype Ω := Fintype.ofFinite _
  let (o : Ω) : FiniteDimensional F (orbitField o) := finite_fixedField _ (stabilizer_isOpen G o.out)
  let (o : Ω) : IsCurveOver k (orbitField o) := FunctionField.isCurveOver k (orbitField o)
  let (o : Ω) : HasPrincipalDivisors k (orbitField o) := inferInstance
  let : HasPrincipalDivisors k F := (FunctionField.isCurveOver k F).toHasPrincipalDivisors
  let U (o : Ω) := rootSupport (orbitField o) T
  let A := ∀ o : Ω, modSquares (FunctionField.SUnits.units k (orbitField o) (U o))
  let BS := evenOutside F (T.eraseNone : Set (FinitePlace k))
  let : Finite (Polynomial k)ˣ := Finite.of_surjective
    (Units.map (Polynomial.C : k →+* Polynomial k).toMonoidHom) (fun u => by
      obtain ⟨a, ⟨z, rfl⟩, h⟩ := Polynomial.isUnit_iff.mp u.isUnit
      exact ⟨z, Units.ext h⟩)
  let : Finite BS := finite_evenOutside _ T.eraseNone.finite_toSet
  let E := hOneTwoEquivContinuous G (Points W Sg)
  let ψ (u : A) (o : Ω) :=
    (openSubgroupSquareClassEquiv _ (stabilizer_isOpen G o.out)).symm (unitSquareClass (U o) (u o))
  let split (u : A) := permutationHOneEquiv G V three ((orbitEquiv G X).symm (ψ u))
  let χ (u : A) : QuadraticCharacter F Sg := (split u).1.toMul
  let v (u : A) : C := E.symm (split u).2
  have properties (u : A) (ν : FinitePlace k) (hν : (some ν : Fpt.Place k) ∉ T) :
      (∀ g : absoluteInertia ν, χ u (placeRestriction ν g.val) = 1) ∧
      localization a b (some ν) (v u) ∈ localKummer a b (some ν) := by
    choose r hr using fun o : Ω => QuotientGroup.mk'_surjective _ (u o)
    let c₀ := (orbitEquiv G X).symm (ψ u)
    obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective _ c₀
    have hu (o : Ω) : orbitEquiv G X (QuotientAddGroup.mk' _ c) o =
        (openSubgroupSquareClassEquiv _ (stabilizer_isOpen G o.out)).symm
          (QuotientGroup.mk (r o).val) := by
      calc
        _ = orbitEquiv G X c₀ o := congrArg (fun z => orbitEquiv G X z o) hc
        _ = ψ u o := congrFun ((orbitEquiv G X).apply_symm_apply (ψ u)) o
        _ = ψ (fun j => QuotientGroup.mk' _ (r j)) o :=
          congrArg (fun w => ψ w o) (funext hr).symm
        _ = _ := rfl
    have good : ν ∉ badPlaces a b := fun bad => hν (badT ν bad)
    have zero (g : absoluteInertia ν) : c.val (placeRestriction ν g.val) = 0 :=
      rootUnit_permutation_cocycle_zero (k := k) U r c hu ν g
        (good_place_fixes_nonzero_two (a := a) (b := b) ha ν good g)
        (fun _ => rootSupport_outside T (some ν) hν)
    have h := permutation_localization_of_inertia_zero (a := a) (b := b) ha c three ν good zero
    dsimp only at h
    rw [hc] at h
    exact h
  have scalar (u : A) : (squareClassCharacterEquiv (S := Sg)).symm (χ u) ∈ BS :=
    scalarClass_mem_evenOutside _ _ fun ν hν => (properties u ν (by
      simpa only [Finset.mem_coe, Finset.mem_eraseNone] using hν)).1
  have ell (u : A) (q : Fpt.Place k) (hq : q ∉ T) : localization a b q (v u) ∈ localKummer a b q := by
    cases q with
    | none => exact False.elim (hq infT)
    | some ν => exact (properties u ν hq).2
  let inject : A → BS × R := fun u =>
    (⟨_,scalar u⟩, ⟨_,(Selmer.mem_relaxedImage (localization a b) (localKummer a b) T).mpr
      ⟨v u,ell u,rfl⟩⟩)
  have inj : Function.Injective inject := by
    intro u u' h
    have h₁ : χ u = χ u' := (squareClassCharacterEquiv (S := Sg)).symm.injective
      (congrArg (fun z : BS × R => z.1.val) h)
    have h₂ : v u = v u' := localization_on_relaxed_injective a b ha size t ht T p pT detect
      (v u) (v u') (ell u) (ell u') (fun q => congrArg (fun z : BS × R => z.2.val q) h)
    have hs : split u = split u' := Prod.ext h₁ (E.symm.injective h₂)
    have hc := (orbitEquiv G X).symm.injective ((permutationHOneEquiv G V three).injective hs)
    funext o
    exact unitSquareClass_injective (U o)
      ((openSubgroupSquareClassEquiv _ (stabilizer_isOpen G o.out)).symm.injective (congrFun hc o))
  let n := ∑ q : T, Nat.card ((o : Ω) × (curvePlace k q.val).fiber (orbitField o))
  have count : Nat.card A = 2 ^ n := by
    rw [Nat.card_pi]
    calc
      _ = ∏ o : Ω, 2 ^ (U o).card := Finset.prod_congr rfl fun o _ =>
        card_supportedUnitSquareClasses (U o) (rootSupport_nonempty T ⟨none,infT⟩)
          (fun h => NeZero.ne (2:Sg) (by
            simpa only [map_ofNat, map_zero] using congrArg (algebraMap (orbitField o) Sg) h))
      _ = 2 ^ n := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        simp only [U, rootSupport_card, n, Nat.card_sigma]
        rw [Finset.sum_comm]
  have scalarBound : Nat.card BS ≤ 2 ^ T.card := by
    have h := rational_squareClass_bound k T.eraseNone
    rwa [Finset.card_eraseNone_of_mem infT, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨none,infT⟩)] at h
  have lowerBound : 2 ^ n ≤ 2 ^ T.card * Nat.card R :=
    bound_of_unit_embedding inject inj count scalarBound
  have locBound : 4 ^ T.card * Nat.card I ≤ (2 ^ n) ^ 2 :=
    finite_localH_le_root_places W T
  exact order_eq_of_bounds upper lowerBound locBound

end
end Fpt.MilneDuality
