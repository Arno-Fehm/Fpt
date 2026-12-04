import Fpt.References.MilneCasselsTate.LocalDivision
import Fpt.References.MilneTate.Definitions
import Fpt.Section03.General.LagrangianOrder

/-! The second obstruction to halving within Sha, expressed by local Kummer
cosets and the diagonal image of the global E[2]-cohomology. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
noncomputable section
attribute [local instance] Classical.decEq

section Correction
variable {A C B D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup B] [AddCommGroup D]
  (f : A →+ B) (g : C →+ D) (loc : C →+ A) (res : D →+ B)
  (comm : ∀ t, f (loc t) = res (g t))

include comm in
/-- Local choices of two-torsion cocycles can be corrected by a global cocycle
exactly when a global half of the torsor can be made locally trivial. -/
theorem correct_half_iff (range : g.range = torsionTwo D) (x : res.ker) (y : D)
    (hy : (2:ℕ) • y = x.val) (c : A) (hc : f c = res y) :
    (∃ z : res.ker, (2:ℕ) • z = x) ↔ ∃ t : C, c - loc t ∈ f.ker := by
  constructor
  · rintro ⟨z, hz⟩
    have tors : y - z.val ∈ torsionTwo D := by
      change (2:ℕ) • (y - z.val) = 0
      rw [nsmul_sub, hy, ← show (2:ℕ) • z.val = x.val from congrArg Subtype.val hz, sub_self]
    obtain ⟨t, ht⟩ := range.symm ▸ tors
    refine ⟨t, ?_⟩
    change f (c - loc t) = 0
    rw [map_sub, hc, comm, ht, map_sub, show res z.val = 0 from z.property, sub_zero, sub_self]
  · rintro ⟨t, ht⟩
    have tors : g t ∈ torsionTwo D := range ▸ (show g t ∈ g.range from ⟨t, rfl⟩)
    have eq : res y = res (g t) := by
      apply sub_eq_zero.mp
      simpa only [map_sub, hc, comm] using (show f (c - loc t) = 0 from ht)
    exact ⟨⟨y - g t, by change res (y-g t) = 0; rw [map_sub, eq, sub_self]⟩, Subtype.ext (by
      change (2:ℕ) • (y-g t) = x.val
      rw [nsmul_sub, show (2:ℕ) • g t = 0 from tors, sub_zero, hy])⟩
end Correction

/-- At a finite set of places, correcting a family by a global class
amounts to testing against the intersection of the two local conditions,
provided both are their own annihilators in the local pairing. -/
theorem correction_iff_orthogonal_intersection {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] Module.Dual K V) (sur : Function.Surjective B) (L W : Submodule K V)
    (hL : ∀ t, B t ∈ L.dualAnnihilator ↔ t ∈ L)
    (hW : ∀ t, B t ∈ W.dualAnnihilator ↔ t ∈ W) (x : V) :
    (∃ t ∈ L, x - t ∈ W) ↔ ∀ z ∈ L ⊓ W, B x z = 0 := by
  rw [← Submodule.mem_dualAnnihilator, Subspace.dualAnnihilator_inf_eq]
  constructor
  · rintro ⟨t, ht, hw⟩
    exact Submodule.mem_sup.mpr ⟨B t, (hL t).mpr ht, B (x-t), (hW _).mpr hw, by
      rw [← map_add, add_sub_cancel]⟩
  · intro h
    obtain ⟨l, hl, w, hw, eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨t, rfl⟩ := sur l
    refine ⟨t, (hL t).mp hl, (hW _).mp ?_⟩
    rwa [map_sub, ← eq, add_sub_cancel_left]

section Curve
variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k)
local notation "WC" => HOne (geometricCoboundary (shortModel a b))
local notation "WCv" => fun p : Place k => HOne (geometricCoboundary (WeierstrassCurve.map (shortModel a b) (inclusion p)))
local notation "fv" => fun p : Place k => forget (geometricCoboundary (WeierstrassCurve.map (shortModel a b) (inclusion p)))
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

private theorem findRepresentative {A Z : Type*} [AddCommGroup A] [AddCommGroup Z]
    (d : A →+ Z) (sur : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
    (v : HOne d) (hv : (2:ℕ) • v = 0) : ∃ c : HOneTwo d, forget d c = v := by
  change v ∈ (forget d).range
  rw [forget_range d sur]
  exact hv

theorem exists_local_half_representatives (ha : a ≠ 0) (x : shaGroup a b) {y : WC}
    (hy : (2:ℕ) • y = x.val) :
    ∃ c : ∀ p : Place k, localH a b p, ∀ p, fv p (c p) = allLocalizations a b y p := by
  have localZero : allLocalizations a b x.val = 0 :=
    (show x.val ∈ (allLocalizations a b).ker from (ker_allLocalizations a b).symm ▸ x.property)
  have twice : (2:ℕ) • allLocalizations a b y = 0 :=
    ((map_nsmul (allLocalizations a b) 2 y).symm.trans (congrArg (allLocalizations a b) hy)).trans localZero
  refine Classical.axiomOfChoice (β := fun p : Place k => localH a b p)
    (r := fun p c => fv p c = allLocalizations a b y p) (fun p => ?_)
  apply findRepresentative (geometricCoboundary ((shortModel a b).map (inclusion p)))
    _ (allLocalizations a b y p) (congrFun twice p)
  letI : CharP (FieldAt p) 3 := charP_of_injective_ringHom (inclusion p).injective 3
  rw [shortModel_map]
  exact geometric_doubling _ _ (by simpa using (inclusion p).injective.ne ha)

theorem sha_has_half_iff_kummer_correction (ha : a ≠ 0) (x : shaGroup a b) {y : WC}
    (hy : (2:ℕ) • y = x.val) (c : ∀ p : Place k, localH a b p)
    (hc : ∀ p, fv p (c p) = allLocalizations a b y p) :
    (∃ z : shaGroup a b, (2:ℕ) • z = x) ↔
      ∃ t : globalH a b, ∀ p, c p - localization a b p t ∈ localKummer a b p := by
  let f : (∀ p : Place k, localH a b p) →+ (∀ p, WCv p) :=
    AddMonoidHom.pi fun p => (fv p).comp (Pi.evalAddMonoidHom _ p)
  let loc := AddMonoidHom.pi fun p => (localization a b p).toAddMonoidHom
  let g := forget (geometricCoboundary (shortModel a b))
  let res := allLocalizations a b
  let u : res.ker := ⟨x.val, (ker_allLocalizations a b).symm ▸ x.property⟩
  have criterion := correct_half_iff f g loc res
    (fun t => funext fun p => (fieldLocalisation (shortModel a b) (inclusion p)).forget_commutes t)
    (forget_range _ (geometric_doubling a b ha)) u y hy c (funext hc)
  have source : (∃ z : shaGroup a b, (2:ℕ) • z = x) ↔ ∃ z : res.ker, (2:ℕ) • z = u := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨⟨z.val, (ker_allLocalizations a b).symm ▸ z.property⟩,
        Subtype.ext (congrArg (fun z : shaGroup a b => z.val) hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨⟨z.val, ker_allLocalizations a b ▸ z.property⟩,
        Subtype.ext (congrArg (fun z : res.ker => z.val) hz)⟩
  apply source.trans (criterion.trans _)
  apply exists_congr
  intro t
  change f (c - loc t) = 0 ↔ _
  exact funext_iff

end Curve
end
end Fpt.MilneDuality
