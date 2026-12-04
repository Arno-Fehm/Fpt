import Fpt.References.MilneCasselsTate.SelmerDivision
import Fpt.References.PoonenStoll.PrimaryTorsion

/-! Passage from the finite-level Selmer pairing criterion to the two-primary
radical in Sha. The two exponents in the finite-level criterion can differ. -/
namespace Fpt.MilneCasselsTate
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k)
local notation "δ" => geometricCoboundary (shortModel a b)

theorem forgetAt_killed {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z) (n : ℕ)
    (x : torsionHOneAt d n) : n • forgetAt d n x = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  change n • (QuotientAddGroup.mk' d.range z.val) = 0
  rw [← map_nsmul, show n • z.val = 0 from z.property, map_zero]

def primaryTorsor (r : ℕ) (u : powerSelmer a b (2^r)) : primarySha a b :=
  ⟨⟨forgetAt δ (2^r) u.val, u.property⟩, r, Subtype.ext (forgetAt_killed δ (2^r) u.val)⟩

theorem exists_primaryTorsor (ha : a ≠ 0) (x : primarySha a b) :
    ∃ (r : ℕ) (u : powerSelmer a b (2^r)), primaryTorsor a b r u = x := by
  obtain ⟨r, hr⟩ := x.property
  have hx : (2^r : ℕ) • x.val.val = 0 := congrArg Subtype.val hr
  obtain ⟨u, hu⟩ := exists_torsionHOneAt δ (2^r) (twoPow_surjective (geometric_doubling a b ha) r) _ hx
  have hs : u ∈ powerSelmer a b (2^r) := by
    change forgetAt δ (2^r) u ∈ shaGroup a b
    rw [hu]
    exact x.val.property
  exact ⟨r, ⟨u, hs⟩, Subtype.ext (Subtype.ext hu)⟩

/-- The left-kernel inclusion for the sequence E[2ˢ] → E[2ʳ⁺ˢ] → E[2ʳ]
implies division in Sha, at every power of two, for every primary radical element. -/
theorem primary_radical_division_of_selmer_lifting {D : Type*} [Zero D] (ha : a ≠ 0)
    (row : primarySha a b → primarySha a b → D)
    (lift : ∀ (r s : ℕ) (u : powerSelmer a b (2^r)),
      (∀ v : powerSelmer a b (2^s), row (primaryTorsor a b r u) (primaryTorsor a b s v) = 0) →
        ∃ w : powerSelmer a b (2^r * 2^s), lowerLevel δ (2^s) (2^r) w.val = u.val)
    (x : primarySha a b) (hx : ∀ y, row x y = 0) (s : ℕ) :
    ∃ y : shaGroup a b, (2^s : ℕ) • y = x.val := by
  obtain ⟨r, u, rfl⟩ := exists_primaryTorsor a b ha x
  obtain ⟨y, hy⟩ := (powerSelmer_lift_iff a b ha s (2^r) u.val).mp
    (lift r s u (fun v => hx (primaryTorsor a b s v)))
  exact ⟨y, Subtype.ext hy⟩

end
end Fpt.MilneCasselsTate
