import Fpt.Section03.CharThree.ArithmeticCohomology

/-! Localizing a global division point of a locally trivial torsor gives a
family of local torsion classes. Its class modulo the localizations of
global torsion measures whether one can divide within Sha. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (r : A →+ B) (m : ℕ)

def localDivisionObstruction (y : A) :
    B ⧸ ((nsmulAddMonoidHom (α := A) m).ker.map r) :=
  QuotientAddGroup.mk' _ (r y)

theorem localDivisionObstruction_eq_of_nsmul_eq {y z : A} (h : m • y = m • z) :
    localDivisionObstruction r m y = localDivisionObstruction r m z := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk' _ (r y) - QuotientAddGroup.mk' _ (r z) = 0
  rw [← map_sub, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨y - z, by change m • (y-z) = 0; rw [nsmul_sub, h, sub_self], rfl⟩

theorem localDivisionObstruction_eq_zero_iff (y : A) :
    localDivisionObstruction r m y = 0 ↔ ∃ z : r.ker, m • z.val = m • y := by
  change QuotientAddGroup.mk' _ (r y) = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨t, ht, eq⟩
    change m • t = 0 at ht
    exact ⟨⟨y - t, by change r (y-t) = 0; rw [map_sub, eq, sub_self]⟩, by
      change m • (y-t) = m • y; rw [nsmul_sub, ht, sub_zero]⟩
  · rintro ⟨z, hz⟩
    exact ⟨y - z, by change m • (y-z.val) = 0; rw [nsmul_sub, hz, sub_self],
      by rw [map_sub, show r z.val = 0 from z.property, sub_zero]⟩

/-- On any subgroup with division points in the ambient group, the local
obstruction is a homomorphism, independently of the chosen division points. -/
def localDivisionHom {H : Type*} [AddCommGroup H] (i : H →+ A) (s : H → A)
    (hs : ∀ x, m • s x = i x) : H →+ B ⧸ ((nsmulAddMonoidHom (α := A) m).ker.map r) :=
  AddMonoidHom.mk' (fun x => localDivisionObstruction r m (s x)) fun x y => by
    have h : m • s (x+y) = m • (s x + s y) := by rw [hs, nsmul_add, hs, hs, map_add]
    exact (localDivisionObstruction_eq_of_nsmul_eq r m h).trans
      (map_add ((QuotientAddGroup.mk' _).comp r) (s x) (s y))

variable {k : Type} [Field k] (a b : RatFunc k)

def allLocalizations : HOne (geometricCoboundary (shortModel a b)) →+
    ∀ p : Place k, HOne (geometricCoboundary ((shortModel a b).map (inclusion p))) :=
  AddMonoidHom.pi fun p => (fieldLocalisation (shortModel a b) (inclusion p)).hOne

theorem ker_allLocalizations : (allLocalizations a b).ker = shaGroup a b := by
  apply SetLike.ext
  intro y
  change allLocalizations a b y = 0 ↔ y ∈ ⨅ p : Place k, (fieldLocalisation (shortModel a b) (inclusion p)).hOne.ker
  rw [funext_iff, AddSubgroup.mem_iInf]
  rfl

theorem sha_divisible_iff_local_obstruction (x : shaGroup a b)
    {y : HOne (geometricCoboundary (shortModel a b))} (hy : m • y = x.val) :
    (∃ z : shaGroup a b, m • z = x) ↔ localDivisionObstruction (allLocalizations a b) m y = 0 := by
  rw [localDivisionObstruction_eq_zero_iff, ker_allLocalizations, hy]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩

end
end Fpt.MilneDuality
