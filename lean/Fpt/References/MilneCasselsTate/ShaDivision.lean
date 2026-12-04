import Fpt.References.MilneCasselsTate.LocalDivision
import Fpt.References.MilneCasselsTate.KummerLocalisation

/-! The two obstructions to division by a power of two in Sha. Once the
global Kummer obstruction vanishes, localization gives a well-defined
homomorphism whose kernel consists precisely of the classes divisible in Sha. -/
namespace Fpt.MilneDuality
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.MilneCasselsTate
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0) (n : ℕ)
local notation "WC" => HOne (geometricCoboundary (shortModel a b))

abbrev shaKummerKernel := ((kummerObstruction a b ha n).comp (shaGroup a b).subtype).ker

private theorem division_exists (x : shaKummerKernel (b := b) ha n) :
    ∃ y : WC, (2^n : ℕ) • y = x.val.val :=
  (kummerObstruction_eq_zero_iff a b ha n _).mp x.property

private def divisionPoint (x : shaKummerKernel (b := b) ha n) : WC := (division_exists ha n x).choose

/-- Local torsion classes of a division point, modulo global torsion. -/
def shaDivisionObstruction : shaKummerKernel (b := b) ha n →+
    _ ⧸ ((nsmulAddMonoidHom (α := WC) (2^n)).ker.map (allLocalizations a b)) :=
  localDivisionHom (allLocalizations a b) (2^n)
    ((shaGroup a b).subtype.comp (shaKummerKernel (b := b) ha n).subtype)
    (divisionPoint (b := b) ha n) (fun x => (division_exists (b := b) ha n x).choose_spec)

theorem shaDivisionObstruction_eq_zero_iff (x : shaKummerKernel (b := b) ha n) :
    shaDivisionObstruction ha n x = 0 ↔ ∃ z : shaGroup a b, (2^n : ℕ) • z = x.val :=
  (sha_divisible_iff_local_obstruction (2^n) a b x.val (division_exists ha n x).choose_spec).symm

theorem sha_division_iff (x : shaGroup a b) :
    (∃ d : shaGroup a b, (2^n : ℕ) • d = x) ↔
      ∃ h : kummerObstruction a b ha n x.val = 0, shaDivisionObstruction ha n ⟨x, h⟩ = 0 := by
  constructor
  · intro divided
    obtain ⟨d, hd⟩ := divided
    have h := (kummerObstruction_eq_zero_iff a b ha n x.val).mpr ⟨d.val, congrArg Subtype.val hd⟩
    exact ⟨h, (shaDivisionObstruction_eq_zero_iff ha n ⟨x, h⟩).mpr ⟨d, hd⟩⟩
  · rintro ⟨h, localZero⟩
    exact (shaDivisionObstruction_eq_zero_iff ha n ⟨x, h⟩).mp localZero

end
end Fpt.MilneDuality
