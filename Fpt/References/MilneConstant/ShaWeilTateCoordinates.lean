import Fpt.References.MilneConstant.ShaWeilCoordinates
import Fpt.References.MilneConstant.ShaTateLinearity
import Fpt.References.MilneGoodReduction.GeometricHalving
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Compatibility

/-! The finite Weil coordinates give the canonical map from elliptic Tate
points into the inverse limit of dual torsion groups. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup TauCeti.Isogeny

variable {k : Type} [Field k]

private theorem rootIndex_reduce {m N d : ℕ} [NeZero m] [NeZero N] (div : m ∣ N)
    {ξ η : kˣ} (prim : IsPrimitiveRoot ξ N) (low : IsPrimitiveRoot η m) (power : ξ^d = η)
    (x : Additive (rootsOfUnity N k)) (y : Additive (rootsOfUnity m k))
    (lower : (x.toMul : kˣ)^d = y.toMul.val) :
    rootIndex low y = ZMod.castHom div (ZMod m) (rootIndex prim x) := by
  have h : η ^ (rootIndex low y).val = η ^ (rootIndex prim x).val := by
    rw [rootIndex_spec, ← lower, ← rootIndex_spec prim x, ← power, ← pow_mul, ← pow_mul,
      Nat.mul_comm]
  have eq := pow_eq_pow_iff_modEq.mp h
  rw [← low.eq_orderOf] at eq
  have val := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  rw [ZMod.natCast_zmod_val] at val
  exact val.trans (ZMod.cast_eq_val _).symm

variable [DecidableEq k] [IsSepClosed k] (W : WeierstrassCurve k) [W.IsElliptic] (h2 : (2:k) ≠ 0)
  (ζ : (n : ℕ) → rootsOfUnity (2^n) k) (prim : ∀ n, IsPrimitiveRoot (ζ n:kˣ) (2^n))
  (square : ∀ n, (ζ (n+1):kˣ)^2 = (ζ n:kˣ))
local notation "E" => W.toAffine.Point

private theorem weilCoordinate_reduce {m N d : ℕ} [NeZero m] [NeZero N]
    (hm : (m:k) ≠ 0) (hN : (N:k) ≠ 0) (prod : m*d = N)
    {ξ η : kˣ} (prim : IsPrimitiveRoot ξ N) (low : IsPrimitiveRoot η m) (power : ξ^d = η)
    (a b : Submodule.torsionBy ℤ (E) (N:ℤ)) (a' b' : Submodule.torsionBy ℤ (E) (m:ℤ))
    (ha : a'.val = d • a.val) (hb : b'.val = d • b.val) (div : m ∣ N) :
    weilCoordinate W hm low b' a' = ZMod.castHom div (ZMod m) (weilCoordinate W hN prim b a) := by
  have pair := coe_weilPairing_pow_eq_coe_weilPairing_nsmul W hN hm prod (S:=a) (T:=b) (S':=a') (T':=b') ha hb
  exact rootIndex_reduce div prim low power (weilPairing W N hN a b) (weilPairing W m hm a' b') pair

def weilTorsionLevel (n : ℕ) : JacobianTate.torsion (E) n →+
    Submodule.torsionBy ℤ (E) ((2^n:ℕ):ℤ) where
  toFun x := ⟨x.1,by
    change ((2^n:ℕ):ℤ) • x.1 = 0
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (show (2:ℤ)^n • x.1 = 0 from x.2)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev WeilTorsionMaps (A : Type) [AddCommGroup A] :=
  (n : ℕ) → JacobianTate.torsion A n →+ Submodule.torsionBy ℤ (E) ((2^n:ℕ):ℤ)

variable {A : Type} [AddCommGroup A]
  (levels : WeilTorsionMaps W A)
  (compatible : ∀ n x, (levels n (doubleTorsion n x)).val = (2:ℕ) • (levels (n+1) x).val)

private def systemLevel (W : WeierstrassCurve k) [W.IsElliptic] (h2 : (2:k) ≠ 0)
    (ζ : (n : ℕ) → rootsOfUnity (2^n) k) (prim : ∀ n, IsPrimitiveRoot (ζ n:kˣ) (2^n))
    (pointMapAtLevel : WeilTorsionMaps W A) (t : tateModule 2 W.toAffine.Point) (n : ℕ) :
    JacobianTate.torsion A n →+ ZMod (2^n) := by
  let c := weilCoordinate W (N:=2^n) (by simpa using pow_ne_zero n h2) (prim n)
    (weilTorsionLevel W n (tateModule.coordTorsion t n))
  exact c.comp (pointMapAtLevel n)

include square compatible in
private theorem systemLevel_reduce (t : tateModule 2 (E)) (n : ℕ) (x : JacobianTate.torsion A (n+1)) :
    systemLevel W h2 ζ prim levels t n (doubleTorsion n x) = ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2^n))
      (systemLevel W h2 ζ prim levels t (n+1) x) := by
  have reduction := weilCoordinate_reduce W (m:=2^n) (N:=2^(n+1)) (d:=2)
    (by simpa using pow_ne_zero n h2) (by simpa using pow_ne_zero (n+1) h2)
    (pow_succ 2 n).symm (prim (n+1)) (prim n) (square n)
    (levels (n+1) x) (weilTorsionLevel W (n+1) (tateModule.coordTorsion t (n+1)))
    (levels n (doubleTorsion n x)) (weilTorsionLevel W n (tateModule.coordTorsion t n))
    (compatible n x) ((tateModule.zsmul_coe_succ t n).symm.trans (natCast_zsmul _ 2))
    (pow_dvd_pow 2 (Nat.le_succ n))
  exact reduction

private theorem systemLevel_add (x y : tateModule 2 (E)) (n : ℕ) (u : JacobianTate.torsion A n) :
    systemLevel W h2 ζ prim levels (x+y) n u =
      systemLevel W h2 ζ prim levels x n u + systemLevel W h2 ζ prim levels y n u := by
  let c := (rootIndex (prim n)).toAddMonoidHom.comp
    (weilPairing W (2^n) (by simpa using pow_ne_zero n h2) (levels n u))
  let d : tateModule 2 (E) →+ JacobianTate.torsion (E) n :=
    AddMonoidHom.mk' (fun t => tateModule.coordTorsion t n) (fun _ _ => rfl)
  exact map_add (c.comp ((weilTorsionLevel W n).comp d)) x y

/-- The finite scalar evaluations are exactly the Weil coordinates in the two
elliptic torsion points of the same level. The maps `levels` may identify
the elliptic torsion of a larger arithmetic field with the constant torsion. -/
def weilTateDual : tateModule 2 (E) →+ dyadicDual A := AddMonoidHom.mk' (fun t : tateModule 2 (E) =>
  ⟨systemLevel W h2 ζ prim levels t,systemLevel_reduce W h2 ζ prim square levels compatible t⟩)
  (fun x y => Subtype.ext (funext fun n => AddMonoidHom.ext (systemLevel_add W h2 ζ prim levels x y n)))

/-- Integral elliptic-to-Picard monodromy obtained by evaluating an arithmetic
dual-coordinate map on Weil characters. This construction keeps its original
finite coordinates, even when the target is the descended Jacobian. -/
def weilMonodromyLinear {B : Type*} [AddCommGroup B] (P : dyadicDual A →+ tateModule 2 B) :
    tateModule 2 (E) →ₗ[ℤ_[2]] tateModule 2 B :=
  linearOfAddTate (P.comp (weilTateDual W h2 ζ prim square levels compatible))

theorem weilMonodromyLinear_coord {B : Type*} [AddCommGroup B] (P : dyadicDual A →+ tateModule 2 B)
    (u : tateModule 2 (E)) (n : ℕ) :
    (weilMonodromyLinear W h2 ζ prim square levels compatible P u).1 n =
      (P (weilTateDual W h2 ζ prim square levels compatible u)).1 n :=
  rfl

theorem weilTateDual_coord (u : tateModule 2 (E)) (n : ℕ) (x : JacobianTate.torsion A n) :
    (weilTateDual W h2 ζ prim square levels compatible u).1 n x =
      weilCoordinate W (by simpa using pow_ne_zero n h2) (prim n)
        (weilTorsionLevel W n (tateModule.coordTorsion u n)) (levels n x) := rfl

variable [CharP k 3]
include h2 in
/-- Every finite Weil test point occurs as a coordinate of the integral
elliptic Tate module, including the trivial zeroth level. -/
theorem exists_coordWeilTorsion (n : ℕ) (T : Submodule.torsionBy ℤ (E) ((2^n:ℕ):ℤ)) :
    ∃ u : tateModule 2 (E), weilTorsionLevel W n (tateModule.coordTorsion u n) = T := by
  let : NeZero (2:k) := ⟨h2⟩
  have div (j : ℕ) (y : E) (_ : (2:ℤ)^j • y = 0) : ∃ z, (2:ℤ) • z = y := by
    obtain ⟨z,hz⟩ := Fpt.MilneGoodReduction.doubling_surjective W y
    exact ⟨z,(natCast_zsmul z 2).trans hz⟩
  let x : JacobianTate.torsion (E) n := ⟨T.val, by
    change (2:ℤ)^n • T.val = 0
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (show ((2^n:ℕ):ℤ) • T.val = 0 from T.2)⟩
  obtain ⟨u,hu⟩ := tateModule.exists_coordTorsion_eq div n x
  exact ⟨u,by rw [hu]; rfl⟩

/-- Testing the integral Weil map on all Tate points detects each individual
finite elliptic coordinate of the arithmetic cocycle. -/
theorem weilTateDual_detect (n : ℕ) {x y : JacobianTate.torsion A n}
    (eq : ∀ u, (weilTateDual W h2 ζ prim square levels compatible u).1 n x =
      (weilTateDual W h2 ζ prim square levels compatible u).1 n y) :
    levels n x = levels n y := by
  apply weilCoordinate_detect W (by simpa using pow_ne_zero n h2) (prim n)
  intro T
  obtain ⟨u,rfl⟩ := exists_coordWeilTorsion W h2 n T
  exact eq u

end
end Fpt.MilneConstant.ShaTate
