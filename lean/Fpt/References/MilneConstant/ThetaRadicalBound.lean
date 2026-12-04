import WeilConjectures.GroupTheory.TateModule
import Mathlib.GroupTheory.OrderOfElement

/-! A bound on the radical of a restricted commutator pairing, and its
consequence for a compatible system of torsion points. -/
namespace Fpt.MilneConstant

open AddCommGroup
variable {G U : Type*} [CommGroup G] [CommGroup U]

/-- Restricting a nondegenerate pairing to a subgroup gives a radical
annihilated by the subgroup index. -/
theorem pow_index_eq_one_of_pairing_radical (b : G →* G →* U)
    (faithful : Function.Injective b) (H : Subgroup G) {x : G}
    (radical : ∀ y ∈ H, b x y = 1) : x ^ H.index = 1 := by
  apply faithful
  ext y
  simpa only [map_pow, MonoidHom.pow_apply, map_one, MonoidHom.one_apply]
    using radical (y ^ H.index) (H.pow_index_mem y)

/-- If the indices in the full stabilizers divide a fixed positive integer,
a Tate vector in the radical at every level is zero. -/
theorem tate_eq_zero_of_pairing_radical {ℓ : ℕ} [Fact ℓ.Prime]
    (K : ℕ → Subgroup G) (H : ∀ n, Subgroup (K n))
    (b : ∀ n, K n →* K n →* U) (faithful : ∀ n, Function.Injective (b n))
    (d : ℕ) (hd : d ≠ 0) (index : ∀ n, (H n).index ∣ d)
    (t : tateModule ℓ (Additive G)) (mem : ∀ n, (t.val n).toMul ∈ K n)
    (radical : ∀ n y, y ∈ H n → b n ⟨(t.val n).toMul, mem n⟩ y = 1) : t = 0 := by
  have killed : d • t = 0 := by
    apply Subtype.ext
    funext n
    change d • t.val n = 0
    apply Additive.toMul.injective
    change (t.val n).toMul ^ d = 1
    obtain ⟨c, hc⟩ := index n
    have h := pow_index_eq_one_of_pairing_radical (b n) (faithful n) (H n) (radical n)
    have h' : (t.val n).toMul ^ (H n).index = 1 := congrArg Subtype.val h
    rw [hc, pow_mul, h', one_pow]
  have killed' : (d : ℤ_[ℓ]) • t = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using killed
  exact (smul_eq_zero.mp killed').resolve_left (Nat.cast_ne_zero.mpr hd)

end Fpt.MilneConstant
