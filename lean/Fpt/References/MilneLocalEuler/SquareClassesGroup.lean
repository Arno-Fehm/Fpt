import Fpt.References.MilneLocalEuler.SquareClasses
import Mathlib.Data.ZMod.Basic

/-! Splitting the valuation group off the units before taking square classes. -/

namespace Fpt.MilneLocalEuler
noncomputable section

variable {G U : Type*} [CommGroup G] [CommGroup U]

def modSquaresCongr (e : U ≃* G) : modSquares U ≃* modSquares G := by
  apply QuotientGroup.congr _ _ e
  ext g
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨e u, (map_pow e u 2).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(e.symm x)^2,⟨e.symm x,rfl⟩, by simp⟩

private def modSquaresProduct : modSquares (U × G) ≃* modSquares U × modSquares G := by
  refine (QuotientGroup.quotientMulEquivOfEq ?_).trans (QuotientGroup.prodMulEquiv _ _)
  ext v
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨y.1,rfl⟩,⟨y.2,rfl⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨g,hg⟩⟩
    exact ⟨(u,g),Prod.ext hu hg⟩

private def parity : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

private theorem card_modSquares_int : Nat.card (modSquares (Multiplicative ℤ)) = 2 := by
  have onto : Function.Surjective parity := fun z => ZMod.intCast_surjective z.toAdd
  have hker : (powMonoidHom 2 : Multiplicative ℤ →* _).range = parity.ker := by
    ext n
    change (∃ x : Multiplicative ℤ, x ^ 2 = n) ↔ (n.toAdd : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.toAdd,by simp [nsmul_eq_mul]⟩
    · rintro ⟨x,h⟩
      refine ⟨Multiplicative.ofAdd x,Multiplicative.toAdd.injective ?_⟩
      simpa [nsmul_eq_mul] using h.symm
  exact (Nat.card_congr (QuotientGroup.liftEquiv _ onto hker).toEquiv).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))

/-- Splitting a surjective integer valuation by the powers of a uniformizer
identifies the square-class count with twice that of its unit group. -/
theorem card_modSquares_split (i : U →* G) (ord : G →* Multiplicative ℤ) (π : G)
    (vi : ∀ u, ord (i u) = 1) (hi : Function.Injective i)
    (units : ∀ x, ord x = 1 → x ∈ i.range) (vπ : ord π = Multiplicative.ofAdd 1) :
    Nat.card (modSquares G) = Nat.card (modSquares U) * 2 := by
  let s := zpowersHom G π
  have section_ord (n : Multiplicative ℤ) : ord (s n) = n := by
    apply Multiplicative.toAdd.injective
    simp [s,map_zpow,vπ]
  let f : U × Multiplicative ℤ →* G :=
    (i.comp (MonoidHom.fst _ _)) * (s.comp (MonoidHom.snd _ _))
  have hf (w : U × Multiplicative ℤ) : f w = i w.1 * s w.2 := rfl
  have v_f (w : U × Multiplicative ℤ) : ord (f w) = w.2 := by rw [hf,map_mul,vi,one_mul,section_ord]
  have hinj : Function.Injective f := by
    rintro ⟨u,n⟩ ⟨y,m⟩ he
    have hn : n=m := (v_f _).symm.trans ((congrArg ord he).trans (v_f _))
    subst m
    exact Prod.ext (hi (mul_right_cancel (show i u * s n = i y * s n from he))) rfl
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨u,hu⟩ := units (x / s (ord x)) (by simp [section_ord])
    exact ⟨(u,ord x), by simp [hf,hu]⟩
  let e := (modSquaresCongr (MulEquiv.ofBijective f ⟨hinj,hsurj⟩).symm).trans modSquaresProduct
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_modSquares_int]

end
end Fpt.MilneLocalEuler
