import Fpt.References.MilneCasselsTate.ThetaHigherTranslation

/-! The half-translation identity used to compare a level 2n theta
commutator with the two-Weil pairing. The two maps are translations by
chosen halves of the two arguments, acting on rational functions. -/
namespace Fpt.MilneCasselsTate.Theta
noncomputable section
variable {K F : Type*} [Field K] [IsSepClosed K] [NeZero (2 : K)] [Field F] [Algebra K F]

private theorem fixes_of_square (τ : F →ₐ[K] F) (a : Fˣ) (c : Kˣ)
    (h : a^2 = Units.map (algebraMap K F).toMonoidHom c) :
    Units.map τ.toRingHom.toMonoidHom a = a := by
  obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq c.val 2
  have eq : a.val^2 = (algebraMap K F b)^2 :=
    (congrArg Units.val h).trans <| (congrArg (algebraMap K F) hb.symm).trans (map_pow _ _ _)
  apply Units.ext
  change τ a.val = a.val
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
  · rw [h,AlgHom.commutes]
  · rw [h,map_neg,AlgHom.commutes]

/-- Write H²=f∘[2] and G²=v∘[2], up to scalars, and let τ be
translation by a half of T. The scalar c in the pulled-back
commutator is then the character τ²H/H. -/
theorem commutator_from_halfTranslations (τ υ : F →ₐ[K] F) (H G : Fˣ) (n : ℕ) (c b : Kˣ)
    (commute : τ (υ G.val) = υ (τ G.val))
    (hcomm : (Units.map τ.toRingHom.toMonoidHom H / H)^2 =
      Units.map (algebraMap K F).toMonoidHom c * ((Units.map υ.toRingHom.toMonoidHom G / G)^n)^2)
    (hprod : (G * Units.map τ.toRingHom.toMonoidHom G)^2 =
      Units.map (algebraMap K F).toMonoidHom b) :
    Units.map τ.toRingHom.toMonoidHom (Units.map τ.toRingHom.toMonoidHom H) / H =
      Units.map (algebraMap K F).toMonoidHom c := by
  let t := Units.map τ.toRingHom.toMonoidHom
  let u := Units.map υ.toRingHom.toMonoidHom
  let i := Units.map (algebraMap K F).toMonoidHom
  let r := t H/H
  let s := (u G/G)^n
  have sq : (r/s)^2 = i c := (div_pow r s 2).trans <|
    (congrArg (· / s^2) hcomm).trans (mul_div_cancel_right _ _)
  have fixed : t (r/s) = r/s := fixes_of_square τ _ c sq
  have stable : u (G*t G) = G*t G := fixes_of_square υ _ b hprod
  have tu : t (u G) = u (t G) := Units.ext commute
  have ss : s * t s = 1 := by
    change (u G/G)^n * t ((u G/G)^n) = 1
    rw [map_pow,map_div,tu,← mul_pow,div_mul_div_comm,←map_mul,stable,div_self',one_pow]
  have rr : r * t r = i c := by
    have decomp : r = (r/s)*s := (div_mul_cancel _ _).symm
    calc
      r*t r = ((r/s)*s)*t ((r/s)*s) := congrArg (fun x => x*t x) decomp
      _ = (r/s)^2 * (s*t s) := by rw [map_mul,fixed,pow_two]; ac_rfl
      _ = i c := by rw [sq,ss,mul_one]
  exact (show t (t H)/H = r*t r by dsimp only [r]; rw [map_div,div_mul_div_cancel']).trans rr

end
end Fpt.MilneCasselsTate.Theta
