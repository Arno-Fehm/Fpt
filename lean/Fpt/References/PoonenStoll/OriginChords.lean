import Fpt.References.PoonenStoll.OriginDivisor

/-! The elementary chord divisors `[P]+[Q]−[P+Q]−[O]` generate the kernel
of the Abel map on degree-zero divisors. Thus comparison of two homomorphisms
on all principal point-supported divisors only requires the chord divisors. -/

namespace Fpt.PoonenStoll.Divisor
noncomputable section
open Fpt.Kummer
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : cocycles G A)

def chord (P Q : A) : (abelMap z).ker :=
  ⟨⟨point z P + point z Q - point z (P + Q) - point z 0, by
    change degree z (_ - _) = 0
    simp⟩, by
    change abelSum z (_ - _) = 0
    simp⟩

/-- Subtract the unique divisor in the form `[S] + (d−1)[O]` with the
same degree and Abel sum. -/
private def remainder (D : Divisors z) : (abelMap z).ker :=
  ⟨⟨D - (point z (abelSum z D) - point z 0) - degree z D • point z 0, by
    change degree z (_ - _) = 0
    simp⟩, by
    change abelSum z (_ - _) = 0
    simp⟩

private theorem remainder_zero : remainder z 0 = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change (0 : Divisors z) - (point z (abelSum z 0) - point z 0) - degree z 0 • point z 0 = 0
  simp

private theorem remainder_point (P : A) : remainder z (point z P) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change point z P - (point z (abelSum z (point z P)) - point z 0) -
    degree z (point z P) • point z 0 = 0
  simp

private theorem remainder_add (D E : Divisors z) :
    remainder z (D + E) = remainder z D + remainder z E + chord z (abelSum z D) (abelSum z E) := by
  apply Subtype.ext
  apply Subtype.ext
  change (D + E) - (point z (abelSum z (D + E)) - point z 0) - degree z (D + E) • point z 0 =
    (D - (point z (abelSum z D) - point z 0) - degree z D • point z 0) +
    (E - (point z (abelSum z E) - point z 0) - degree z E • point z 0) +
    (point z (abelSum z D) + point z (abelSum z E) - point z (abelSum z D + abelSum z E) - point z 0)
  rw [map_add, map_add, add_zsmul]
  abel

/-- Chord divisors suffice to prove subgroup membership for every principal
point-supported divisor, with no restriction on the coefficient field. -/
theorem principal_mem_of_chords (S : AddSubgroup (abelMap z).ker)
    (h : ∀ P Q, chord z P Q ∈ S) (D : (abelMap z).ker) : D ∈ S := by
  have hr (E : Divisors z) : remainder z E ∈ S := by
    induction E using FreeAbelianGroup.induction_on with
    | zero => exact (congrArg (· ∈ S) (remainder_zero z)).mpr S.zero_mem
    | of P => rw [show remainder z (FreeAbelianGroup.of P) = 0 from remainder_point z P]; exact S.zero_mem
    | neg P _ =>
      have he : remainder z (-point z P) + chord z P (-P) = 0 := by
        simpa only [add_neg_cancel, remainder_zero, remainder_point, zero_add, map_neg, abelSum_point]
          using (remainder_add z (point z P) (-point z P)).symm
      rw [show remainder z (-FreeAbelianGroup.of P) = -chord z P (-P) from
        eq_neg_of_add_eq_zero_left he]
      exact S.neg_mem (h _ _)
    | add D E hD hE =>
      exact (congrArg (· ∈ S) (remainder_add z D E)).mpr (S.add_mem (S.add_mem hD hE) (h _ _))
  have he : remainder z D.val.val = D := by
    apply Subtype.ext
    apply Subtype.ext
    change D.val.val - (point z (abelSum z D.val.val) - point z 0) - degree z D.val.val • point z 0 = _
    rw [show abelSum z D.val.val = 0 from D.property, show degree z D.val.val = 0 from D.val.property]
    simp
  exact he ▸ hr D.val.val

theorem principal_hom_ext {B : Type*} [AddCommGroup B] (f g : (abelMap z).ker →+ B)
    (h : ∀ P Q, f (chord z P Q) = g (chord z P Q)) : f = g := by
  ext D
  exact principal_mem_of_chords z (f.eqLocus g) h D

end
end Fpt.PoonenStoll.Divisor
