import Pure16L158C0
import Pure16L158C1
import Pure16L158C212
import Pure16L158C221

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 16 g → gapSum g 0 15 < 158 →
    Required g ∨ Required (revG 16 g) := by
  refine orient (n := 16) (L := 158) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩, step8⟩, step9⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 16 g → Required g → 158 ≤ gapSum g 0 15) :
    LowerBound 16 158 := by
  refine lowerBound_of_golombGapLowerBound (n := 16) (L := 158) (by decide) ?_
  intro g hg
  by_cases h : 158 ≤ gapSum g 0 15
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 15 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_16 : LowerBound 16 158 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_16

end Pure16L158
