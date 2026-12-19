import Pure15L137C0
import Pure15L137C1
import Pure15L137C294
import Pure15L137C303

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 15 g → gapSum g 0 14 < 137 →
    Required g ∨ Required (revG 15 g) := by
  refine orient (n := 15) (L := 137) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩, step8⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 15 g → Required g → 137 ≤ gapSum g 0 14) :
    LowerBound 15 137 := by
  refine lowerBound_of_golombGapLowerBound (n := 15) (L := 137) (by decide) ?_
  intro g hg
  by_cases h : 137 ≤ gapSum g 0 14
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 14 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_15 : LowerBound 15 137 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_15

end Pure15L137
