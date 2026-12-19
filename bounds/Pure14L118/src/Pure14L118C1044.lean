import Pure14L118C0
import Pure14L118C1
import Pure14L118C1035
import Pure14L118C1043

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 14 g → gapSum g 0 13 < 118 →
    Required g ∨ Required (revG 14 g) := by
  refine orient (n := 14) (L := 118) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩, step8⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 14 g → Required g → 118 ≤ gapSum g 0 13) :
    LowerBound 14 118 := by
  refine lowerBound_of_golombGapLowerBound (n := 14) (L := 118) (by decide) ?_
  intro g hg
  by_cases h : 118 ≤ gapSum g 0 13
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 13 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_14 : LowerBound 14 118 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_14

end Pure14L118
