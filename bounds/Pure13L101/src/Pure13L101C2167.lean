import Pure13L101C0
import Pure13L101C1
import Pure13L101C2162
import Pure13L101C2164
import Pure13L101C2166

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 13 g → gapSum g 0 12 < 101 →
    Required g ∨ Required (revG 13 g) := by
  refine orient (n := 13) (L := 101) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 13 g → Required g → 101 ≤ gapSum g 0 12) :
    LowerBound 13 101 := by
  refine lowerBound_of_golombGapLowerBound (n := 13) (L := 101) (by decide) ?_
  intro g hg
  by_cases h : 101 ≤ gapSum g 0 12
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 12 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_13 : LowerBound 13 101 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_13

end Pure13L101
