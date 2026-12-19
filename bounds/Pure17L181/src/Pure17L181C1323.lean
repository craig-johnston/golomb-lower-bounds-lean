import Pure17L181C0
import Pure17L181C1
import Pure17L181C1309
import Pure17L181C1322

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 17 g → gapSum g 0 16 < 181 →
    Required g ∨ Required (revG 17 g) := by
  refine orient (n := 17) (L := 181) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩, step8⟩, step9⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 17 g → Required g → 181 ≤ gapSum g 0 16) :
    LowerBound 17 181 := by
  refine lowerBound_of_golombGapLowerBound (n := 17) (L := 181) (by decide) ?_
  intro g hg
  by_cases h : 181 ≤ gapSum g 0 16
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 16 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_17 : LowerBound 17 181 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_17

end Pure17L181
