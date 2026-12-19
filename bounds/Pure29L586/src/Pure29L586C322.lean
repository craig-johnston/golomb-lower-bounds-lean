import Pure29L586C0
import Pure29L586C1
import Pure29L586C305
import Pure29L586C321

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure29L586
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 29 g → gapSum g 0 28 < 586 →
    Required g ∨ Required (revG 29 g) := by
  refine orient (n := 29) (L := 586) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩, step8⟩, step9⟩, step10⟩, step11⟩, step12⟩, step13⟩, step14⟩, step15⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 29 g → Required g → 586 ≤ gapSum g 0 28) :
    LowerBound 29 586 := by
  refine lowerBound_of_golombGapLowerBound (n := 29) (L := 586) (by decide) ?_
  intro g hg
  by_cases h : 586 ≤ gapSum g 0 28
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 28 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_29 : LowerBound 29 586 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_29

end Pure29L586
