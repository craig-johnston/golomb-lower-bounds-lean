import Pure20L259C0
import Pure20L259C1
import Pure20L259C364
import Pure20L259C378

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem force : ∀ g, IsGolombGaps 20 g → gapSum g 0 19 < 259 →
    Required g ∨ Required (revG 20 g) := by
  refine orient (n := 20) (L := 259) (P := Required) ?_ step1 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step2⟩, step3⟩, step4⟩, step5⟩, step6⟩, step7⟩, step8⟩, step9⟩, step10⟩, step11⟩
  decide +kernel

theorem lower_if (last : ∀ g, IsGolombGaps 20 g → Required g → 259 ≤ gapSum g 0 19) :
    LowerBound 20 259 := by
  refine lowerBound_of_golombGapLowerBound (n := 20) (L := 259) (by decide) ?_
  intro g hg
  by_cases h : 259 ≤ gapSum g 0 19
  · exact h
  · rcases force g hg (Nat.lt_of_not_le h) with a | a
    · exact last g hg a
    · have b := last _ (isGolombGaps_revG hg) a
      rw [gapSum_revG g 0 19 (by decide)] at b
      exact b

#print axioms force
#print axioms lower_if

theorem lower_20 : LowerBound 20 259 :=
  lower_if (fun _ _ impossible => False.elim impossible)

#print axioms lower_20

end Pure20L259
