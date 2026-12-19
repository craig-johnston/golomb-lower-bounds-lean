import Pure15L137C0
import Pure15L137C59
import Pure15L137C296
import Pure15L137C297
import Pure15L137C298

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step214 : Forces 15 137 6 [1,3,0,0,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step451⟩, step452⟩, step453⟩, step454⟩, step455⟩, step456⟩, step457⟩, step458⟩, step459⟩, step460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179 : Forces 15 137 5 [1,0,0,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 12 14 ?_ step288
  decide +kernel

theorem step180 : Forces 15 137 5 [1,0,0,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 12 14 ?_ step289
  decide +kernel

theorem step181 : Forces 15 137 5 [1,0,0,0,0,0,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 12 14 ?_ step290
  decide +kernel

theorem step182 : Forces 15 137 5 [1,0,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 12 14 ?_ step291
  decide +kernel

theorem step183 : Forces 15 137 5 [1,0,0,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 12 14 ?_ step292
  decide +kernel

end Pure15L137
