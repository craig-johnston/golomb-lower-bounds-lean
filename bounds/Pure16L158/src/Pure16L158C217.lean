import Pure16L158C0
import Pure16L158C34
import Pure16L158C175
import Pure16L158C215
import Pure16L158C216

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step118 : Forces 16 158 6 [1,3,0,0,0,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249⟩, step250⟩, step251⟩, step252⟩, step253⟩, step254⟩, step255⟩, step256⟩, step257⟩, step258⟩, step259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97 : Forces 16 158 5 [1,0,0,0,4,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 13 15 ?_ step146
  decide +kernel

theorem step99 : Forces 16 158 5 [1,0,0,0,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 13 15 ?_ step148
  decide +kernel

theorem step101 : Forces 16 158 5 [1,0,0,0,0,0,0,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 13 15 ?_ step149
  decide +kernel

end Pure16L158
