import Pure15L137C0
import Pure15L137C3
import Pure15L137C245
import Pure15L137C246
import Pure15L137C248
import Pure15L137C253
import Pure15L137C295
import Pure15L137C297
import Pure15L137C298
import Pure15L137C300
import Pure15L137C301

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22 : Forces 15 137 3 [1,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step51 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step52⟩, step53⟩, step54⟩, step55⟩, step56⟩, step57⟩, step58⟩, step59⟩, step60⟩, step61⟩, step62⟩, step63⟩, True.intro⟩
  decide +kernel

end Pure15L137
