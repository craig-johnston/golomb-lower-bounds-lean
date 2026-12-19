import Pure15L137C0
import Pure15L137C1
import Pure15L137C296
import Pure15L137C302

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2 : Forces 15 137 2 [1,0,0,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step9 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10⟩, step11⟩, step12⟩, step13⟩, step14⟩, step15⟩, step16⟩, step17⟩, step18⟩, step19⟩, step20⟩, step21⟩, step22⟩
  decide +kernel

end Pure15L137
