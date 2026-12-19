import Pure16L158C0
import Pure16L158C1
import Pure16L158C220

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2 : Forces 16 158 2 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step10 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11⟩, step12⟩, step13⟩, step14⟩, step15⟩, step16⟩, step17⟩, step18⟩, step19⟩, step20⟩, step21⟩, step22⟩, step23⟩, step24⟩
  decide +kernel

end Pure16L158
