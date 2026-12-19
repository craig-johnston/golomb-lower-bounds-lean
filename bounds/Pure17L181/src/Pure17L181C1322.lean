import Pure17L181C0
import Pure17L181C1
import Pure17L181C1311
import Pure17L181C1321

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2 : Forces 17 181 2 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step10 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11⟩, step12⟩, step13⟩, step14⟩, step15⟩, step16⟩, step17⟩, step18⟩, step19⟩, step20⟩, step21⟩, step22⟩, step23⟩, step24⟩, step25⟩
  decide +kernel

end Pure17L181
