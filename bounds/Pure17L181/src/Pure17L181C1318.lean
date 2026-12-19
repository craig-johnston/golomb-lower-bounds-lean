import Pure17L181C0
import Pure17L181C193
import Pure17L181C1312
import Pure17L181C1313
import Pure17L181C1314
import Pure17L181C1316
import Pure17L181C1317

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step303 : Forces 17 181 6 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step619⟩, step620⟩, step621⟩, step622⟩, step623⟩, step624⟩, step625⟩, step626⟩, step627⟩, step628⟩, step629⟩, step630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260 : Forces 17 181 5 [1,0,4,0,0,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 14 16 ?_ step426
  decide +kernel

end Pure17L181
