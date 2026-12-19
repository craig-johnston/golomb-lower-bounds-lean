import Pure17L181C0
import Pure17L181C1143
import Pure17L181C1202
import Pure17L181C1206
import Pure17L181C1207
import Pure17L181C1312
import Pure17L181C1316

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step630 : Forces 17 181 7 [1,3,0,0,0,0,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine advance 14 16 ?_ step1261
  decide +kernel

theorem step426 : Forces 17 181 6 [1,0,4,0,0,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step698⟩, True.intro⟩, step699⟩, step700⟩, step701⟩, step702⟩, step703⟩, step704⟩, step705⟩, step706⟩, step707⟩, step708⟩, step709⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
