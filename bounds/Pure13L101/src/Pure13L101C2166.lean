import Pure13L101C0
import Pure13L101C1
import Pure13L101C1732
import Pure13L101C1855
import Pure13L101C1856
import Pure13L101C1860
import Pure13L101C2159
import Pure13L101C2160
import Pure13L101C2162
import Pure13L101C2163
import Pure13L101C2164
import Pure13L101C2165

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2 : Forces 13 101 2 [1,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step8 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9⟩, step10⟩, step11⟩, step12⟩, step13⟩, step14⟩, step15⟩, step16⟩, step17⟩, step18⟩, step19⟩
  decide +kernel

theorem step3 : Forces 13 101 2 [0,1,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step20 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step21⟩, True.intro⟩, step22⟩, step23⟩, step24⟩, step25⟩, step26⟩, step27⟩, step28⟩, step29⟩, step30⟩, step31⟩
  decide +kernel

end Pure13L101
