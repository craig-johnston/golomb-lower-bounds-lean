import Pure14L118C0
import Pure14L118C1
import Pure14L118C32
import Pure14L118C45
import Pure14L118C61
import Pure14L118C962
import Pure14L118C963
import Pure14L118C1036
import Pure14L118C1038
import Pure14L118C1040
import Pure14L118C1041
import Pure14L118C1042

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2 : Forces 14 118 2 [1,0,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step9 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10⟩, step11⟩, step12⟩, step13⟩, step14⟩, step15⟩, step16⟩, step17⟩, step18⟩, step19⟩, step20⟩, step21⟩
  decide +kernel

theorem step3 : Forces 14 118 2 [0,1,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step22 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step23⟩, True.intro⟩, step24⟩, step25⟩, step26⟩, step27⟩, step28⟩, step29⟩, step30⟩, step31⟩, step32⟩, step33⟩, step34⟩
  decide +kernel

end Pure14L118
