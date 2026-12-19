import Pure20L259C0
import Pure20L259C1
import Pure20L259C2
import Pure20L259C377

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2 : Forces 20 259 2 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step12 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13⟩, step14⟩, step15⟩, step16⟩, step17⟩, step18⟩, step19⟩, step20⟩, step21⟩, step22⟩, step23⟩, step24⟩, step25⟩, step26⟩, step27⟩, step28⟩, step29⟩, step30⟩
  decide +kernel

end Pure20L259
