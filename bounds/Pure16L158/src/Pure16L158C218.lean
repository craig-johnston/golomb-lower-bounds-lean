import Pure16L158C0
import Pure16L158C1
import Pure16L158C14
import Pure16L158C30
import Pure16L158C187
import Pure16L158C188
import Pure16L158C202
import Pure16L158C212
import Pure16L158C214
import Pure16L158C216
import Pure16L158C217

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66 : Forces 16 158 5 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107⟩, step108⟩, step109⟩, step110⟩, step111⟩, step112⟩, step113⟩, step114⟩, step115⟩, step116⟩, step117⟩, step118⟩, True.intro⟩
  decide +kernel

theorem step52 : Forces 16 158 4 [1,0,0,0,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step93 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step94⟩, step95⟩, step96⟩, step97⟩, step98⟩, step99⟩, step100⟩, step101⟩, step102⟩, step103⟩, step104⟩, step105⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
