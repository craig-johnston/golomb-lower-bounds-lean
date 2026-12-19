import Pure15L137C0
import Pure15L137C3
import Pure15L137C4
import Pure15L137C55
import Pure15L137C253
import Pure15L137C254
import Pure15L137C293
import Pure15L137C295
import Pure15L137C298
import Pure15L137C299

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step102 : Forces 15 137 5 [1,3,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204⟩, step205⟩, step206⟩, step207⟩, step208⟩, step209⟩, step210⟩, step211⟩, step212⟩, step213⟩, step214⟩, True.intro⟩
  decide +kernel

theorem step63 : Forces 15 137 4 [1,0,0,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step176⟩, step177⟩, step178⟩, step179⟩, step180⟩, step181⟩, step182⟩, step183⟩, step184⟩, step185⟩, step186⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
