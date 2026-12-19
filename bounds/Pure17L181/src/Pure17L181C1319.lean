import Pure17L181C0
import Pure17L181C3
import Pure17L181C132
import Pure17L181C1143
import Pure17L181C1207
import Pure17L181C1308
import Pure17L181C1314
import Pure17L181C1315
import Pure17L181C1316
import Pure17L181C1318

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step117 : Forces 17 181 5 [1,3,0,0,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291⟩, step292⟩, step293⟩, step294⟩, step295⟩, step296⟩, step297⟩, step298⟩, step299⟩, step300⟩, step301⟩, step302⟩, step303⟩, True.intro⟩
  decide +kernel

theorem step72 : Forces 17 181 4 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step259⟩, step260⟩, step261⟩, step262⟩, step263⟩, step264⟩, step265⟩, step266⟩, step267⟩, step268⟩, step269⟩, step270⟩, step271⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
