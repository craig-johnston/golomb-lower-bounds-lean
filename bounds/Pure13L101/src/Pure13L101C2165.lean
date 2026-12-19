import Pure13L101C0
import Pure13L101C258
import Pure13L101C259
import Pure13L101C260
import Pure13L101C262
import Pure13L101C263
import Pure13L101C304
import Pure13L101C306
import Pure13L101C307
import Pure13L101C309
import Pure13L101C354
import Pure13L101C356
import Pure13L101C357
import Pure13L101C358
import Pure13L101C359
import Pure13L101C405
import Pure13L101C408
import Pure13L101C409
import Pure13L101C411
import Pure13L101C412
import Pure13L101C517
import Pure13L101C629
import Pure13L101C775
import Pure13L101C1881
import Pure13L101C2029
import Pure13L101C2159
import Pure13L101C2161
import Pure13L101C2162
import Pure13L101C2163
import Pure13L101C2164

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12 : Forces 13 101 3 [1,0,0,0,2,0,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step104⟩, step105⟩, step106⟩, True.intro⟩, step107⟩, step108⟩, step109⟩, step110⟩, step111⟩, step112⟩, step113⟩
  decide +kernel

theorem step13 : Forces 13 101 3 [1,0,0,0,0,2,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step115⟩, step116⟩, step117⟩, step118⟩, True.intro⟩, step119⟩, step120⟩, step121⟩, step122⟩, step123⟩, step124⟩
  decide +kernel

theorem step14 : Forces 13 101 3 [1,0,0,0,0,0,2,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step126⟩, step127⟩, step128⟩, step129⟩, step130⟩, True.intro⟩, step131⟩, step132⟩, step133⟩, step134⟩, step135⟩
  decide +kernel

theorem step15 : Forces 13 101 3 [1,0,0,0,0,0,0,2,0,0,0,0] [] Required := by
  refine splitGap ?_ step136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137⟩, step138⟩, step139⟩, step140⟩, step141⟩, step142⟩, True.intro⟩, step143⟩, step144⟩, step145⟩, step146⟩
  decide +kernel

theorem step18 : Forces 13 101 3 [1,0,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step170⟩, step171⟩, step172⟩, step173⟩, step174⟩, step175⟩, step176⟩, step177⟩, step178⟩, True.intro⟩, step179⟩
  decide +kernel

theorem step19 : Forces 13 101 3 [1,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step181⟩, step182⟩, step183⟩, step184⟩, step185⟩, step186⟩, step187⟩, step188⟩, step189⟩, step190⟩, True.intro⟩
  decide +kernel

theorem step31 : Forces 13 101 3 [0,1,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step248⟩, True.intro⟩, step249⟩, step250⟩, step251⟩, step252⟩, step253⟩, step254⟩, step255⟩, step256⟩, step257⟩, True.intro⟩
  decide +kernel

end Pure13L101
