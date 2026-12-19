import Pure14L118C0
import Pure14L118C61
import Pure14L118C71
import Pure14L118C72
import Pure14L118C160
import Pure14L118C963
import Pure14L118C1035
import Pure14L118C1037
import Pure14L118C1039
import Pure14L118C1040
import Pure14L118C1041

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20 : Forces 14 118 3 [1,0,0,0,0,0,0,0,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121⟩, step122⟩, step123⟩, step124⟩, step125⟩, step126⟩, step127⟩, step128⟩, step129⟩, step130⟩, True.intro⟩, step131⟩
  decide +kernel

theorem step21 : Forces 14 118 3 [1,0,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133⟩, step134⟩, step135⟩, step136⟩, step137⟩, step138⟩, step139⟩, step140⟩, step141⟩, step142⟩, step143⟩, True.intro⟩
  decide +kernel

theorem step34 : Forces 14 118 3 [0,1,0,0,0,0,0,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step146⟩, True.intro⟩, step147⟩, step148⟩, step149⟩, step150⟩, step151⟩, step152⟩, step153⟩, step154⟩, step155⟩, step156⟩, True.intro⟩
  decide +kernel

end Pure14L118
