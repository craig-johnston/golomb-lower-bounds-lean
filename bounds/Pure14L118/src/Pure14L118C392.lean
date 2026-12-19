import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31392 : Forces 14 118 11 [1,3,0,0,0,8,0,0,6,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step31393 : Forces 14 118 11 [1,3,10,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57656 : Forces 14 118 12 [1,3,0,10,0,8,0,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57657 : Forces 14 118 12 [1,3,11,10,0,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139680 : Forces 14 118 14 [1,3,0,10,11,8,0,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step139681 : Forces 14 118 14 [1,3,13,10,11,8,0,0,6,0,5,7,2] [] Required := by
  refine priced 9999 [(593,p 0x1b35492e992730839439c8),(85,p 0xd96a4974c939839ca),(169,p 0xd96a4954c939839ca),(170,p 0xd96a4934c839839ca),(593,p 0xb5289a239cc),(85,p 0x2639ce)] ?_
  decide +kernel

theorem step139682 : Forces 14 118 14 [1,3,0,10,11,8,13,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step139683 : Forces 14 118 14 [1,3,0,10,11,8,0,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139684 : Forces 14 118 14 [1,3,0,10,11,8,0,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step98708 : Forces 14 118 13 [1,3,0,10,11,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139682⟩, step139683⟩, True.intro⟩, step139684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57658 : Forces 14 118 12 [1,3,0,10,11,8,0,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98708
  decide +kernel

theorem step139685 : Forces 14 118 14 [1,3,0,10,0,8,11,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139686 : Forces 14 118 14 [1,3,13,10,0,8,11,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b3149264a0e21061e3148),(2,p 0x14a509420294a)] ?_
  decide +kernel

theorem step175658 : Forces 14 118 16 [1,3,0,10,13,8,11,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175659 : Forces 14 118 16 [1,3,15,10,13,8,11,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step175660 : Forces 14 118 16 [1,3,0,10,13,8,11,15,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175661 : Forces 14 118 16 [1,3,0,10,13,8,11,0,6,15,5,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step165042 : Forces 14 118 15 [1,3,0,10,13,8,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175660⟩, True.intro⟩, step175661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139687 : Forces 14 118 14 [1,3,0,10,13,8,11,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165042
  decide +kernel

theorem step139688 : Forces 14 118 14 [1,3,0,10,0,8,11,13,6,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139689 : Forces 14 118 14 [1,3,0,10,0,8,11,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step98709 : Forces 14 118 13 [1,3,0,10,0,8,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139686⟩, True.intro⟩, step139687⟩, True.intro⟩, True.intro⟩, step139688⟩, True.intro⟩, step139689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57659 : Forces 14 118 12 [1,3,0,10,0,8,11,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98709
  decide +kernel

theorem step139690 : Forces 14 118 14 [1,3,0,10,0,8,0,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139691 : Forces 14 118 14 [1,3,13,10,0,8,0,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175662 : Forces 14 118 16 [1,3,0,10,13,8,0,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step181944 : Forces 14 118 17 [1,3,15,10,13,8,0,11,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step181945 : Forces 14 118 17 [1,3,15,10,13,8,16,11,6,0,5,7,2] [] Required := by
  refine collision 1 5 5 9 41 ?_
  decide +kernel

theorem step181946 : Forces 14 118 17 [1,3,15,10,13,8,0,11,6,16,5,7,2] [] Required := by
  refine collision 1 4 9 12 28 ?_
  decide +kernel

theorem step175663 : Forces 14 118 16 [1,3,15,10,13,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181945⟩, True.intro⟩, True.intro⟩, step181946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175664 : Forces 14 118 16 [1,3,0,10,13,8,15,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step175665 : Forces 14 118 16 [1,3,0,10,13,8,0,11,6,15,5,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step165043 : Forces 14 118 15 [1,3,0,10,13,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175664⟩, True.intro⟩, True.intro⟩, step175665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139692 : Forces 14 118 14 [1,3,0,10,13,8,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165043
  decide +kernel

theorem step175666 : Forces 14 118 16 [1,3,0,10,0,8,13,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step181947 : Forces 14 118 17 [1,3,15,10,0,8,13,11,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0x366a922d4814a3911ca40c51852882942),(2,p 0x36529229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step181948 : Forces 14 118 17 [1,3,15,10,16,8,13,11,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step181949 : Forces 14 118 17 [1,3,15,10,0,8,13,11,6,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175667 : Forces 14 118 16 [1,3,15,10,0,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181950 : Forces 14 118 17 [1,3,0,10,15,8,13,11,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181951 : Forces 14 118 17 [1,3,16,10,15,8,13,11,6,0,5,7,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step181952 : Forces 14 118 17 [1,3,0,10,15,8,13,11,6,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175668 : Forces 14 118 16 [1,3,0,10,15,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175669 : Forces 14 118 16 [1,3,0,10,0,8,13,11,6,15,5,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step165044 : Forces 14 118 15 [1,3,0,10,0,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175667⟩, True.intro⟩, step175668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139693 : Forces 14 118 14 [1,3,0,10,0,8,13,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165044
  decide +kernel

theorem step139694 : Forces 14 118 14 [1,3,0,10,0,8,0,11,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98710 : Forces 14 118 13 [1,3,0,10,0,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139691⟩, True.intro⟩, step139692⟩, True.intro⟩, step139693⟩, True.intro⟩, True.intro⟩, step139694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57660 : Forces 14 118 12 [1,3,0,10,0,8,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98710
  decide +kernel

theorem step57661 : Forces 14 118 12 [1,3,0,10,0,8,0,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step31394 : Forces 14 118 11 [1,3,0,10,0,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57657⟩, True.intro⟩, step57658⟩, True.intro⟩, step57659⟩, step57660⟩, True.intro⟩, step57661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57662 : Forces 14 118 12 [1,3,0,0,10,8,0,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step57663 : Forces 14 118 12 [1,3,11,0,10,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139695 : Forces 14 118 14 [1,3,0,11,10,8,0,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step139696 : Forces 14 118 14 [1,3,13,11,10,8,0,0,6,0,5,7,2] [] Required := by
  refine priced 9999 [(593,p 0x1b35492e992730839439c8),(85,p 0xd96a4974c939839ca),(169,p 0xd96a4954c939839ca),(170,p 0xd96a4934c839839ca),(593,p 0xb5289a239cc),(85,p 0x2639ce)] ?_
  decide +kernel

theorem step139697 : Forces 14 118 14 [1,3,0,11,10,8,13,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step175670 : Forces 14 118 16 [1,3,0,11,10,8,0,13,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175671 : Forces 14 118 16 [1,3,15,11,10,8,0,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181953 : Forces 14 118 17 [1,3,0,11,10,8,15,13,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181954 : Forces 14 118 17 [1,3,16,11,10,8,15,13,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181955 : Forces 14 118 17 [1,3,0,11,10,8,15,13,6,16,5,7,2] [] Required := by
  refine collision 6 8 9 12 28 ?_
  decide +kernel

theorem step175672 : Forces 14 118 16 [1,3,0,11,10,8,15,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175673 : Forces 14 118 16 [1,3,0,11,10,8,0,13,6,15,5,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step165045 : Forces 14 118 15 [1,3,0,11,10,8,0,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175672⟩, True.intro⟩, True.intro⟩, step175673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139698 : Forces 14 118 14 [1,3,0,11,10,8,0,13,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165045
  decide +kernel

theorem step139699 : Forces 14 118 14 [1,3,0,11,10,8,0,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98711 : Forces 14 118 13 [1,3,0,11,10,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139697⟩, step139698⟩, True.intro⟩, step139699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57664 : Forces 14 118 12 [1,3,0,11,10,8,0,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98711
  decide +kernel

theorem step139700 : Forces 14 118 14 [1,3,0,0,10,8,11,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139701 : Forces 14 118 14 [1,3,13,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0xb94a4894202908),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step175674 : Forces 14 118 16 [1,3,0,13,10,8,11,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175675 : Forces 14 118 16 [1,3,15,13,10,8,11,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step181956 : Forces 14 118 17 [1,3,0,13,10,8,11,15,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181957 : Forces 14 118 17 [1,3,16,13,10,8,11,15,6,0,5,7,2] [] Required := by
  refine collision 1 4 6 9 32 ?_
  decide +kernel

theorem step181958 : Forces 14 118 17 [1,3,0,13,10,8,11,15,6,16,5,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step175676 : Forces 14 118 16 [1,3,0,13,10,8,11,15,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175677 : Forces 14 118 16 [1,3,0,13,10,8,11,0,6,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step165046 : Forces 14 118 15 [1,3,0,13,10,8,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175676⟩, True.intro⟩, step175677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139702 : Forces 14 118 14 [1,3,0,13,10,8,11,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165046
  decide +kernel

theorem step139703 : Forces 14 118 14 [1,3,0,0,10,8,11,13,6,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139704 : Forces 14 118 14 [1,3,0,0,10,8,11,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98712 : Forces 14 118 13 [1,3,0,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139701⟩, step139702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139703⟩, True.intro⟩, step139704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57665 : Forces 14 118 12 [1,3,0,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98712
  decide +kernel

theorem step139705 : Forces 14 118 14 [1,3,0,0,10,8,0,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139706 : Forces 14 118 14 [1,3,13,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175678 : Forces 14 118 16 [1,3,0,13,10,8,0,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175679 : Forces 14 118 16 [1,3,15,13,10,8,0,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step175680 : Forces 14 118 16 [1,3,0,13,10,8,15,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step175681 : Forces 14 118 16 [1,3,0,13,10,8,0,11,6,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step165047 : Forces 14 118 15 [1,3,0,13,10,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175680⟩, True.intro⟩, True.intro⟩, step175681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139707 : Forces 14 118 14 [1,3,0,13,10,8,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165047
  decide +kernel

theorem step175682 : Forces 14 118 16 [1,3,0,0,10,8,13,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175683 : Forces 14 118 16 [1,3,15,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step181959 : Forces 14 118 17 [1,3,0,15,10,8,13,11,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181960 : Forces 14 118 17 [1,3,16,15,10,8,13,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 4 7 31 ?_
  decide +kernel

theorem step181961 : Forces 14 118 17 [1,3,0,15,10,8,13,11,6,16,5,7,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step175684 : Forces 14 118 16 [1,3,0,15,10,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175685 : Forces 14 118 16 [1,3,0,0,10,8,13,11,6,15,5,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step165048 : Forces 14 118 15 [1,3,0,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175683⟩, step175684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139708 : Forces 14 118 14 [1,3,0,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165048
  decide +kernel

theorem step139709 : Forces 14 118 14 [1,3,0,0,10,8,0,11,6,13,5,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step98713 : Forces 14 118 13 [1,3,0,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139706⟩, step139707⟩, True.intro⟩, True.intro⟩, step139708⟩, True.intro⟩, True.intro⟩, step139709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57666 : Forces 14 118 12 [1,3,0,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98713
  decide +kernel

theorem step57667 : Forces 14 118 12 [1,3,0,0,10,8,0,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step31395 : Forces 14 118 11 [1,3,0,0,10,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57663⟩, step57664⟩, True.intro⟩, True.intro⟩, step57665⟩, step57666⟩, True.intro⟩, step57667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57668 : Forces 14 118 12 [1,3,0,0,0,8,10,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step57669 : Forces 14 118 12 [1,3,11,0,0,8,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139710 : Forces 14 118 14 [1,3,0,11,0,8,10,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139711 : Forces 14 118 14 [1,3,13,11,0,8,10,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b3149264a0e21061e3148),(2,p 0x14a509420294a)] ?_
  decide +kernel

theorem step175686 : Forces 14 118 16 [1,3,0,11,13,8,10,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175687 : Forces 14 118 16 [1,3,15,11,13,8,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step175688 : Forces 14 118 16 [1,3,0,11,13,8,10,15,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175689 : Forces 14 118 16 [1,3,0,11,13,8,10,0,6,15,5,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step165049 : Forces 14 118 15 [1,3,0,11,13,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175688⟩, True.intro⟩, step175689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139712 : Forces 14 118 14 [1,3,0,11,13,8,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165049
  decide +kernel

theorem step175690 : Forces 14 118 16 [1,3,0,11,0,8,10,13,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175691 : Forces 14 118 16 [1,3,15,11,0,8,10,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step175692 : Forces 14 118 16 [1,3,0,11,15,8,10,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step175693 : Forces 14 118 16 [1,3,0,11,0,8,10,13,6,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step165050 : Forces 14 118 15 [1,3,0,11,0,8,10,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175691⟩, True.intro⟩, step175692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139713 : Forces 14 118 14 [1,3,0,11,0,8,10,13,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165050
  decide +kernel

theorem step139714 : Forces 14 118 14 [1,3,0,11,0,8,10,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step98714 : Forces 14 118 13 [1,3,0,11,0,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139711⟩, True.intro⟩, step139712⟩, True.intro⟩, True.intro⟩, step139713⟩, True.intro⟩, step139714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57670 : Forces 14 118 12 [1,3,0,11,0,8,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98714
  decide +kernel

theorem step139715 : Forces 14 118 14 [1,3,0,0,11,8,10,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139716 : Forces 14 118 14 [1,3,13,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine priced 4 [(1,p 0xb94a4894202908),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step175694 : Forces 14 118 16 [1,3,0,13,11,8,10,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175695 : Forces 14 118 16 [1,3,15,13,11,8,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step181962 : Forces 14 118 17 [1,3,0,13,11,8,10,15,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181963 : Forces 14 118 17 [1,3,16,13,11,8,10,15,6,0,5,7,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step181964 : Forces 14 118 17 [1,3,0,13,11,8,10,15,6,16,5,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step175696 : Forces 14 118 16 [1,3,0,13,11,8,10,15,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175697 : Forces 14 118 16 [1,3,0,13,11,8,10,0,6,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step165051 : Forces 14 118 15 [1,3,0,13,11,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175696⟩, True.intro⟩, step175697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139717 : Forces 14 118 14 [1,3,0,13,11,8,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165051
  decide +kernel

theorem step139718 : Forces 14 118 14 [1,3,0,0,11,8,10,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step139719 : Forces 14 118 14 [1,3,0,0,11,8,10,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step98715 : Forces 14 118 13 [1,3,0,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139716⟩, step139717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139718⟩, True.intro⟩, step139719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57671 : Forces 14 118 12 [1,3,0,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98715
  decide +kernel

theorem step57672 : Forces 14 118 12 [1,3,0,0,0,8,10,11,6,0,5,7,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108),(476,p 0x2108)] ?_
  decide +kernel

theorem step57673 : Forces 14 118 12 [1,3,0,0,0,8,10,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step31396 : Forces 14 118 11 [1,3,0,0,0,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57669⟩, step57670⟩, step57671⟩, True.intro⟩, True.intro⟩, step57672⟩, True.intro⟩, step57673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57674 : Forces 14 118 12 [1,3,0,0,0,8,0,10,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step57675 : Forces 14 118 12 [1,3,11,0,0,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139720 : Forces 14 118 14 [1,3,0,11,0,8,0,10,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step139721 : Forces 14 118 14 [1,3,13,11,0,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step175698 : Forces 14 118 16 [1,3,0,11,13,8,0,10,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175699 : Forces 14 118 16 [1,3,15,11,13,8,0,10,6,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step185412 : Forces 14 118 18 [1,3,0,11,13,8,15,10,6,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185413 : Forces 14 118 18 [1,3,17,11,13,8,15,10,6,0,5,7,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step185414 : Forces 14 118 18 [1,3,0,11,13,8,15,10,6,17,5,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step181965 : Forces 14 118 17 [1,3,0,11,13,8,15,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step185412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175700 : Forces 14 118 16 [1,3,0,11,13,8,15,10,6,0,5,7,2] [] Required := by
  refine advance 7 9 ?_ step181965
  decide +kernel

theorem step175701 : Forces 14 118 16 [1,3,0,11,13,8,0,10,6,15,5,7,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step165052 : Forces 14 118 15 [1,3,0,11,13,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175700⟩, True.intro⟩, True.intro⟩, step175701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139722 : Forces 14 118 14 [1,3,0,11,13,8,0,10,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165052
  decide +kernel

theorem step139723 : Forces 14 118 14 [1,3,0,11,0,8,13,10,6,0,5,7,2] [] Required := by
  refine priced 10 [(1,p 0x366a922d481e314824418820c2),(4,p 0x529418c6)] ?_
  decide +kernel

theorem step139724 : Forces 14 118 14 [1,3,0,11,0,8,0,10,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step98716 : Forces 14 118 13 [1,3,0,11,0,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139721⟩, True.intro⟩, step139722⟩, True.intro⟩, step139723⟩, True.intro⟩, True.intro⟩, step139724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57676 : Forces 14 118 12 [1,3,0,11,0,8,0,10,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98716
  decide +kernel

theorem step139725 : Forces 14 118 14 [1,3,0,0,11,8,0,10,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step139726 : Forces 14 118 14 [1,3,13,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step175702 : Forces 14 118 16 [1,3,0,13,11,8,0,10,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175703 : Forces 14 118 16 [1,3,15,13,11,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step185415 : Forces 14 118 18 [1,3,0,13,11,8,15,10,6,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185416 : Forces 14 118 18 [1,3,17,13,11,8,15,10,6,0,5,7,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step185417 : Forces 14 118 18 [1,3,0,13,11,8,15,10,6,17,5,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step181966 : Forces 14 118 17 [1,3,0,13,11,8,15,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step185415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175704 : Forces 14 118 16 [1,3,0,13,11,8,15,10,6,0,5,7,2] [] Required := by
  refine advance 7 9 ?_ step181966
  decide +kernel

theorem step175705 : Forces 14 118 16 [1,3,0,13,11,8,0,10,6,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step165053 : Forces 14 118 15 [1,3,0,13,11,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175704⟩, True.intro⟩, True.intro⟩, step175705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139727 : Forces 14 118 14 [1,3,0,13,11,8,0,10,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165053
  decide +kernel

theorem step175706 : Forces 14 118 16 [1,3,0,0,11,8,13,10,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step175707 : Forces 14 118 16 [1,3,15,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step185418 : Forces 14 118 18 [1,3,0,15,11,8,13,10,6,0,5,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185419 : Forces 14 118 18 [1,3,17,15,11,8,13,10,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step185420 : Forces 14 118 18 [1,3,0,15,11,8,13,10,6,17,5,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step181967 : Forces 14 118 17 [1,3,0,15,11,8,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step185418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175708 : Forces 14 118 16 [1,3,0,15,11,8,13,10,6,0,5,7,2] [] Required := by
  refine advance 7 9 ?_ step181967
  decide +kernel

theorem step175709 : Forces 14 118 16 [1,3,0,0,11,8,13,10,6,15,5,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step165054 : Forces 14 118 15 [1,3,0,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175707⟩, step175708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139728 : Forces 14 118 14 [1,3,0,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165054
  decide +kernel

theorem step139729 : Forces 14 118 14 [1,3,0,0,11,8,0,10,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step98717 : Forces 14 118 13 [1,3,0,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139726⟩, step139727⟩, True.intro⟩, True.intro⟩, step139728⟩, True.intro⟩, True.intro⟩, step139729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57677 : Forces 14 118 12 [1,3,0,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98717
  decide +kernel

theorem step57678 : Forces 14 118 12 [1,3,0,0,0,8,11,10,6,0,5,7,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108),(476,p 0x2108)] ?_
  decide +kernel

theorem step57679 : Forces 14 118 12 [1,3,0,0,0,8,0,10,6,11,5,7,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step31397 : Forces 14 118 11 [1,3,0,0,0,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57675⟩, step57676⟩, step57677⟩, True.intro⟩, step57678⟩, True.intro⟩, True.intro⟩, step57679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31398 : Forces 14 118 11 [1,3,0,0,0,8,0,0,6,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17214 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step31392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31393⟩, step31394⟩, step31395⟩, True.intro⟩, step31396⟩, step31397⟩, True.intro⟩, step31398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8352 : Forces 14 118 9 [1,3,0,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step17214
  decide +kernel

theorem step31399 : Forces 14 118 11 [1,3,0,0,0,0,8,0,6,0,5,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step31400 : Forces 14 118 11 [1,3,10,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 10 13 14 ?_
  decide +kernel

theorem step57680 : Forces 14 118 12 [1,3,0,10,0,0,8,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57681 : Forces 14 118 12 [1,3,11,10,0,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139730 : Forces 14 118 14 [1,3,0,10,11,0,8,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139731 : Forces 14 118 14 [1,3,13,10,11,0,8,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139732 : Forces 14 118 14 [1,3,0,10,11,13,8,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step139733 : Forces 14 118 14 [1,3,0,10,11,0,8,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step139734 : Forces 14 118 14 [1,3,0,10,11,0,8,0,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98718 : Forces 14 118 13 [1,3,0,10,11,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139731⟩, True.intro⟩, True.intro⟩, step139732⟩, True.intro⟩, step139733⟩, True.intro⟩, step139734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57682 : Forces 14 118 12 [1,3,0,10,11,0,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98718
  decide +kernel

theorem step139735 : Forces 14 118 14 [1,3,0,10,0,11,8,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139736 : Forces 14 118 14 [1,3,13,10,0,11,8,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b3149264a0e21061e3148),(2,p 0x14a509420294a)] ?_
  decide +kernel

theorem step175710 : Forces 14 118 16 [1,3,0,10,13,11,8,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175711 : Forces 14 118 16 [1,3,15,10,13,11,8,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step175712 : Forces 14 118 16 [1,3,0,10,13,11,8,15,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step175713 : Forces 14 118 16 [1,3,0,10,13,11,8,0,6,15,5,7,2] [] Required := by
  refine priced 7 [(1,p 0x4c941c420c2c418820c2)] ?_
  decide +kernel

theorem step165055 : Forces 14 118 15 [1,3,0,10,13,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175712⟩, True.intro⟩, step175713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139737 : Forces 14 118 14 [1,3,0,10,13,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165055
  decide +kernel

theorem step139738 : Forces 14 118 14 [1,3,0,10,0,11,8,13,6,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139739 : Forces 14 118 14 [1,3,0,10,0,11,8,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step98719 : Forces 14 118 13 [1,3,0,10,0,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139736⟩, True.intro⟩, step139737⟩, True.intro⟩, True.intro⟩, step139738⟩, True.intro⟩, step139739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57683 : Forces 14 118 12 [1,3,0,10,0,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98719
  decide +kernel

theorem step139740 : Forces 14 118 14 [1,3,0,10,0,0,8,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step139741 : Forces 14 118 14 [1,3,13,10,0,0,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175714 : Forces 14 118 16 [1,3,0,10,13,0,8,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175715 : Forces 14 118 16 [1,3,15,10,13,0,8,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step175716 : Forces 14 118 16 [1,3,0,10,13,15,8,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step175717 : Forces 14 118 16 [1,3,0,10,13,0,8,11,6,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165056 : Forces 14 118 15 [1,3,0,10,13,0,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175715⟩, True.intro⟩, True.intro⟩, step175716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139742 : Forces 14 118 14 [1,3,0,10,13,0,8,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165056
  decide +kernel

theorem step175718 : Forces 14 118 16 [1,3,0,10,0,13,8,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175719 : Forces 14 118 16 [1,3,15,10,0,13,8,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step175720 : Forces 14 118 16 [1,3,0,10,15,13,8,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step175721 : Forces 14 118 16 [1,3,0,10,0,13,8,11,6,15,5,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step165057 : Forces 14 118 15 [1,3,0,10,0,13,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175719⟩, True.intro⟩, step175720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139743 : Forces 14 118 14 [1,3,0,10,0,13,8,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165057
  decide +kernel

theorem step139744 : Forces 14 118 14 [1,3,0,10,0,0,8,11,6,13,5,7,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step98720 : Forces 14 118 13 [1,3,0,10,0,0,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139741⟩, True.intro⟩, step139742⟩, step139743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57684 : Forces 14 118 12 [1,3,0,10,0,0,8,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98720
  decide +kernel

theorem step57685 : Forces 14 118 12 [1,3,0,10,0,0,8,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31401 : Forces 14 118 11 [1,3,0,10,0,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57681⟩, True.intro⟩, step57682⟩, step57683⟩, True.intro⟩, step57684⟩, True.intro⟩, step57685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57686 : Forces 14 118 12 [1,3,0,0,10,0,8,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57687 : Forces 14 118 12 [1,3,11,0,10,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139745 : Forces 14 118 14 [1,3,0,11,10,0,8,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139746 : Forces 14 118 14 [1,3,13,11,10,0,8,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b2d492a4a0e4473143188),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step139747 : Forces 14 118 14 [1,3,0,11,10,13,8,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step139748 : Forces 14 118 14 [1,3,0,11,10,0,8,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step139749 : Forces 14 118 14 [1,3,0,11,10,0,8,0,6,13,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98721 : Forces 14 118 13 [1,3,0,11,10,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139746⟩, True.intro⟩, True.intro⟩, step139747⟩, True.intro⟩, step139748⟩, True.intro⟩, step139749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57688 : Forces 14 118 12 [1,3,0,11,10,0,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98721
  decide +kernel

theorem step139750 : Forces 14 118 14 [1,3,0,0,10,11,8,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139751 : Forces 14 118 14 [1,3,13,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step175722 : Forces 14 118 16 [1,3,0,13,10,11,8,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175723 : Forces 14 118 16 [1,3,15,13,10,11,8,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step175724 : Forces 14 118 16 [1,3,0,13,10,11,8,15,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175725 : Forces 14 118 16 [1,3,0,13,10,11,8,0,6,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step165058 : Forces 14 118 15 [1,3,0,13,10,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175724⟩, True.intro⟩, step175725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139752 : Forces 14 118 14 [1,3,0,13,10,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165058
  decide +kernel

theorem step139753 : Forces 14 118 14 [1,3,0,0,10,11,8,13,6,0,5,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step139754 : Forces 14 118 14 [1,3,0,0,10,11,8,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step98722 : Forces 14 118 13 [1,3,0,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139751⟩, step139752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139753⟩, True.intro⟩, step139754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57689 : Forces 14 118 12 [1,3,0,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98722
  decide +kernel

theorem step139755 : Forces 14 118 14 [1,3,0,0,10,0,8,11,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step139756 : Forces 14 118 14 [1,3,13,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175726 : Forces 14 118 16 [1,3,0,13,10,0,8,11,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step175727 : Forces 14 118 16 [1,3,15,13,10,0,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step175728 : Forces 14 118 16 [1,3,0,13,10,15,8,11,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step175729 : Forces 14 118 16 [1,3,0,13,10,0,8,11,6,15,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165059 : Forces 14 118 15 [1,3,0,13,10,0,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175727⟩, True.intro⟩, True.intro⟩, step175728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139757 : Forces 14 118 14 [1,3,0,13,10,0,8,11,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165059
  decide +kernel

theorem step139758 : Forces 14 118 14 [1,3,0,0,10,13,8,11,6,0,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step139759 : Forces 14 118 14 [1,3,0,0,10,0,8,11,6,13,5,7,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step98723 : Forces 14 118 13 [1,3,0,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139756⟩, step139757⟩, True.intro⟩, step139758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57690 : Forces 14 118 12 [1,3,0,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98723
  decide +kernel

theorem step57691 : Forces 14 118 12 [1,3,0,0,10,0,8,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31402 : Forces 14 118 11 [1,3,0,0,10,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57687⟩, step57688⟩, True.intro⟩, step57689⟩, True.intro⟩, step57690⟩, True.intro⟩, step57691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57692 : Forces 14 118 12 [1,3,0,0,0,10,8,0,6,0,5,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step57693 : Forces 14 118 12 [1,3,11,0,0,10,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step139760 : Forces 14 118 14 [1,3,0,11,0,10,8,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step139761 : Forces 14 118 14 [1,3,13,11,0,10,8,0,6,0,5,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b3149264a0e21061e3148),(2,p 0x14a509420294a)] ?_
  decide +kernel

theorem step175730 : Forces 14 118 16 [1,3,0,11,13,10,8,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175731 : Forces 14 118 16 [1,3,15,11,13,10,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step175732 : Forces 14 118 16 [1,3,0,11,13,10,8,15,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step175733 : Forces 14 118 16 [1,3,0,11,13,10,8,0,6,15,5,7,2] [] Required := by
  refine priced 7 [(1,p 0x4c941c420c2c418820c2)] ?_
  decide +kernel

theorem step165060 : Forces 14 118 15 [1,3,0,11,13,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175732⟩, True.intro⟩, step175733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139762 : Forces 14 118 14 [1,3,0,11,13,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165060
  decide +kernel

theorem step175734 : Forces 14 118 16 [1,3,0,11,0,10,8,13,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step175735 : Forces 14 118 16 [1,3,15,11,0,10,8,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181968 : Forces 14 118 17 [1,3,0,11,15,10,8,13,6,0,5,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181969 : Forces 14 118 17 [1,3,16,11,15,10,8,13,6,0,5,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181970 : Forces 14 118 17 [1,3,0,11,15,10,8,13,6,16,5,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step175736 : Forces 14 118 16 [1,3,0,11,15,10,8,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step181968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175737 : Forces 14 118 16 [1,3,0,11,0,10,8,13,6,15,5,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step165061 : Forces 14 118 15 [1,3,0,11,0,10,8,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175735⟩, True.intro⟩, step175736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139763 : Forces 14 118 14 [1,3,0,11,0,10,8,13,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165061
  decide +kernel

theorem step139764 : Forces 14 118 14 [1,3,0,11,0,10,8,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step98724 : Forces 14 118 13 [1,3,0,11,0,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139761⟩, True.intro⟩, step139762⟩, True.intro⟩, True.intro⟩, step139763⟩, True.intro⟩, step139764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57694 : Forces 14 118 12 [1,3,0,11,0,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98724
  decide +kernel

theorem step139765 : Forces 14 118 14 [1,3,0,0,11,10,8,0,6,0,5,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step139766 : Forces 14 118 14 [1,3,13,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step175738 : Forces 14 118 16 [1,3,0,13,11,10,8,0,6,0,5,7,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175739 : Forces 14 118 16 [1,3,15,13,11,10,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step175740 : Forces 14 118 16 [1,3,0,13,11,10,8,15,6,0,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step175741 : Forces 14 118 16 [1,3,0,13,11,10,8,0,6,15,5,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step165062 : Forces 14 118 15 [1,3,0,13,11,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step175738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175740⟩, True.intro⟩, step175741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139767 : Forces 14 118 14 [1,3,0,13,11,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 13 ?_ step165062
  decide +kernel

theorem step139768 : Forces 14 118 14 [1,3,0,0,11,10,8,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step139769 : Forces 14 118 14 [1,3,0,0,11,10,8,0,6,13,5,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step98725 : Forces 14 118 13 [1,3,0,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step139765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139766⟩, step139767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139768⟩, True.intro⟩, step139769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57695 : Forces 14 118 12 [1,3,0,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step98725
  decide +kernel

theorem step57696 : Forces 14 118 12 [1,3,0,0,0,10,8,11,6,0,5,7,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108),(476,p 0x2108)] ?_
  decide +kernel

theorem step57697 : Forces 14 118 12 [1,3,0,0,0,10,8,0,6,11,5,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step31403 : Forces 14 118 11 [1,3,0,0,0,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step57692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57693⟩, step57694⟩, step57695⟩, True.intro⟩, True.intro⟩, step57696⟩, True.intro⟩, step57697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31404 : Forces 14 118 11 [1,3,0,0,0,0,8,10,6,0,5,7,2] [] Required := by
  refine priced 10001 [(444,p 0x366a92354816a3934cf2c518828c2),(223,p 0x1b354916a4133cd24418820c2),(1555,p 0x14a50d2c91c318818c2),(2445,p 0x6962108)] ?_
  decide +kernel

theorem step31405 : Forces 14 118 11 [1,3,0,0,0,0,8,0,6,10,5,7,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step17215 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step31399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31400⟩, step31401⟩, step31402⟩, step31403⟩, True.intro⟩, step31404⟩, True.intro⟩, step31405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8353 : Forces 14 118 9 [1,3,0,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine advance 11 13 ?_ step17215
  decide +kernel

theorem step8354 : Forces 14 118 9 [1,3,0,0,0,0,0,8,6,0,5,7,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step8355 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,8,5,7,2] [] Required := by
  refine collision 8 10 10 13 14 ?_
  decide +kernel

end Pure14L118
