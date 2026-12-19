import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30142 : Forces 14 118 11 [1,3,0,0,0,8,0,0,5,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step30143 : Forces 14 118 11 [1,3,10,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step55521 : Forces 14 118 12 [1,3,0,10,0,8,0,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55522 : Forces 14 118 12 [1,3,11,10,0,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95724 : Forces 14 118 13 [1,3,0,10,11,8,0,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95725 : Forces 14 118 13 [1,3,12,10,11,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163803 : Forces 14 118 15 [1,3,0,10,11,8,12,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163804 : Forces 14 118 15 [1,3,14,10,11,8,12,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a9283894184a0a)] ?_
  decide +kernel

theorem step163805 : Forces 14 118 15 [1,3,0,10,11,8,12,14,5,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step163806 : Forces 14 118 15 [1,3,0,10,11,8,12,0,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137779 : Forces 14 118 14 [1,3,0,10,11,8,12,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163805⟩, True.intro⟩, step163806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95726 : Forces 14 118 13 [1,3,0,10,11,8,12,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137779
  decide +kernel

theorem step163807 : Forces 14 118 15 [1,3,0,10,11,8,0,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163808 : Forces 14 118 15 [1,3,14,10,11,8,0,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181512 : Forces 14 118 17 [1,3,0,10,11,8,14,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181513 : Forces 14 118 17 [1,3,16,10,11,8,14,12,5,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step181514 : Forces 14 118 17 [1,3,0,10,11,8,14,12,5,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174873 : Forces 14 118 16 [1,3,0,10,11,8,14,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163809 : Forces 14 118 15 [1,3,0,10,11,8,14,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174873
  decide +kernel

theorem step163810 : Forces 14 118 15 [1,3,0,10,11,8,0,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137780 : Forces 14 118 14 [1,3,0,10,11,8,0,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163809⟩, True.intro⟩, True.intro⟩, step163810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95727 : Forces 14 118 13 [1,3,0,10,11,8,0,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137780
  decide +kernel

theorem step95728 : Forces 14 118 13 [1,3,0,10,11,8,0,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step55523 : Forces 14 118 12 [1,3,0,10,11,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95726⟩, step95727⟩, True.intro⟩, step95728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95729 : Forces 14 118 13 [1,3,0,10,0,8,11,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95730 : Forces 14 118 13 [1,3,12,10,0,8,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163811 : Forces 14 118 15 [1,3,0,10,12,8,11,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163812 : Forces 14 118 15 [1,3,14,10,12,8,11,0,5,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a),(1,p 0xa5284a10)] ?_
  decide +kernel

theorem step163813 : Forces 14 118 15 [1,3,0,10,12,8,11,14,5,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step163814 : Forces 14 118 15 [1,3,0,10,12,8,11,0,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137781 : Forces 14 118 14 [1,3,0,10,12,8,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163813⟩, True.intro⟩, step163814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95731 : Forces 14 118 13 [1,3,0,10,12,8,11,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137781
  decide +kernel

theorem step163815 : Forces 14 118 15 [1,3,0,10,0,8,11,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163816 : Forces 14 118 15 [1,3,14,10,0,8,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181515 : Forces 14 118 17 [1,3,0,10,14,8,11,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181516 : Forces 14 118 17 [1,3,16,10,14,8,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181517 : Forces 14 118 17 [1,3,0,10,14,8,11,12,5,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174874 : Forces 14 118 16 [1,3,0,10,14,8,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163817 : Forces 14 118 15 [1,3,0,10,14,8,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174874
  decide +kernel

theorem step163818 : Forces 14 118 15 [1,3,0,10,0,8,11,12,5,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step137782 : Forces 14 118 14 [1,3,0,10,0,8,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163816⟩, True.intro⟩, step163817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95732 : Forces 14 118 13 [1,3,0,10,0,8,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137782
  decide +kernel

theorem step95733 : Forces 14 118 13 [1,3,0,10,0,8,11,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55524 : Forces 14 118 12 [1,3,0,10,0,8,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95730⟩, True.intro⟩, step95731⟩, True.intro⟩, True.intro⟩, step95732⟩, True.intro⟩, step95733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95734 : Forces 14 118 13 [1,3,0,10,0,8,0,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95735 : Forces 14 118 13 [1,3,12,10,0,8,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163819 : Forces 14 118 15 [1,3,0,10,12,8,0,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163820 : Forces 14 118 15 [1,3,14,10,12,8,0,11,5,0,6,7,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48c520992730839439c8),(1539,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step163821 : Forces 14 118 15 [1,3,0,10,12,8,14,11,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163822 : Forces 14 118 15 [1,3,0,10,12,8,0,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137783 : Forces 14 118 14 [1,3,0,10,12,8,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163821⟩, True.intro⟩, True.intro⟩, step163822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95736 : Forces 14 118 13 [1,3,0,10,12,8,0,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137783
  decide +kernel

theorem step163823 : Forces 14 118 15 [1,3,0,10,0,8,12,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163824 : Forces 14 118 15 [1,3,14,10,0,8,12,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step185213 : Forces 14 118 18 [1,3,0,10,14,8,12,11,5,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185214 : Forces 14 118 18 [1,3,17,10,14,8,12,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step185215 : Forces 14 118 18 [1,3,0,10,14,8,12,11,5,17,6,7,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181518 : Forces 14 118 17 [1,3,0,10,14,8,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step185213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174875 : Forces 14 118 16 [1,3,0,10,14,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 7 9 ?_ step181518
  decide +kernel

theorem step163825 : Forces 14 118 15 [1,3,0,10,14,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174875
  decide +kernel

theorem step163826 : Forces 14 118 15 [1,3,0,10,0,8,12,11,5,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137784 : Forces 14 118 14 [1,3,0,10,0,8,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163824⟩, True.intro⟩, step163825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95737 : Forces 14 118 13 [1,3,0,10,0,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137784
  decide +kernel

theorem step95738 : Forces 14 118 13 [1,3,0,10,0,8,0,11,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55525 : Forces 14 118 12 [1,3,0,10,0,8,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95735⟩, True.intro⟩, step95736⟩, True.intro⟩, step95737⟩, True.intro⟩, True.intro⟩, step95738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55526 : Forces 14 118 12 [1,3,0,10,0,8,0,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step30144 : Forces 14 118 11 [1,3,0,10,0,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55522⟩, True.intro⟩, step55523⟩, True.intro⟩, step55524⟩, step55525⟩, True.intro⟩, step55526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55527 : Forces 14 118 12 [1,3,0,0,10,8,0,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step55528 : Forces 14 118 12 [1,3,11,0,10,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95739 : Forces 14 118 13 [1,3,0,11,10,8,0,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95740 : Forces 14 118 13 [1,3,12,11,10,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163827 : Forces 14 118 15 [1,3,0,11,10,8,12,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163828 : Forces 14 118 15 [1,3,14,11,10,8,12,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step181519 : Forces 14 118 17 [1,3,0,11,10,8,12,14,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181520 : Forces 14 118 17 [1,3,16,11,10,8,12,14,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181521 : Forces 14 118 17 [1,3,0,11,10,8,12,14,5,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174876 : Forces 14 118 16 [1,3,0,11,10,8,12,14,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163829 : Forces 14 118 15 [1,3,0,11,10,8,12,14,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174876
  decide +kernel

theorem step163830 : Forces 14 118 15 [1,3,0,11,10,8,12,0,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137785 : Forces 14 118 14 [1,3,0,11,10,8,12,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163829⟩, True.intro⟩, step163830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95741 : Forces 14 118 13 [1,3,0,11,10,8,12,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137785
  decide +kernel

theorem step163831 : Forces 14 118 15 [1,3,0,11,10,8,0,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163832 : Forces 14 118 15 [1,3,14,11,10,8,0,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181522 : Forces 14 118 17 [1,3,0,11,10,8,14,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181523 : Forces 14 118 17 [1,3,16,11,10,8,14,12,5,0,6,7,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step181524 : Forces 14 118 17 [1,3,0,11,10,8,14,12,5,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step174877 : Forces 14 118 16 [1,3,0,11,10,8,14,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163833 : Forces 14 118 15 [1,3,0,11,10,8,14,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174877
  decide +kernel

theorem step163834 : Forces 14 118 15 [1,3,0,11,10,8,0,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step137786 : Forces 14 118 14 [1,3,0,11,10,8,0,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163833⟩, True.intro⟩, True.intro⟩, step163834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95742 : Forces 14 118 13 [1,3,0,11,10,8,0,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137786
  decide +kernel

theorem step95743 : Forces 14 118 13 [1,3,0,11,10,8,0,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55529 : Forces 14 118 12 [1,3,0,11,10,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95741⟩, step95742⟩, True.intro⟩, step95743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95744 : Forces 14 118 13 [1,3,0,0,10,8,11,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95745 : Forces 14 118 13 [1,3,12,0,10,8,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163835 : Forces 14 118 15 [1,3,0,12,10,8,11,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163836 : Forces 14 118 15 [1,3,14,12,10,8,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step163837 : Forces 14 118 15 [1,3,0,12,10,8,11,14,5,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step163838 : Forces 14 118 15 [1,3,0,12,10,8,11,0,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137787 : Forces 14 118 14 [1,3,0,12,10,8,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163837⟩, True.intro⟩, step163838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95746 : Forces 14 118 13 [1,3,0,12,10,8,11,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137787
  decide +kernel

theorem step163839 : Forces 14 118 15 [1,3,0,0,10,8,11,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163840 : Forces 14 118 15 [1,3,14,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181525 : Forces 14 118 17 [1,3,0,14,10,8,11,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181526 : Forces 14 118 17 [1,3,16,14,10,8,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step181527 : Forces 14 118 17 [1,3,0,14,10,8,11,12,5,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174878 : Forces 14 118 16 [1,3,0,14,10,8,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163841 : Forces 14 118 15 [1,3,0,14,10,8,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174878
  decide +kernel

theorem step163842 : Forces 14 118 15 [1,3,0,0,10,8,11,12,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137788 : Forces 14 118 14 [1,3,0,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163840⟩, step163841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95747 : Forces 14 118 13 [1,3,0,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137788
  decide +kernel

theorem step95748 : Forces 14 118 13 [1,3,0,0,10,8,11,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55530 : Forces 14 118 12 [1,3,0,0,10,8,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95745⟩, step95746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95747⟩, True.intro⟩, step95748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95749 : Forces 14 118 13 [1,3,0,0,10,8,0,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step95750 : Forces 14 118 13 [1,3,12,0,10,8,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163843 : Forces 14 118 15 [1,3,0,12,10,8,0,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163844 : Forces 14 118 15 [1,3,14,12,10,8,0,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step163845 : Forces 14 118 15 [1,3,0,12,10,8,14,11,5,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step163846 : Forces 14 118 15 [1,3,0,12,10,8,0,11,5,14,6,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step137789 : Forces 14 118 14 [1,3,0,12,10,8,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163845⟩, True.intro⟩, True.intro⟩, step163846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95751 : Forces 14 118 13 [1,3,0,12,10,8,0,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137789
  decide +kernel

theorem step163847 : Forces 14 118 15 [1,3,0,0,10,8,12,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163848 : Forces 14 118 15 [1,3,14,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step185216 : Forces 14 118 18 [1,3,0,14,10,8,12,11,5,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185217 : Forces 14 118 18 [1,3,17,14,10,8,12,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 31 ?_
  decide +kernel

theorem step185218 : Forces 14 118 18 [1,3,0,14,10,8,12,11,5,17,6,7,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step181528 : Forces 14 118 17 [1,3,0,14,10,8,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step185216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174879 : Forces 14 118 16 [1,3,0,14,10,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 7 9 ?_ step181528
  decide +kernel

theorem step163849 : Forces 14 118 15 [1,3,0,14,10,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174879
  decide +kernel

theorem step163850 : Forces 14 118 15 [1,3,0,0,10,8,12,11,5,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137790 : Forces 14 118 14 [1,3,0,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163848⟩, step163849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95752 : Forces 14 118 13 [1,3,0,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137790
  decide +kernel

theorem step95753 : Forces 14 118 13 [1,3,0,0,10,8,0,11,5,12,6,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55531 : Forces 14 118 12 [1,3,0,0,10,8,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95750⟩, step95751⟩, True.intro⟩, True.intro⟩, step95752⟩, True.intro⟩, True.intro⟩, step95753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55532 : Forces 14 118 12 [1,3,0,0,10,8,0,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step30145 : Forces 14 118 11 [1,3,0,0,10,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55528⟩, step55529⟩, True.intro⟩, True.intro⟩, step55530⟩, step55531⟩, True.intro⟩, step55532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55533 : Forces 14 118 12 [1,3,0,0,0,8,10,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55534 : Forces 14 118 12 [1,3,11,0,0,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95754 : Forces 14 118 13 [1,3,0,11,0,8,10,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95755 : Forces 14 118 13 [1,3,12,11,0,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163851 : Forces 14 118 15 [1,3,0,11,12,8,10,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163852 : Forces 14 118 15 [1,3,14,11,12,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step181529 : Forces 14 118 17 [1,3,0,11,12,8,10,14,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181530 : Forces 14 118 17 [1,3,16,11,12,8,10,14,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181531 : Forces 14 118 17 [1,3,0,11,12,8,10,14,5,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step174880 : Forces 14 118 16 [1,3,0,11,12,8,10,14,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163853 : Forces 14 118 15 [1,3,0,11,12,8,10,14,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174880
  decide +kernel

theorem step163854 : Forces 14 118 15 [1,3,0,11,12,8,10,0,5,14,6,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step137791 : Forces 14 118 14 [1,3,0,11,12,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163853⟩, True.intro⟩, step163854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95756 : Forces 14 118 13 [1,3,0,11,12,8,10,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137791
  decide +kernel

theorem step163855 : Forces 14 118 15 [1,3,0,11,0,8,10,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163856 : Forces 14 118 15 [1,3,14,11,0,8,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163857 : Forces 14 118 15 [1,3,0,11,14,8,10,12,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step163858 : Forces 14 118 15 [1,3,0,11,0,8,10,12,5,14,6,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step137792 : Forces 14 118 14 [1,3,0,11,0,8,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163856⟩, True.intro⟩, step163857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95757 : Forces 14 118 13 [1,3,0,11,0,8,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137792
  decide +kernel

theorem step95758 : Forces 14 118 13 [1,3,0,11,0,8,10,0,5,12,6,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55535 : Forces 14 118 12 [1,3,0,11,0,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95755⟩, True.intro⟩, step95756⟩, True.intro⟩, True.intro⟩, step95757⟩, True.intro⟩, step95758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95759 : Forces 14 118 13 [1,3,0,0,11,8,10,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95760 : Forces 14 118 13 [1,3,12,0,11,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163859 : Forces 14 118 15 [1,3,0,12,11,8,10,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163860 : Forces 14 118 15 [1,3,14,12,11,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step163861 : Forces 14 118 15 [1,3,0,12,11,8,10,14,5,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step163862 : Forces 14 118 15 [1,3,0,12,11,8,10,0,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137793 : Forces 14 118 14 [1,3,0,12,11,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163861⟩, True.intro⟩, step163862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95761 : Forces 14 118 13 [1,3,0,12,11,8,10,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137793
  decide +kernel

theorem step163863 : Forces 14 118 15 [1,3,0,0,11,8,10,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163864 : Forces 14 118 15 [1,3,14,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181532 : Forces 14 118 17 [1,3,0,14,11,8,10,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181533 : Forces 14 118 17 [1,3,16,14,11,8,10,12,5,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 30 ?_
  decide +kernel

theorem step181534 : Forces 14 118 17 [1,3,0,14,11,8,10,12,5,16,6,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step174881 : Forces 14 118 16 [1,3,0,14,11,8,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163865 : Forces 14 118 15 [1,3,0,14,11,8,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174881
  decide +kernel

theorem step163866 : Forces 14 118 15 [1,3,0,0,11,8,10,12,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137794 : Forces 14 118 14 [1,3,0,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163864⟩, step163865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95762 : Forces 14 118 13 [1,3,0,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137794
  decide +kernel

theorem step95763 : Forces 14 118 13 [1,3,0,0,11,8,10,0,5,12,6,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55536 : Forces 14 118 12 [1,3,0,0,11,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95760⟩, step95761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95762⟩, True.intro⟩, step95763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95764 : Forces 14 118 13 [1,3,0,0,0,8,10,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95765 : Forces 14 118 13 [1,3,12,0,0,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163867 : Forces 14 118 15 [1,3,0,12,0,8,10,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163868 : Forces 14 118 15 [1,3,14,12,0,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step163869 : Forces 14 118 15 [1,3,0,12,14,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step163870 : Forces 14 118 15 [1,3,0,12,0,8,10,11,5,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step137795 : Forces 14 118 14 [1,3,0,12,0,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163868⟩, True.intro⟩, step163869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95766 : Forces 14 118 13 [1,3,0,12,0,8,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137795
  decide +kernel

theorem step163871 : Forces 14 118 15 [1,3,0,0,12,8,10,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163872 : Forces 14 118 15 [1,3,14,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step163873 : Forces 14 118 15 [1,3,0,14,12,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step163874 : Forces 14 118 15 [1,3,0,0,12,8,10,11,5,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step137796 : Forces 14 118 14 [1,3,0,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163872⟩, step163873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95767 : Forces 14 118 13 [1,3,0,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137796
  decide +kernel

theorem step95768 : Forces 14 118 13 [1,3,0,0,0,8,10,11,5,12,6,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55537 : Forces 14 118 12 [1,3,0,0,0,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95765⟩, step95766⟩, step95767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55538 : Forces 14 118 12 [1,3,0,0,0,8,10,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step30146 : Forces 14 118 11 [1,3,0,0,0,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55534⟩, step55535⟩, step55536⟩, True.intro⟩, True.intro⟩, step55537⟩, True.intro⟩, step55538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30147 : Forces 14 118 11 [1,3,0,0,0,8,0,10,5,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30148 : Forces 14 118 11 [1,3,0,0,0,8,0,0,5,10,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16381 : Forces 14 118 10 [1,3,0,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step30142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30143⟩, step30144⟩, step30145⟩, True.intro⟩, step30146⟩, step30147⟩, True.intro⟩, step30148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7949 : Forces 14 118 9 [1,3,0,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step16381
  decide +kernel

end Pure14L118
