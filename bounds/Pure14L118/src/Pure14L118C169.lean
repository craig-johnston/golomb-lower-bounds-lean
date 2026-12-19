import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6648 : Forces 14 118 9 [1,3,0,5,0,0,0,0,6,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step6649 : Forces 14 118 9 [1,3,8,5,0,0,0,0,6,0,0,7,2] [] Required := by
  refine priced 10002 [(741,p 0xdb66a925534cf18a40a51852882942),(740,p 0x6d529492689e314a),(371,p 0x1b294a2689e314a),(1481,p 0x294a2279a294a)] ?_
  decide +kernel

theorem step6650 : Forces 14 118 9 [1,3,0,5,8,0,0,0,6,0,0,7,2] [] Required := by
  refine priced 9998 [(690,p 0xdb66a925d54c8314398834518828c2),(344,p 0xdb65a9255344831439882c518828c2),(345,p 0xc5ac89e318c)] ?_
  decide +kernel

theorem step26840 : Forces 14 118 11 [1,3,0,5,0,8,0,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26841 : Forces 14 118 11 [1,3,10,5,0,8,0,0,6,0,0,7,2] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step26842 : Forces 14 118 11 [1,3,0,5,10,8,0,0,6,0,0,7,2] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step49508 : Forces 14 118 12 [1,3,0,5,0,8,10,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49509 : Forces 14 118 12 [1,3,11,5,0,8,10,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa495290712830f1ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c62902946),(834,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step49510 : Forces 14 118 12 [1,3,0,5,11,8,10,0,6,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step87550 : Forces 14 118 13 [1,3,0,5,0,8,10,11,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87551 : Forces 14 118 13 [1,3,12,5,0,8,10,11,6,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step87552 : Forces 14 118 13 [1,3,0,5,12,8,10,11,6,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step87553 : Forces 14 118 13 [1,3,0,5,0,8,10,11,6,12,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step87554 : Forces 14 118 13 [1,3,0,5,0,8,10,11,6,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step49511 : Forces 14 118 12 [1,3,0,5,0,8,10,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87551⟩, True.intro⟩, step87552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87553⟩, step87554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49512 : Forces 14 118 12 [1,3,0,5,0,8,10,0,6,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step49513 : Forces 14 118 12 [1,3,0,5,0,8,10,0,6,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step26843 : Forces 14 118 11 [1,3,0,5,0,8,10,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step49508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49509⟩, True.intro⟩, step49510⟩, True.intro⟩, True.intro⟩, step49511⟩, True.intro⟩, step49512⟩, step49513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49514 : Forces 14 118 12 [1,3,0,5,0,8,0,10,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49515 : Forces 14 118 12 [1,3,11,5,0,8,0,10,6,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step49516 : Forces 14 118 12 [1,3,0,5,11,8,0,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step87555 : Forces 14 118 13 [1,3,0,5,0,8,11,10,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87556 : Forces 14 118 13 [1,3,12,5,0,8,11,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step87557 : Forces 14 118 13 [1,3,0,5,12,8,11,10,6,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87558 : Forces 14 118 13 [1,3,0,5,0,8,11,10,6,12,0,7,2] [] Required := by
  refine priced 9998 [(795,p 0x6cd5a86ad22d6822394834518828c2),(228,p 0x366ad42d691a314824418820c2),(113,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step87559 : Forces 14 118 13 [1,3,0,5,0,8,11,10,6,0,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step49517 : Forces 14 118 12 [1,3,0,5,0,8,11,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87556⟩, True.intro⟩, step87557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87558⟩, step87559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49518 : Forces 14 118 12 [1,3,0,5,0,8,0,10,6,11,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0x1b356a16b49324e61e314824418820c2),(111,p 0x1b356a16b49320e61a314824418820c2),(223,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step87560 : Forces 14 118 13 [1,3,0,5,0,8,0,10,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87561 : Forces 14 118 13 [1,3,12,5,0,8,0,10,6,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step87562 : Forces 14 118 13 [1,3,0,5,12,8,0,10,6,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step87563 : Forces 14 118 13 [1,3,0,5,0,8,12,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step87564 : Forces 14 118 13 [1,3,0,5,0,8,0,10,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step49519 : Forces 14 118 12 [1,3,0,5,0,8,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step87560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87561⟩, True.intro⟩, step87562⟩, True.intro⟩, step87563⟩, True.intro⟩, True.intro⟩, step87564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26844 : Forces 14 118 11 [1,3,0,5,0,8,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step49514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49515⟩, True.intro⟩, step49516⟩, True.intro⟩, step49517⟩, True.intro⟩, True.intro⟩, step49518⟩, step49519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26845 : Forces 14 118 11 [1,3,0,5,0,8,0,0,6,10,0,7,2] [] Required := by
  refine priced 10000 [(185,p 0x6cd5a86ad25d528e622394834618830c2),(185,p 0x6cd5a86ad25d528e622394834518828c2),(371,p 0x6cd5a86ad25d524e61e394834518828c2),(370,p 0x6cd5a85ad255324e61e314824418820c2)] ?_
  decide +kernel

theorem step49520 : Forces 14 118 12 [1,3,0,5,0,8,0,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49521 : Forces 14 118 12 [1,3,11,5,0,8,0,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49522 : Forces 14 118 12 [1,3,0,5,11,8,0,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step49523 : Forces 14 118 12 [1,3,0,5,0,8,11,0,6,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step49524 : Forces 14 118 12 [1,3,0,5,0,8,0,11,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step49525 : Forces 14 118 12 [1,3,0,5,0,8,0,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step26846 : Forces 14 118 11 [1,3,0,5,0,8,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step49520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49521⟩, True.intro⟩, step49522⟩, True.intro⟩, step49523⟩, step49524⟩, True.intro⟩, step49525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13968 : Forces 14 118 10 [1,3,0,5,0,8,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step26840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26841⟩, True.intro⟩, step26842⟩, True.intro⟩, step26843⟩, step26844⟩, True.intro⟩, step26845⟩, step26846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6651 : Forces 14 118 9 [1,3,0,5,0,8,0,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13968
  decide +kernel

theorem step26847 : Forces 14 118 11 [1,3,0,5,0,0,8,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26848 : Forces 14 118 11 [1,3,10,5,0,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e4cf1ca40a51852882942),(834,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step26849 : Forces 14 118 11 [1,3,0,5,10,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x6db31492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step49526 : Forces 14 118 12 [1,3,0,5,0,10,8,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49527 : Forces 14 118 12 [1,3,11,5,0,10,8,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(625,p 0x36d9aa495290712830f1ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c62902946),(834,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step49528 : Forces 14 118 12 [1,3,0,5,11,10,8,0,6,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step87565 : Forces 14 118 13 [1,3,0,5,0,10,8,11,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87566 : Forces 14 118 13 [1,3,12,5,0,10,8,11,6,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step87567 : Forces 14 118 13 [1,3,0,5,12,10,8,11,6,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step87568 : Forces 14 118 13 [1,3,0,5,0,10,8,11,6,12,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step87569 : Forces 14 118 13 [1,3,0,5,0,10,8,11,6,0,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step49529 : Forces 14 118 12 [1,3,0,5,0,10,8,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87566⟩, True.intro⟩, step87567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87568⟩, step87569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49530 : Forces 14 118 12 [1,3,0,5,0,10,8,0,6,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step49531 : Forces 14 118 12 [1,3,0,5,0,10,8,0,6,0,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step26850 : Forces 14 118 11 [1,3,0,5,0,10,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step49526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49527⟩, True.intro⟩, step49528⟩, True.intro⟩, True.intro⟩, step49529⟩, True.intro⟩, step49530⟩, step49531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49532 : Forces 14 118 12 [1,3,0,5,0,0,8,10,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49533 : Forces 14 118 12 [1,3,11,5,0,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step49534 : Forces 14 118 12 [1,3,0,5,11,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step87570 : Forces 14 118 13 [1,3,0,5,0,11,8,10,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87571 : Forces 14 118 13 [1,3,12,5,0,11,8,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step87572 : Forces 14 118 13 [1,3,0,5,12,11,8,10,6,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step87573 : Forces 14 118 13 [1,3,0,5,0,11,8,10,6,12,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step87574 : Forces 14 118 13 [1,3,0,5,0,11,8,10,6,0,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step49535 : Forces 14 118 12 [1,3,0,5,0,11,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87571⟩, True.intro⟩, step87572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87573⟩, step87574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49536 : Forces 14 118 12 [1,3,0,5,0,0,8,10,6,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49537 : Forces 14 118 12 [1,3,0,5,0,0,8,10,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step26851 : Forces 14 118 11 [1,3,0,5,0,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step49532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49533⟩, True.intro⟩, step49534⟩, step49535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49536⟩, step49537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26852 : Forces 14 118 11 [1,3,0,5,0,0,8,0,6,10,0,7,2] [] Required := by
  refine priced 9999 [(360,p 0x6cd5a86ad25ca41caa2394834518828c2),(144,p 0x6cd5a86ad25ca41c9a2394834518828c2),(359,p 0x6cd5a86ad25ca41c99e39482c518828c2),(144,p 0x6cd5a86ad254a41c99e31482c518828c2),(72,p 0x16b59321071e294a24418820c2)] ?_
  decide +kernel

theorem step49538 : Forces 14 118 12 [1,3,0,5,0,0,8,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49539 : Forces 14 118 12 [1,3,11,5,0,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step87575 : Forces 14 118 13 [1,3,0,5,11,0,8,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step87576 : Forces 14 118 13 [1,3,12,5,11,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87577 : Forces 14 118 13 [1,3,0,5,11,12,8,0,6,0,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step133211 : Forces 14 118 14 [1,3,0,5,11,0,8,12,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133212 : Forces 14 118 14 [1,3,13,5,11,0,8,12,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160693 : Forces 14 118 15 [1,3,0,5,11,13,8,12,6,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160694 : Forces 14 118 15 [1,3,14,5,11,13,8,12,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step160695 : Forces 14 118 15 [1,3,0,5,11,13,8,12,6,14,10,7,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step133213 : Forces 14 118 14 [1,3,0,5,11,13,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step160693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133214 : Forces 14 118 14 [1,3,0,5,11,0,8,12,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step87578 : Forces 14 118 13 [1,3,0,5,11,0,8,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step133211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133212⟩, True.intro⟩, True.intro⟩, step133213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87579 : Forces 14 118 13 [1,3,0,5,11,0,8,0,6,12,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step49540 : Forces 14 118 12 [1,3,0,5,11,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step87575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87576⟩, True.intro⟩, True.intro⟩, step87577⟩, True.intro⟩, step87578⟩, True.intro⟩, step87579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49541 : Forces 14 118 12 [1,3,0,5,0,11,8,0,6,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step49542 : Forces 14 118 12 [1,3,0,5,0,0,8,11,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step49543 : Forces 14 118 12 [1,3,0,5,0,0,8,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step26853 : Forces 14 118 11 [1,3,0,5,0,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step49538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49539⟩, True.intro⟩, step49540⟩, step49541⟩, True.intro⟩, step49542⟩, True.intro⟩, step49543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13969 : Forces 14 118 10 [1,3,0,5,0,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step26847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26848⟩, True.intro⟩, step26849⟩, step26850⟩, True.intro⟩, step26851⟩, True.intro⟩, step26852⟩, step26853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6652 : Forces 14 118 9 [1,3,0,5,0,0,8,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13969
  decide +kernel

theorem step26854 : Forces 14 118 11 [1,3,0,5,0,0,0,8,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step26855 : Forces 14 118 11 [1,3,10,5,0,0,0,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step26856 : Forces 14 118 11 [1,3,0,5,10,0,0,8,6,0,0,7,2] [] Required := by
  refine priced 9997 [(306,p 0x6db35491aa4154c9314418834618830c2),(510,p 0x6db354916a4154c8314398834518828c2),(204,p 0x1b54a52499e318a24418820c2),(409,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step49544 : Forces 14 118 12 [1,3,0,5,0,10,0,8,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step49545 : Forces 14 118 12 [1,3,11,5,0,10,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step49546 : Forces 14 118 12 [1,3,0,5,11,10,0,8,6,0,0,7,2] [] Required := by
  refine priced 98 [(3,p 0x36d9aa48c520a92730939449c834618830c2),(1,p 0x36d9aa48b520a92730839439c834618830c2),(4,p 0x36d9aa48b520a92730839439c834518828c2),(1,p 0x36d96a48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step87580 : Forces 14 118 13 [1,3,0,5,0,10,11,8,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87581 : Forces 14 118 13 [1,3,12,5,0,10,11,8,6,0,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step87582 : Forces 14 118 13 [1,3,0,5,12,10,11,8,6,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87583 : Forces 14 118 13 [1,3,0,5,0,10,11,8,6,12,0,7,2] [] Required := by
  refine priced 9998 [(795,p 0x6cd5a86ad22d6822394834518828c2),(228,p 0x366ad42d691a314824418820c2),(113,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step87584 : Forces 14 118 13 [1,3,0,5,0,10,11,8,6,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step49547 : Forces 14 118 12 [1,3,0,5,0,10,11,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87581⟩, True.intro⟩, step87582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87583⟩, step87584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49548 : Forces 14 118 12 [1,3,0,5,0,10,0,8,6,11,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0x1b356a16b49324e61e314824418820c2),(111,p 0x1b356a16b49320e61a314824418820c2),(223,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step87585 : Forces 14 118 13 [1,3,0,5,0,10,0,8,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87586 : Forces 14 118 13 [1,3,12,5,0,10,0,8,6,0,11,7,2] [] Required := by
  refine collision 1 4 10 13 20 ?_
  decide +kernel

theorem step87587 : Forces 14 118 13 [1,3,0,5,12,10,0,8,6,0,11,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step87588 : Forces 14 118 13 [1,3,0,5,0,10,12,8,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step87589 : Forces 14 118 13 [1,3,0,5,0,10,0,8,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step49549 : Forces 14 118 12 [1,3,0,5,0,10,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step87585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87586⟩, True.intro⟩, step87587⟩, True.intro⟩, step87588⟩, True.intro⟩, True.intro⟩, step87589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26857 : Forces 14 118 11 [1,3,0,5,0,10,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step49544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49545⟩, True.intro⟩, step49546⟩, True.intro⟩, step49547⟩, True.intro⟩, True.intro⟩, step49548⟩, step49549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49550 : Forces 14 118 12 [1,3,0,5,0,0,10,8,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step49551 : Forces 14 118 12 [1,3,11,5,0,0,10,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step87590 : Forces 14 118 13 [1,3,0,5,11,0,10,8,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step87591 : Forces 14 118 13 [1,3,12,5,11,0,10,8,6,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step87592 : Forces 14 118 13 [1,3,0,5,11,12,10,8,6,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87593 : Forces 14 118 13 [1,3,0,5,11,0,10,8,6,12,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step133215 : Forces 14 118 14 [1,3,0,5,11,0,10,8,6,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133216 : Forces 14 118 14 [1,3,13,5,11,0,10,8,6,0,12,7,2] [] Required := by
  refine collision 1 4 10 13 21 ?_
  decide +kernel

theorem step133217 : Forces 14 118 14 [1,3,0,5,11,13,10,8,6,0,12,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step133218 : Forces 14 118 14 [1,3,0,5,11,0,10,8,6,13,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step87594 : Forces 14 118 13 [1,3,0,5,11,0,10,8,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step133215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133216⟩, True.intro⟩, True.intro⟩, step133217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49552 : Forces 14 118 12 [1,3,0,5,11,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87591⟩, True.intro⟩, True.intro⟩, step87592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87593⟩, step87594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87595 : Forces 14 118 13 [1,3,0,5,0,11,10,8,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87596 : Forces 14 118 13 [1,3,12,5,0,11,10,8,6,0,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step87597 : Forces 14 118 13 [1,3,0,5,12,11,10,8,6,0,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c3c618830c2),(1,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step87598 : Forces 14 118 13 [1,3,0,5,0,11,10,8,6,12,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step87599 : Forces 14 118 13 [1,3,0,5,0,11,10,8,6,0,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step49553 : Forces 14 118 12 [1,3,0,5,0,11,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step87595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87596⟩, True.intro⟩, step87597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87598⟩, step87599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49554 : Forces 14 118 12 [1,3,0,5,0,0,10,8,6,11,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a1ab48b5a0aa241482c518828c2),(293,p 0x1b356a1ab48b5a09a239482c518828c2),(58,p 0xd9ab50b5a49a239482c518828c2),(351,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step49555 : Forces 14 118 12 [1,3,0,5,0,0,10,8,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step26858 : Forces 14 118 11 [1,3,0,5,0,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step49550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49551⟩, True.intro⟩, step49552⟩, step49553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49554⟩, step49555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26859 : Forces 14 118 11 [1,3,0,5,0,0,0,8,6,10,0,7,2] [] Required := by
  refine priced 10001 [(59,p 0x6cd5a86ad235682eaa2394834518828c2),(710,p 0x6cd5a86ad22d682a9a2394834518828c2),(59,p 0x6cd5a86ad22d682a9a239482c518828c2),(60,p 0x6cd5a86ad22d682a99a314824418820c2),(236,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step49556 : Forces 14 118 12 [1,3,0,5,0,0,0,8,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49557 : Forces 14 118 12 [1,3,11,5,0,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step87600 : Forces 14 118 13 [1,3,0,5,11,0,0,8,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step87601 : Forces 14 118 13 [1,3,12,5,11,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87602 : Forces 14 118 13 [1,3,0,5,11,12,0,8,6,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step133219 : Forces 14 118 14 [1,3,0,5,11,0,12,8,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step133220 : Forces 14 118 14 [1,3,13,5,11,0,12,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step133221 : Forces 14 118 14 [1,3,0,5,11,13,12,8,6,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step133222 : Forces 14 118 14 [1,3,0,5,11,0,12,8,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step87603 : Forces 14 118 13 [1,3,0,5,11,0,12,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step133219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133220⟩, True.intro⟩, True.intro⟩, step133221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87604 : Forces 14 118 13 [1,3,0,5,11,0,0,8,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step49558 : Forces 14 118 12 [1,3,0,5,11,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step87600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87601⟩, True.intro⟩, True.intro⟩, step87602⟩, step87603⟩, True.intro⟩, True.intro⟩, step87604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87605 : Forces 14 118 13 [1,3,0,5,0,11,0,8,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87606 : Forces 14 118 13 [1,3,12,5,0,11,0,8,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87607 : Forces 14 118 13 [1,3,0,5,12,11,0,8,6,0,10,7,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step133223 : Forces 14 118 14 [1,3,0,5,0,11,12,8,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133224 : Forces 14 118 14 [1,3,13,5,0,11,12,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step173736 : Forces 14 118 16 [1,3,0,5,13,11,12,8,6,0,10,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173737 : Forces 14 118 16 [1,3,15,5,13,11,12,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step173738 : Forces 14 118 16 [1,3,0,5,13,11,12,8,6,15,10,7,2] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step160696 : Forces 14 118 15 [1,3,0,5,13,11,12,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step173736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133225 : Forces 14 118 14 [1,3,0,5,13,11,12,8,6,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step160696
  decide +kernel

theorem step133226 : Forces 14 118 14 [1,3,0,5,0,11,12,8,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step87608 : Forces 14 118 13 [1,3,0,5,0,11,12,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step133223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133224⟩, True.intro⟩, step133225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87609 : Forces 14 118 13 [1,3,0,5,0,11,0,8,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49559 : Forces 14 118 12 [1,3,0,5,0,11,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step87605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87606⟩, True.intro⟩, step87607⟩, True.intro⟩, step87608⟩, True.intro⟩, True.intro⟩, step87609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49560 : Forces 14 118 12 [1,3,0,5,0,0,11,8,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step49561 : Forces 14 118 12 [1,3,0,5,0,0,0,8,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step26860 : Forces 14 118 11 [1,3,0,5,0,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step49556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49557⟩, True.intro⟩, step49558⟩, step49559⟩, step49560⟩, True.intro⟩, True.intro⟩, step49561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13970 : Forces 14 118 10 [1,3,0,5,0,0,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step26854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26855⟩, True.intro⟩, step26856⟩, step26857⟩, step26858⟩, True.intro⟩, True.intro⟩, step26859⟩, step26860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6653 : Forces 14 118 9 [1,3,0,5,0,0,0,8,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step13970
  decide +kernel

theorem step6654 : Forces 14 118 9 [1,3,0,5,0,0,0,0,6,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab50d5a4baa9a2394834518828c2),(527,p 0xd9ab50d5a4aaa99e31482c518828c2)] ?_
  decide +kernel

theorem step26861 : Forces 14 118 11 [1,3,0,5,0,0,0,0,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step26862 : Forces 14 118 11 [1,3,10,5,0,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26863 : Forces 14 118 11 [1,3,0,5,10,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step49562 : Forces 14 118 12 [1,3,0,5,0,10,0,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49563 : Forces 14 118 12 [1,3,11,5,0,10,0,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49564 : Forces 14 118 12 [1,3,0,5,11,10,0,0,6,0,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step87610 : Forces 14 118 13 [1,3,0,5,0,10,11,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87611 : Forces 14 118 13 [1,3,12,5,0,10,11,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87612 : Forces 14 118 13 [1,3,0,5,12,10,11,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133227 : Forces 14 118 14 [1,3,0,5,0,10,11,12,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133228 : Forces 14 118 14 [1,3,13,5,0,10,11,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133229 : Forces 14 118 14 [1,3,0,5,13,10,11,12,6,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133230 : Forces 14 118 14 [1,3,0,5,0,10,11,12,6,13,8,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step87613 : Forces 14 118 13 [1,3,0,5,0,10,11,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step133227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133228⟩, True.intro⟩, step133229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87614 : Forces 14 118 13 [1,3,0,5,0,10,11,0,6,12,8,7,2] [] Required := by
  refine priced 10001 [(417,p 0x32520e250622414834518828c2),(416,p 0x2a4a0e25061e39482c418820c2),(417,p 0x264a0e21061a31482c418820c2)] ?_
  decide +kernel

theorem step49565 : Forces 14 118 12 [1,3,0,5,0,10,11,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step87610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87611⟩, True.intro⟩, step87612⟩, True.intro⟩, True.intro⟩, step87613⟩, True.intro⟩, step87614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49566 : Forces 14 118 12 [1,3,0,5,0,10,0,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step49567 : Forces 14 118 12 [1,3,0,5,0,10,0,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step26864 : Forces 14 118 11 [1,3,0,5,0,10,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step49562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49563⟩, True.intro⟩, step49564⟩, True.intro⟩, step49565⟩, step49566⟩, True.intro⟩, step49567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49568 : Forces 14 118 12 [1,3,0,5,0,0,10,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49569 : Forces 14 118 12 [1,3,11,5,0,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49570 : Forces 14 118 12 [1,3,0,5,11,0,10,0,6,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step87615 : Forces 14 118 13 [1,3,0,5,0,11,10,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87616 : Forces 14 118 13 [1,3,12,5,0,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87617 : Forces 14 118 13 [1,3,0,5,12,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133231 : Forces 14 118 14 [1,3,0,5,0,11,10,12,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133232 : Forces 14 118 14 [1,3,13,5,0,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133233 : Forces 14 118 14 [1,3,0,5,13,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133234 : Forces 14 118 14 [1,3,0,5,0,11,10,12,6,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step87618 : Forces 14 118 13 [1,3,0,5,0,11,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step133231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133232⟩, True.intro⟩, step133233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87619 : Forces 14 118 13 [1,3,0,5,0,11,10,0,6,12,8,7,2] [] Required := by
  refine priced 10001 [(417,p 0x32520e250622414834518828c2),(416,p 0x2a4a0e25061e39482c418820c2),(417,p 0x264a0e21061a31482c418820c2)] ?_
  decide +kernel

theorem step49571 : Forces 14 118 12 [1,3,0,5,0,11,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step87615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87616⟩, True.intro⟩, step87617⟩, True.intro⟩, True.intro⟩, step87618⟩, True.intro⟩, step87619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49572 : Forces 14 118 12 [1,3,0,5,0,0,10,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step49573 : Forces 14 118 12 [1,3,0,5,0,0,10,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step26865 : Forces 14 118 11 [1,3,0,5,0,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step49568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49569⟩, True.intro⟩, step49570⟩, step49571⟩, True.intro⟩, step49572⟩, True.intro⟩, step49573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49574 : Forces 14 118 12 [1,3,0,5,0,0,0,10,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49575 : Forces 14 118 12 [1,3,11,5,0,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49576 : Forces 14 118 12 [1,3,0,5,11,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step87620 : Forces 14 118 13 [1,3,0,5,0,11,0,10,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87621 : Forces 14 118 13 [1,3,12,5,0,11,0,10,6,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87622 : Forces 14 118 13 [1,3,0,5,12,11,0,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133235 : Forces 14 118 14 [1,3,0,5,0,11,12,10,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133236 : Forces 14 118 14 [1,3,13,5,0,11,12,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160697 : Forces 14 118 15 [1,3,0,5,13,11,12,10,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160698 : Forces 14 118 15 [1,3,14,5,13,11,12,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160699 : Forces 14 118 15 [1,3,0,5,13,11,12,10,6,14,8,7,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step133237 : Forces 14 118 14 [1,3,0,5,13,11,12,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step160697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133238 : Forces 14 118 14 [1,3,0,5,0,11,12,10,6,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step87623 : Forces 14 118 13 [1,3,0,5,0,11,12,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step133235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133236⟩, True.intro⟩, step133237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87624 : Forces 14 118 13 [1,3,0,5,0,11,0,10,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49577 : Forces 14 118 12 [1,3,0,5,0,11,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step87620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87621⟩, True.intro⟩, step87622⟩, True.intro⟩, step87623⟩, True.intro⟩, True.intro⟩, step87624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87625 : Forces 14 118 13 [1,3,0,5,0,0,11,10,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87626 : Forces 14 118 13 [1,3,12,5,0,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87627 : Forces 14 118 13 [1,3,0,5,12,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133239 : Forces 14 118 14 [1,3,0,5,0,12,11,10,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133240 : Forces 14 118 14 [1,3,13,5,0,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160700 : Forces 14 118 15 [1,3,0,5,13,12,11,10,6,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160701 : Forces 14 118 15 [1,3,14,5,13,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160702 : Forces 14 118 15 [1,3,0,5,13,12,11,10,6,14,8,7,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step133241 : Forces 14 118 14 [1,3,0,5,13,12,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step160700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133242 : Forces 14 118 14 [1,3,0,5,0,12,11,10,6,13,8,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step87628 : Forces 14 118 13 [1,3,0,5,0,12,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step133239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133240⟩, True.intro⟩, step133241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87629 : Forces 14 118 13 [1,3,0,5,0,0,11,10,6,12,8,7,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step49578 : Forces 14 118 12 [1,3,0,5,0,0,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step87625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87626⟩, True.intro⟩, step87627⟩, step87628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49579 : Forces 14 118 12 [1,3,0,5,0,0,0,10,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step26866 : Forces 14 118 11 [1,3,0,5,0,0,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step49574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49575⟩, True.intro⟩, step49576⟩, step49577⟩, step49578⟩, True.intro⟩, True.intro⟩, step49579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26867 : Forces 14 118 11 [1,3,0,5,0,0,0,0,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step13971 : Forces 14 118 10 [1,3,0,5,0,0,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step26861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26862⟩, True.intro⟩, step26863⟩, step26864⟩, step26865⟩, step26866⟩, True.intro⟩, step26867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6655 : Forces 14 118 9 [1,3,0,5,0,0,0,0,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step13971
  decide +kernel

theorem step2984 : Forces 14 118 8 [1,3,0,5,0,0,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step6648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6649⟩, True.intro⟩, step6650⟩, step6651⟩, step6652⟩, step6653⟩, True.intro⟩, step6654⟩, step6655⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
