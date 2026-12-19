import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26796 : Forces 14 118 11 [1,3,0,5,0,0,0,6,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step26797 : Forces 14 118 11 [1,3,10,5,0,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 12 15 ?_
  decide +kernel

theorem step26798 : Forces 14 118 11 [1,3,0,5,10,0,0,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step49446 : Forces 14 118 12 [1,3,0,5,0,10,0,6,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49447 : Forces 14 118 12 [1,3,11,5,0,10,0,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step87475 : Forces 14 118 13 [1,3,0,5,11,10,0,6,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step87476 : Forces 14 118 13 [1,3,12,5,11,10,0,6,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step133186 : Forces 14 118 14 [1,3,0,5,11,10,12,6,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step133187 : Forces 14 118 14 [1,3,13,5,11,10,12,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step160686 : Forces 14 118 15 [1,3,0,5,11,10,12,6,13,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160687 : Forces 14 118 15 [1,3,14,5,11,10,12,6,13,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step160688 : Forces 14 118 15 [1,3,0,5,11,10,12,6,13,14,8,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step133188 : Forces 14 118 14 [1,3,0,5,11,10,12,6,13,0,8,7,2] [] Required := by
  refine splitGap ?_ step160686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133189 : Forces 14 118 14 [1,3,0,5,11,10,12,6,0,13,8,7,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step87477 : Forces 14 118 13 [1,3,0,5,11,10,12,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step133186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133188⟩, step133189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87478 : Forces 14 118 13 [1,3,0,5,11,10,0,6,12,0,8,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step87479 : Forces 14 118 13 [1,3,0,5,11,10,0,6,0,12,8,7,2] [] Required := by
  refine priced 42 [(3,p 0x6cd4a0a92730839441c834618830c2),(1,p 0x1525282241cc24418820c2)] ?_
  decide +kernel

theorem step49448 : Forces 14 118 12 [1,3,0,5,11,10,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step87475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87477⟩, True.intro⟩, step87478⟩, step87479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49449 : Forces 14 118 12 [1,3,0,5,0,10,11,6,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49450 : Forces 14 118 12 [1,3,0,5,0,10,0,6,11,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step87480 : Forces 14 118 13 [1,3,0,5,0,10,0,6,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step87481 : Forces 14 118 13 [1,3,12,5,0,10,0,6,0,11,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87482 : Forces 14 118 13 [1,3,0,5,12,10,0,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step87483 : Forces 14 118 13 [1,3,0,5,0,10,12,6,0,11,8,7,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step87484 : Forces 14 118 13 [1,3,0,5,0,10,0,6,12,11,8,7,2] [] Required := by
  refine priced 10003 [(417,p 0x1524e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49451 : Forces 14 118 12 [1,3,0,5,0,10,0,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step87480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87481⟩, True.intro⟩, step87482⟩, True.intro⟩, step87483⟩, True.intro⟩, step87484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26799 : Forces 14 118 11 [1,3,0,5,0,10,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step49446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49447⟩, True.intro⟩, step49448⟩, True.intro⟩, step49449⟩, True.intro⟩, step49450⟩, step49451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49452 : Forces 14 118 12 [1,3,0,5,0,0,10,6,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49453 : Forces 14 118 12 [1,3,11,5,0,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49454 : Forces 14 118 12 [1,3,0,5,11,0,10,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step87485 : Forces 14 118 13 [1,3,0,5,0,11,10,6,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87486 : Forces 14 118 13 [1,3,12,5,0,11,10,6,0,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87487 : Forces 14 118 13 [1,3,0,5,12,11,10,6,0,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133190 : Forces 14 118 14 [1,3,0,5,0,11,10,6,12,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133191 : Forces 14 118 14 [1,3,13,5,0,11,10,6,12,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133192 : Forces 14 118 14 [1,3,0,5,13,11,10,6,12,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step133193 : Forces 14 118 14 [1,3,0,5,0,11,10,6,12,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step87488 : Forces 14 118 13 [1,3,0,5,0,11,10,6,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step133190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133191⟩, True.intro⟩, step133192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87489 : Forces 14 118 13 [1,3,0,5,0,11,10,6,0,12,8,7,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step49455 : Forces 14 118 12 [1,3,0,5,0,11,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step87485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87486⟩, True.intro⟩, step87487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87488⟩, step87489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49456 : Forces 14 118 12 [1,3,0,5,0,0,10,6,11,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step87490 : Forces 14 118 13 [1,3,0,5,0,0,10,6,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step87491 : Forces 14 118 13 [1,3,12,5,0,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87492 : Forces 14 118 13 [1,3,0,5,12,0,10,6,0,11,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step87493 : Forces 14 118 13 [1,3,0,5,0,12,10,6,0,11,8,7,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step87494 : Forces 14 118 13 [1,3,0,5,0,0,10,6,12,11,8,7,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step49457 : Forces 14 118 12 [1,3,0,5,0,0,10,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step87490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87491⟩, True.intro⟩, step87492⟩, step87493⟩, True.intro⟩, True.intro⟩, step87494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26800 : Forces 14 118 11 [1,3,0,5,0,0,10,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step49452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49453⟩, True.intro⟩, step49454⟩, step49455⟩, True.intro⟩, True.intro⟩, step49456⟩, step49457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49458 : Forces 14 118 12 [1,3,0,5,0,0,0,6,10,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49459 : Forces 14 118 12 [1,3,11,5,0,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step49460 : Forces 14 118 12 [1,3,0,5,11,0,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step87495 : Forces 14 118 13 [1,3,0,5,0,11,0,6,10,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87496 : Forces 14 118 13 [1,3,12,5,0,11,0,6,10,0,8,7,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step87497 : Forces 14 118 13 [1,3,0,5,12,11,0,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step133194 : Forces 14 118 14 [1,3,0,5,0,11,12,6,10,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133195 : Forces 14 118 14 [1,3,13,5,0,11,12,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step133196 : Forces 14 118 14 [1,3,0,5,13,11,12,6,10,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step133197 : Forces 14 118 14 [1,3,0,5,0,11,12,6,10,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step87498 : Forces 14 118 13 [1,3,0,5,0,11,12,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step133194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133195⟩, True.intro⟩, step133196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87499 : Forces 14 118 13 [1,3,0,5,0,11,0,6,10,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49461 : Forces 14 118 12 [1,3,0,5,0,11,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step87495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87496⟩, True.intro⟩, step87497⟩, True.intro⟩, step87498⟩, True.intro⟩, True.intro⟩, step87499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49462 : Forces 14 118 12 [1,3,0,5,0,0,11,6,10,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step49463 : Forces 14 118 12 [1,3,0,5,0,0,0,6,10,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step26801 : Forces 14 118 11 [1,3,0,5,0,0,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step49458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49459⟩, True.intro⟩, step49460⟩, step49461⟩, step49462⟩, True.intro⟩, True.intro⟩, step49463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26802 : Forces 14 118 11 [1,3,0,5,0,0,0,6,0,10,8,7,2] [] Required := by
  refine priced 9997 [(333,p 0x1b31282a9a241482c518828c2),(1000,p 0x1729282689e31482c418820c2),(334,p 0x79a294a)] ?_
  decide +kernel

theorem step13904 : Forces 14 118 10 [1,3,0,5,0,0,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step26796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26797⟩, True.intro⟩, step26798⟩, step26799⟩, step26800⟩, True.intro⟩, step26801⟩, step26802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6615 : Forces 14 118 9 [1,3,0,5,0,0,0,6,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step13904
  decide +kernel

theorem step2976 : Forces 14 118 8 [1,3,0,5,0,0,0,0,6,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524baa9a2394834518828c2),(2,p 0x6db6ca524aa689e314824418820c2),(2,p 0x6db294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2977 : Forces 14 118 8 [1,3,7,5,0,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x36db66a925d54d11ca40c51852882942),(2,p 0x6db6ca524aa689e3148),(2,p 0x6db294a2689e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2978 : Forces 14 118 8 [1,3,0,5,7,0,0,0,6,0,0,0,2] [] Required := by
  refine priced 101 [(1,p 0x36db66a925d54c9314418834618830c2),(7,p 0x36db66a925d54c8314398834518828c2),(1,p 0x36db66a925d34c8314398834518828c2),(1,p 0x36dae52924d344731431882c518828c2),(1,p 0x6cb5ac89e318c),(3,p 0x1b2d6b2239ce),(1,p 0x6cb5ac4210)] ?_
  decide +kernel

theorem step6616 : Forces 14 118 9 [1,3,0,5,0,7,0,0,6,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925d524e622394834518828c2),(2,p 0x36db6529255320e61e314824418820c2),(2,p 0x36d94a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6617 : Forces 14 118 9 [1,3,8,5,0,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db35492ea9273111ca40c51852882942),(2,p 0x36db6529255320e61e3148),(2,p 0x36d94a513447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6618 : Forces 14 118 9 [1,3,0,5,8,7,0,0,6,0,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6db35492ea92730839439c834518828c2),(217,p 0x1b6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step6619 : Forces 14 118 9 [1,3,0,5,0,7,8,0,6,0,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step6620 : Forces 14 118 9 [1,3,0,5,0,7,0,8,6,0,0,0,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db354916a41524e622394834618830c2),(238,p 0x1b6db2d4914a41324e61a314824418820c2),(381,p 0xdb6b94a49320e61a314824418820c2),(500,p 0x325ad6)] ?_
  decide +kernel

theorem step6621 : Forces 14 118 9 [1,3,0,5,0,7,0,0,6,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a86ad25d524e622394834518828c2),(1,p 0xdb66ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step13905 : Forces 14 118 10 [1,3,0,5,0,7,0,0,6,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13906 : Forces 14 118 10 [1,3,9,5,0,7,0,0,6,0,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492ea9273111ca40c51852882942),(2,p 0x1b358b36529255320e61e3148),(2,p 0x1b358b14a513447398314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13907 : Forces 14 118 10 [1,3,0,5,9,7,0,0,6,0,8,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492ea92730839439c834518828c2),(217,p 0xd9ac58a5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step13908 : Forces 14 118 10 [1,3,0,5,0,7,9,0,6,0,8,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step13909 : Forces 14 118 10 [1,3,0,5,0,7,0,9,6,0,8,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b354918a41524e622414834618830c2),(1,p 0xd9ac59b2d4914a41324e61e314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step13910 : Forces 14 118 10 [1,3,0,5,0,7,0,0,6,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26803 : Forces 14 118 11 [1,3,0,5,0,7,0,0,6,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26804 : Forces 14 118 11 [1,3,10,5,0,7,0,0,6,0,8,9,2] [] Required := by
  refine collision 0 4 10 13 19 ?_
  decide +kernel

theorem step26805 : Forces 14 118 11 [1,3,0,5,10,7,0,0,6,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step26806 : Forces 14 118 11 [1,3,0,5,0,7,10,0,6,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step87500 : Forces 14 118 13 [1,3,0,5,0,7,0,10,6,0,8,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87501 : Forces 14 118 13 [1,3,12,5,0,7,0,10,6,0,8,9,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87502 : Forces 14 118 13 [1,3,0,5,12,7,0,10,6,0,8,9,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step87503 : Forces 14 118 13 [1,3,0,5,0,7,12,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step87504 : Forces 14 118 13 [1,3,0,5,0,7,0,10,6,12,8,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49464 : Forces 14 118 12 [1,3,0,5,0,7,0,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step87500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87501⟩, True.intro⟩, step87502⟩, True.intro⟩, step87503⟩, True.intro⟩, True.intro⟩, step87504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26807 : Forces 14 118 11 [1,3,0,5,0,7,0,10,6,0,8,9,2] [] Required := by
  refine advance 11 13 ?_ step49464
  decide +kernel

theorem step26808 : Forces 14 118 11 [1,3,0,5,0,7,0,0,6,10,8,9,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step13911 : Forces 14 118 10 [1,3,0,5,0,7,0,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step26803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26804⟩, True.intro⟩, step26805⟩, True.intro⟩, step26806⟩, step26807⟩, True.intro⟩, step26808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6622 : Forces 14 118 9 [1,3,0,5,0,7,0,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step13905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13906⟩, True.intro⟩, step13907⟩, True.intro⟩, step13908⟩, step13909⟩, True.intro⟩, step13910⟩, True.intro⟩, step13911⟩, True.intro⟩
  decide +kernel

theorem step13912 : Forces 14 118 10 [1,3,0,5,0,7,0,0,6,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step13913 : Forces 14 118 10 [1,3,9,5,0,7,0,0,6,0,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea9273111ca40c51852882942),(1,p 0xdaa52924d11ce6162948)] ?_
  decide +kernel

theorem step13914 : Forces 14 118 10 [1,3,0,5,9,7,0,0,6,0,0,8,2] [] Required := by
  refine priced 10001 [(81,p 0x6db354936a92730939449c83c618830c2),(732,p 0x6db35492ea92730839439c834518828c2),(81,p 0x6db35492a992730839439c834518828c2),(82,p 0x1b54a5249a639cc2c418820c2),(244,p 0x6ad64c739c18c6)] ?_
  decide +kernel

theorem step49465 : Forces 14 118 12 [1,3,0,5,0,7,9,0,6,0,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49466 : Forces 14 118 12 [1,3,11,5,0,7,9,0,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49467 : Forces 14 118 12 [1,3,0,5,11,7,9,0,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step49468 : Forces 14 118 12 [1,3,0,5,0,7,9,11,6,0,0,8,2] [] Required := by
  refine priced 9996 [(370,p 0x36d9aa48d5205a8e294626494834618830c2),(371,p 0xdb25a9229481e314824418820c2),(555,p 0xdae529229481a314824418820c2)] ?_
  decide +kernel

theorem step49469 : Forces 14 118 12 [1,3,0,5,0,7,9,0,6,11,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step87505 : Forces 14 118 13 [1,3,0,5,0,7,9,0,6,0,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87506 : Forces 14 118 13 [1,3,12,5,0,7,9,0,6,0,11,8,2] [] Required := by
  refine collision 0 4 10 13 21 ?_
  decide +kernel

theorem step87507 : Forces 14 118 13 [1,3,0,5,12,7,9,0,6,0,11,8,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step87508 : Forces 14 118 13 [1,3,0,5,0,7,9,12,6,0,11,8,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step87509 : Forces 14 118 13 [1,3,0,5,0,7,9,0,6,12,11,8,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step49470 : Forces 14 118 12 [1,3,0,5,0,7,9,0,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step87505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87506⟩, True.intro⟩, step87507⟩, True.intro⟩, True.intro⟩, step87508⟩, True.intro⟩, step87509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26809 : Forces 14 118 11 [1,3,0,5,0,7,9,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step49465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49466⟩, True.intro⟩, step49467⟩, True.intro⟩, True.intro⟩, step49468⟩, True.intro⟩, step49469⟩, step49470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13915 : Forces 14 118 10 [1,3,0,5,0,7,9,0,6,0,0,8,2] [] Required := by
  refine advance 11 13 ?_ step26809
  decide +kernel

theorem step13916 : Forces 14 118 10 [1,3,0,5,0,7,0,9,6,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(238,p 0x6d92d4914a41324e61a314824418820c2),(476,p 0x6d7294914a41320e61a314824418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step13917 : Forces 14 118 10 [1,3,0,5,0,7,0,0,6,9,0,8,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad25d524e622394834518828c2),(1,p 0x6cd5a85ad255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step49471 : Forces 14 118 12 [1,3,0,5,0,7,0,0,6,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49472 : Forces 14 118 12 [1,3,11,5,0,7,0,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49473 : Forces 14 118 12 [1,3,0,5,11,7,0,0,6,0,9,8,2] [] Required := by
  refine priced 10002 [(455,p 0x1b354936a92730939439c834618830c2),(454,p 0x1b35492a992730839439c834518828c2),(455,p 0x2239ce),(454,p 0x39ce)] ?_
  decide +kernel

theorem step87510 : Forces 14 118 13 [1,3,0,5,0,7,11,0,6,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87511 : Forces 14 118 13 [1,3,12,5,0,7,11,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87512 : Forces 14 118 13 [1,3,0,5,12,7,11,0,6,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step87513 : Forces 14 118 13 [1,3,0,5,0,7,11,12,6,0,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step87514 : Forces 14 118 13 [1,3,0,5,0,7,11,0,6,12,9,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step49474 : Forces 14 118 12 [1,3,0,5,0,7,11,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step87510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87511⟩, True.intro⟩, step87512⟩, True.intro⟩, True.intro⟩, step87513⟩, True.intro⟩, step87514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49475 : Forces 14 118 12 [1,3,0,5,0,7,0,11,6,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step49476 : Forces 14 118 12 [1,3,0,5,0,7,0,0,6,11,9,8,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step26810 : Forces 14 118 11 [1,3,0,5,0,7,0,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step49471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49472⟩, True.intro⟩, step49473⟩, True.intro⟩, step49474⟩, step49475⟩, True.intro⟩, step49476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13918 : Forces 14 118 10 [1,3,0,5,0,7,0,0,6,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step26810
  decide +kernel

theorem step6623 : Forces 14 118 9 [1,3,0,5,0,7,0,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step13912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13913⟩, True.intro⟩, step13914⟩, True.intro⟩, step13915⟩, step13916⟩, True.intro⟩, step13917⟩, step13918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2979 : Forces 14 118 8 [1,3,0,5,0,7,0,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step6616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6617⟩, True.intro⟩, step6618⟩, True.intro⟩, step6619⟩, step6620⟩, True.intro⟩, step6621⟩, step6622⟩, step6623⟩, True.intro⟩
  decide +kernel

theorem step6624 : Forces 14 118 9 [1,3,0,5,0,0,7,0,6,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c9a2394834518828c2),(2,p 0x36db6529254941c89e314824418820c2),(2,p 0x36d94a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6625 : Forces 14 118 9 [1,3,8,5,0,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db35492e520e4d11ca40c51852882942),(2,p 0x36db6529254941c89e3148),(2,p 0x36d94a51321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6626 : Forces 14 118 9 [1,3,0,5,8,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 10005 [(118,p 0x1b6db35492e520e4c931441883c718838c2),(788,p 0x1b6db35492e520e4c8314398834518828c2),(39,p 0x36d94a51325071e318a2c518828c2)] ?_
  decide +kernel

theorem step6627 : Forces 14 118 9 [1,3,0,5,0,8,7,0,6,0,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6db2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step6628 : Forces 14 118 9 [1,3,0,5,0,0,7,8,6,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step6629 : Forces 14 118 9 [1,3,0,5,0,0,7,0,6,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a86ad25ca41c9a2394834518828c2),(1,p 0xdb66ad454941c89e314824418820c2)] ?_
  decide +kernel

theorem step13919 : Forces 14 118 10 [1,3,0,5,0,0,7,0,6,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13920 : Forces 14 118 10 [1,3,9,5,0,0,7,0,6,0,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4d11ca40c51852882942),(2,p 0x1b358b36529254941c89e3148),(2,p 0x1b358b14a51321071e314a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step13921 : Forces 14 118 10 [1,3,0,5,9,0,7,0,6,0,8,0,2] [] Required := by
  refine priced 10001 [(56,p 0xd9ac59b35492e520e4c931441883c718838c2),(56,p 0xd9ac59b35492e520e4c831439883c618830c2),(731,p 0xd9ac59b35492e520e4c8314398834518828c2),(56,p 0xd9ac59b35492a4a0e4c8314398834518828c2),(56,p 0xd9ac5972d49264a0e447314398834518828c2)] ?_
  decide +kernel

theorem step13922 : Forces 14 118 10 [1,3,0,5,0,9,7,0,6,0,8,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step13923 : Forces 14 118 10 [1,3,0,5,0,0,7,9,6,0,8,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step13924 : Forces 14 118 10 [1,3,0,5,0,0,7,0,6,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step26811 : Forces 14 118 11 [1,3,0,5,0,0,7,0,6,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26812 : Forces 14 118 11 [1,3,10,5,0,0,7,0,6,0,8,9,2] [] Required := by
  refine collision 0 4 10 13 19 ?_
  decide +kernel

theorem step26813 : Forces 14 118 11 [1,3,0,5,10,0,7,0,6,0,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b31492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step26814 : Forces 14 118 11 [1,3,0,5,0,10,7,0,6,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step26815 : Forces 14 118 11 [1,3,0,5,0,0,7,10,6,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step26816 : Forces 14 118 11 [1,3,0,5,0,0,7,0,6,10,8,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13925 : Forces 14 118 10 [1,3,0,5,0,0,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step26811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26812⟩, True.intro⟩, step26813⟩, step26814⟩, True.intro⟩, step26815⟩, True.intro⟩, step26816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6630 : Forces 14 118 9 [1,3,0,5,0,0,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step13919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13920⟩, True.intro⟩, step13921⟩, step13922⟩, True.intro⟩, step13923⟩, True.intro⟩, step13924⟩, True.intro⟩, step13925⟩, True.intro⟩
  decide +kernel

theorem step13926 : Forces 14 118 10 [1,3,0,5,0,0,7,0,6,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step13927 : Forces 14 118 10 [1,3,9,5,0,0,7,0,6,0,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492e520e4d11ca40c51852882942),(1,p 0xdaa52924c841c7962948)] ?_
  decide +kernel

theorem step13928 : Forces 14 118 10 [1,3,0,5,9,0,7,0,6,0,0,8,2] [] Required := by
  refine priced 9998 [(690,p 0x6db35492e520e4c8314398834518828c2),(344,p 0x6db2d492a4a0e4c831439882c518828c2),(345,p 0xb5ac4210)] ?_
  decide +kernel

theorem step49477 : Forces 14 118 12 [1,3,0,5,0,9,7,0,6,0,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49478 : Forces 14 118 12 [1,3,11,5,0,9,7,0,6,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49479 : Forces 14 118 12 [1,3,0,5,11,9,7,0,6,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step49480 : Forces 14 118 12 [1,3,0,5,0,9,7,11,6,0,0,8,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(901,p 0xdb25a9229481e314824418820c2),(180,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step49481 : Forces 14 118 12 [1,3,0,5,0,9,7,0,6,11,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step87515 : Forces 14 118 13 [1,3,0,5,0,9,7,0,6,0,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87516 : Forces 14 118 13 [1,3,12,5,0,9,7,0,6,0,11,8,2] [] Required := by
  refine collision 0 4 10 13 21 ?_
  decide +kernel

theorem step87517 : Forces 14 118 13 [1,3,0,5,12,9,7,0,6,0,11,8,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step87518 : Forces 14 118 13 [1,3,0,5,0,9,7,12,6,0,11,8,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step87519 : Forces 14 118 13 [1,3,0,5,0,9,7,0,6,12,11,8,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step49482 : Forces 14 118 12 [1,3,0,5,0,9,7,0,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step87515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87516⟩, True.intro⟩, step87517⟩, True.intro⟩, True.intro⟩, step87518⟩, True.intro⟩, step87519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26817 : Forces 14 118 11 [1,3,0,5,0,9,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step49477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49478⟩, True.intro⟩, step49479⟩, True.intro⟩, True.intro⟩, step49480⟩, True.intro⟩, step49481⟩, step49482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13929 : Forces 14 118 10 [1,3,0,5,0,9,7,0,6,0,0,8,2] [] Required := by
  refine advance 11 13 ?_ step26817
  decide +kernel

theorem step13930 : Forces 14 118 10 [1,3,0,5,0,0,7,9,6,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c9a241482c518828c2),(513,p 0x1b5ca52489a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step13931 : Forces 14 118 10 [1,3,0,5,0,0,7,0,6,9,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a86ad25ca41caa2394834518828c2),(513,p 0x6cd5a86ad25ca41c9a2394834518828c2),(257,p 0x6cd5a86ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step49483 : Forces 14 118 12 [1,3,0,5,0,0,7,0,6,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49484 : Forces 14 118 12 [1,3,11,5,0,0,7,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49485 : Forces 14 118 12 [1,3,0,5,11,0,7,0,6,0,9,8,2] [] Required := by
  refine priced 10000 [(741,p 0x1b35492a520e4c831439882c518828c2),(370,p 0x1b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step87520 : Forces 14 118 13 [1,3,0,5,0,11,7,0,6,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87521 : Forces 14 118 13 [1,3,12,5,0,11,7,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87522 : Forces 14 118 13 [1,3,0,5,12,11,7,0,6,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step87523 : Forces 14 118 13 [1,3,0,5,0,11,7,12,6,0,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step87524 : Forces 14 118 13 [1,3,0,5,0,11,7,0,6,12,9,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step49486 : Forces 14 118 12 [1,3,0,5,0,11,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step87520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87521⟩, True.intro⟩, step87522⟩, True.intro⟩, True.intro⟩, step87523⟩, True.intro⟩, step87524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49487 : Forces 14 118 12 [1,3,0,5,0,0,7,11,6,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step49488 : Forces 14 118 12 [1,3,0,5,0,0,7,0,6,11,9,8,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step26818 : Forces 14 118 11 [1,3,0,5,0,0,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step49483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49484⟩, True.intro⟩, step49485⟩, step49486⟩, True.intro⟩, step49487⟩, True.intro⟩, step49488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13932 : Forces 14 118 10 [1,3,0,5,0,0,7,0,6,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step26818
  decide +kernel

theorem step6631 : Forces 14 118 9 [1,3,0,5,0,0,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step13926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13927⟩, True.intro⟩, step13928⟩, step13929⟩, True.intro⟩, step13930⟩, True.intro⟩, step13931⟩, step13932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2980 : Forces 14 118 8 [1,3,0,5,0,0,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step6624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6625⟩, True.intro⟩, step6626⟩, step6627⟩, True.intro⟩, step6628⟩, True.intro⟩, step6629⟩, step6630⟩, step6631⟩, True.intro⟩
  decide +kernel

theorem step6632 : Forces 14 118 9 [1,3,0,5,0,0,0,7,6,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a922d482a9a2394834518828c2),(2,p 0x36db6529229482689e314824418820c2),(2,p 0x1b6ca52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step6633 : Forces 14 118 9 [1,3,8,5,0,0,0,7,6,0,0,0,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step6634 : Forces 14 118 9 [1,3,0,5,8,0,0,7,6,0,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step6635 : Forces 14 118 9 [1,3,0,5,0,8,0,7,6,0,0,0,2] [] Required := by
  refine priced 10002 [(357,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db354916a41524e622394834618830c2),(238,p 0x1b6db2d4914a41324e61a314824418820c2),(381,p 0xdb6b94a49320e61a314824418820c2),(500,p 0x325ad6)] ?_
  decide +kernel

theorem step6636 : Forces 14 118 9 [1,3,0,5,0,0,8,7,6,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step6637 : Forces 14 118 9 [1,3,0,5,0,0,0,7,6,8,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd5a86ad22d682a9a2394834518828c2),(1,p 0x6db356a2689e314824418820c2)] ?_
  decide +kernel

theorem step6638 : Forces 14 118 9 [1,3,0,5,0,0,0,7,6,0,8,0,2] [] Required := by
  refine priced 9999 [(476,p 0x1b358b366a9235482e9a6414834618830c2),(95,p 0x1b358b366a922d482a9a239482c518828c2),(191,p 0x1b358b325a9229482689a314824418820c2),(381,p 0xd9ac59729492689a294824418820c2)] ?_
  decide +kernel

theorem step13933 : Forces 14 118 10 [1,3,0,5,0,0,0,7,6,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step13934 : Forces 14 118 10 [1,3,9,5,0,0,0,7,6,0,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step13935 : Forces 14 118 10 [1,3,0,5,9,0,0,7,6,0,0,8,2] [] Required := by
  refine priced 10003 [(886,p 0x6db354916a4154c8314398834518828c2),(127,p 0x36a94a4933c631431882c518828c2),(633,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step13936 : Forces 14 118 10 [1,3,0,5,0,9,0,7,6,0,0,8,2] [] Required := by
  refine priced 9997 [(476,p 0x6db35491aa41528e626414834618830c2),(238,p 0x6d92d4914a41324e61a314824418820c2),(476,p 0x6d7294914a41320e61a314824418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step13937 : Forces 14 118 10 [1,3,0,5,0,0,9,7,6,0,0,8,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c9a241482c518828c2),(513,p 0x1b5ca52489a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step13938 : Forces 14 118 10 [1,3,0,5,0,0,0,7,6,9,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a86ad22d682aaa2394834518828c2),(513,p 0x6cd5a86ad22d682a9a2394834518828c2),(257,p 0x366ad435692a99e31482c418820c2)] ?_
  decide +kernel

theorem step49489 : Forces 14 118 12 [1,3,0,5,0,0,0,7,6,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49490 : Forces 14 118 12 [1,3,11,5,0,0,0,7,6,0,9,8,2] [] Required := by
  refine collision 1 4 10 13 19 ?_
  decide +kernel

theorem step49491 : Forces 14 118 12 [1,3,0,5,11,0,0,7,6,0,9,8,2] [] Required := by
  refine priced 10005 [(469,p 0x1b35491aa4154c9314418834618830c2),(156,p 0x1b354916a4154c8314398834518828c2),(313,p 0x1b2d4914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step87525 : Forces 14 118 13 [1,3,0,5,0,11,0,7,6,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87526 : Forces 14 118 13 [1,3,12,5,0,11,0,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87527 : Forces 14 118 13 [1,3,0,5,12,11,0,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step87528 : Forces 14 118 13 [1,3,0,5,0,11,12,7,6,0,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step87529 : Forces 14 118 13 [1,3,0,5,0,11,0,7,6,12,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49492 : Forces 14 118 12 [1,3,0,5,0,11,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step87525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87526⟩, True.intro⟩, step87527⟩, True.intro⟩, step87528⟩, True.intro⟩, True.intro⟩, step87529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87530 : Forces 14 118 13 [1,3,0,5,0,0,11,7,6,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87531 : Forces 14 118 13 [1,3,12,5,0,0,11,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87532 : Forces 14 118 13 [1,3,0,5,12,0,11,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step160689 : Forces 14 118 15 [1,3,0,5,0,12,11,7,6,0,9,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160690 : Forces 14 118 15 [1,3,14,5,0,12,11,7,6,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step160691 : Forces 14 118 15 [1,3,0,5,14,12,11,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step160692 : Forces 14 118 15 [1,3,0,5,0,12,11,7,6,14,9,8,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step133198 : Forces 14 118 14 [1,3,0,5,0,12,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step160689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160690⟩, True.intro⟩, step160691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87533 : Forces 14 118 13 [1,3,0,5,0,12,11,7,6,0,9,8,2] [] Required := by
  refine advance 7 9 ?_ step133198
  decide +kernel

theorem step87534 : Forces 14 118 13 [1,3,0,5,0,0,11,7,6,12,9,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step49493 : Forces 14 118 12 [1,3,0,5,0,0,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step87530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87531⟩, True.intro⟩, step87532⟩, step87533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49494 : Forces 14 118 12 [1,3,0,5,0,0,0,7,6,11,9,8,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step26819 : Forces 14 118 11 [1,3,0,5,0,0,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step49489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49490⟩, True.intro⟩, step49491⟩, step49492⟩, step49493⟩, True.intro⟩, True.intro⟩, step49494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13939 : Forces 14 118 10 [1,3,0,5,0,0,0,7,6,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step26819
  decide +kernel

theorem step6639 : Forces 14 118 9 [1,3,0,5,0,0,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step13933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13934⟩, True.intro⟩, step13935⟩, step13936⟩, step13937⟩, True.intro⟩, True.intro⟩, step13938⟩, step13939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2981 : Forces 14 118 8 [1,3,0,5,0,0,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step6632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6633⟩, True.intro⟩, step6634⟩, step6635⟩, step6636⟩, True.intro⟩, True.intro⟩, step6637⟩, step6638⟩, step6639⟩, True.intro⟩
  decide +kernel

theorem step2982 : Forces 14 118 8 [1,3,0,5,0,0,0,0,6,7,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x36d9ab50d5a4baa9a2394834518828c2),(1,p 0x1b6cd5a8aa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
