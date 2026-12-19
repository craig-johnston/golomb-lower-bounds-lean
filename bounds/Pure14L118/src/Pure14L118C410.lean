import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31693 : Forces 14 118 11 [1,3,0,6,0,9,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step31694 : Forces 14 118 11 [1,3,10,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step58404 : Forces 14 118 12 [1,3,0,6,10,9,0,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36daea92730839439c834518828c2),(2,p 0x1b5554c839839ca24418820c2),(2,p 0xaa69a239cc1c318818c2)] ?_
  decide +kernel

theorem step58405 : Forces 14 118 12 [1,3,11,6,10,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step58406 : Forces 14 118 12 [1,3,0,6,10,9,11,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xdae9928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step100101 : Forces 14 118 13 [1,3,0,6,10,9,0,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100102 : Forces 14 118 13 [1,3,12,6,10,9,0,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100103 : Forces 14 118 13 [1,3,0,6,10,9,12,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5024418820c2),(1666,p 0x2a4a52),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step165278 : Forces 14 118 15 [1,3,0,6,10,9,0,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165279 : Forces 14 118 15 [1,3,14,6,10,9,0,11,12,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165280 : Forces 14 118 15 [1,3,0,6,10,9,14,11,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165281 : Forces 14 118 15 [1,3,0,6,10,9,0,11,12,14,8,5,2] [] Required := by
  refine priced 9997 [(833,p 0x992730839439c834618830c2),(2500,p 0x39ce)] ?_
  decide +kernel

theorem step140876 : Forces 14 118 14 [1,3,0,6,10,9,0,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165280⟩, True.intro⟩, True.intro⟩, step165281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100104 : Forces 14 118 13 [1,3,0,6,10,9,0,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140876
  decide +kernel

theorem step100105 : Forces 14 118 13 [1,3,0,6,10,9,0,11,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step58407 : Forces 14 118 12 [1,3,0,6,10,9,0,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100103⟩, True.intro⟩, step100104⟩, step100105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58408 : Forces 14 118 12 [1,3,0,6,10,9,0,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b35492e992730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0x2239ce)] ?_
  decide +kernel

theorem step58409 : Forces 14 118 12 [1,3,0,6,10,9,0,0,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step31695 : Forces 14 118 11 [1,3,0,6,10,9,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58406⟩, step58407⟩, step58408⟩, step58409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58410 : Forces 14 118 12 [1,3,0,6,0,9,10,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step58411 : Forces 14 118 12 [1,3,11,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step58412 : Forces 14 118 12 [1,3,0,6,11,9,10,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x6d74c941c420c2c418820c2),(1428,p 0xaa64210),(1429,p 0x264210)] ?_
  decide +kernel

theorem step100106 : Forces 14 118 13 [1,3,0,6,0,9,10,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100107 : Forces 14 118 13 [1,3,12,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100108 : Forces 14 118 13 [1,3,0,6,12,9,10,11,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165282 : Forces 14 118 15 [1,3,0,6,0,9,10,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165283 : Forces 14 118 15 [1,3,14,6,0,9,10,11,12,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165284 : Forces 14 118 15 [1,3,0,6,14,9,10,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step165285 : Forces 14 118 15 [1,3,0,6,0,9,10,11,12,14,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step140877 : Forces 14 118 14 [1,3,0,6,0,9,10,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165283⟩, True.intro⟩, step165284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100109 : Forces 14 118 13 [1,3,0,6,0,9,10,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140877
  decide +kernel

theorem step100110 : Forces 14 118 13 [1,3,0,6,0,9,10,11,0,12,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a5025271a314824418820c2),(3333,p 0x94a4294a)] ?_
  decide +kernel

theorem step58413 : Forces 14 118 12 [1,3,0,6,0,9,10,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100107⟩, True.intro⟩, step100108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100109⟩, step100110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100111 : Forces 14 118 13 [1,3,0,6,0,9,10,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100112 : Forces 14 118 13 [1,3,12,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165286 : Forces 14 118 15 [1,3,0,6,12,9,10,0,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165287 : Forces 14 118 15 [1,3,14,6,12,9,10,0,11,0,8,5,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step182001 : Forces 14 118 17 [1,3,0,6,12,9,10,14,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182002 : Forces 14 118 17 [1,3,16,6,12,9,10,14,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step182003 : Forces 14 118 17 [1,3,0,6,12,9,10,14,11,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step175877 : Forces 14 118 16 [1,3,0,6,12,9,10,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165288 : Forces 14 118 15 [1,3,0,6,12,9,10,14,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175877
  decide +kernel

theorem step165289 : Forces 14 118 15 [1,3,0,6,12,9,10,0,11,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step140878 : Forces 14 118 14 [1,3,0,6,12,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165288⟩, True.intro⟩, step165289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100113 : Forces 14 118 13 [1,3,0,6,12,9,10,0,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140878
  decide +kernel

theorem step165290 : Forces 14 118 15 [1,3,0,6,0,9,10,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165291 : Forces 14 118 15 [1,3,14,6,0,9,10,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step165292 : Forces 14 118 15 [1,3,0,6,14,9,10,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step165293 : Forces 14 118 15 [1,3,0,6,0,9,10,12,11,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step140879 : Forces 14 118 14 [1,3,0,6,0,9,10,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165291⟩, True.intro⟩, step165292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100114 : Forces 14 118 13 [1,3,0,6,0,9,10,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140879
  decide +kernel

theorem step100115 : Forces 14 118 13 [1,3,0,6,0,9,10,0,11,12,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step58414 : Forces 14 118 12 [1,3,0,6,0,9,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100112⟩, True.intro⟩, step100113⟩, True.intro⟩, True.intro⟩, step100114⟩, True.intro⟩, step100115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58415 : Forces 14 118 12 [1,3,0,6,0,9,10,0,0,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step31696 : Forces 14 118 11 [1,3,0,6,0,9,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58411⟩, True.intro⟩, step58412⟩, True.intro⟩, True.intro⟩, step58413⟩, step58414⟩, step58415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58416 : Forces 14 118 12 [1,3,0,6,0,9,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step58417 : Forces 14 118 12 [1,3,11,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100116 : Forces 14 118 13 [1,3,0,6,11,9,0,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100117 : Forces 14 118 13 [1,3,12,6,11,9,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165294 : Forces 14 118 15 [1,3,0,6,11,9,12,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165295 : Forces 14 118 15 [1,3,14,6,11,9,12,10,0,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step182004 : Forces 14 118 17 [1,3,0,6,11,9,12,10,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182005 : Forces 14 118 17 [1,3,16,6,11,9,12,10,14,0,8,5,2] [] Required := by
  refine collision 1 5 6 9 36 ?_
  decide +kernel

theorem step182006 : Forces 14 118 17 [1,3,0,6,11,9,12,10,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step175878 : Forces 14 118 16 [1,3,0,6,11,9,12,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165296 : Forces 14 118 15 [1,3,0,6,11,9,12,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175878
  decide +kernel

theorem step165297 : Forces 14 118 15 [1,3,0,6,11,9,12,10,0,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step140880 : Forces 14 118 14 [1,3,0,6,11,9,12,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165296⟩, step165297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100118 : Forces 14 118 13 [1,3,0,6,11,9,12,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140880
  decide +kernel

theorem step165298 : Forces 14 118 15 [1,3,0,6,11,9,0,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165299 : Forces 14 118 15 [1,3,14,6,11,9,0,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step182007 : Forces 14 118 17 [1,3,0,6,11,9,14,10,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182008 : Forces 14 118 17 [1,3,16,6,11,9,14,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step182009 : Forces 14 118 17 [1,3,0,6,11,9,14,10,12,16,8,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step175879 : Forces 14 118 16 [1,3,0,6,11,9,14,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165300 : Forces 14 118 15 [1,3,0,6,11,9,14,10,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175879
  decide +kernel

theorem step165301 : Forces 14 118 15 [1,3,0,6,11,9,0,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140881 : Forces 14 118 14 [1,3,0,6,11,9,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165300⟩, True.intro⟩, True.intro⟩, step165301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100119 : Forces 14 118 13 [1,3,0,6,11,9,0,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140881
  decide +kernel

theorem step100120 : Forces 14 118 13 [1,3,0,6,11,9,0,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step58418 : Forces 14 118 12 [1,3,0,6,11,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100118⟩, True.intro⟩, step100119⟩, step100120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100121 : Forces 14 118 13 [1,3,0,6,0,9,11,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step100122 : Forces 14 118 13 [1,3,12,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100123 : Forces 14 118 13 [1,3,0,6,12,9,11,10,0,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165302 : Forces 14 118 15 [1,3,0,6,0,9,11,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165303 : Forces 14 118 15 [1,3,14,6,0,9,11,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step165304 : Forces 14 118 15 [1,3,0,6,14,9,11,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step165305 : Forces 14 118 15 [1,3,0,6,0,9,11,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140882 : Forces 14 118 14 [1,3,0,6,0,9,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165303⟩, True.intro⟩, step165304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100124 : Forces 14 118 13 [1,3,0,6,0,9,11,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140882
  decide +kernel

theorem step100125 : Forces 14 118 13 [1,3,0,6,0,9,11,10,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step58419 : Forces 14 118 12 [1,3,0,6,0,9,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step100121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100122⟩, True.intro⟩, step100123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100124⟩, step100125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100126 : Forces 14 118 13 [1,3,0,6,0,9,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step100127 : Forces 14 118 13 [1,3,12,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100128 : Forces 14 118 13 [1,3,0,6,12,9,0,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100129 : Forces 14 118 13 [1,3,0,6,0,9,12,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100130 : Forces 14 118 13 [1,3,0,6,0,9,0,10,11,12,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58420 : Forces 14 118 12 [1,3,0,6,0,9,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step100126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100127⟩, True.intro⟩, step100128⟩, True.intro⟩, step100129⟩, True.intro⟩, True.intro⟩, step100130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58421 : Forces 14 118 12 [1,3,0,6,0,9,0,10,0,11,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step31697 : Forces 14 118 11 [1,3,0,6,0,9,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step58416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58417⟩, True.intro⟩, step58418⟩, True.intro⟩, step58419⟩, True.intro⟩, step58420⟩, step58421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58422 : Forces 14 118 12 [1,3,0,6,0,9,0,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step58423 : Forces 14 118 12 [1,3,11,6,0,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step100131 : Forces 14 118 13 [1,3,0,6,11,9,0,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step100132 : Forces 14 118 13 [1,3,12,6,11,9,0,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100133 : Forces 14 118 13 [1,3,0,6,11,9,12,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c420c2c518828c2),(3,p 0x4210)] ?_
  decide +kernel

theorem step165306 : Forces 14 118 15 [1,3,0,6,11,9,0,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step165307 : Forces 14 118 15 [1,3,14,6,11,9,0,12,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step165308 : Forces 14 118 15 [1,3,0,6,11,9,14,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 8 26 ?_
  decide +kernel

theorem step165309 : Forces 14 118 15 [1,3,0,6,11,9,0,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140883 : Forces 14 118 14 [1,3,0,6,11,9,0,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165308⟩, True.intro⟩, True.intro⟩, step165309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100134 : Forces 14 118 13 [1,3,0,6,11,9,0,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140883
  decide +kernel

theorem step100135 : Forces 14 118 13 [1,3,0,6,11,9,0,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step58424 : Forces 14 118 12 [1,3,0,6,11,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100133⟩, step100134⟩, True.intro⟩, step100135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100136 : Forces 14 118 13 [1,3,0,6,0,9,11,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step100137 : Forces 14 118 13 [1,3,12,6,0,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165310 : Forces 14 118 15 [1,3,0,6,12,9,11,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165311 : Forces 14 118 15 [1,3,14,6,12,9,11,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step182010 : Forces 14 118 17 [1,3,0,6,12,9,11,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182011 : Forces 14 118 17 [1,3,16,6,12,9,11,14,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step182012 : Forces 14 118 17 [1,3,0,6,12,9,11,14,10,16,8,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step175880 : Forces 14 118 16 [1,3,0,6,12,9,11,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165312 : Forces 14 118 15 [1,3,0,6,12,9,11,14,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step175880
  decide +kernel

theorem step165313 : Forces 14 118 15 [1,3,0,6,12,9,11,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step140884 : Forces 14 118 14 [1,3,0,6,12,9,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165312⟩, True.intro⟩, step165313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100138 : Forces 14 118 13 [1,3,0,6,12,9,11,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140884
  decide +kernel

theorem step165314 : Forces 14 118 15 [1,3,0,6,0,9,11,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step165315 : Forces 14 118 15 [1,3,14,6,0,9,11,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step165316 : Forces 14 118 15 [1,3,0,6,14,9,11,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step165317 : Forces 14 118 15 [1,3,0,6,0,9,11,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step140885 : Forces 14 118 14 [1,3,0,6,0,9,11,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165315⟩, True.intro⟩, step165316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100139 : Forces 14 118 13 [1,3,0,6,0,9,11,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step140885
  decide +kernel

theorem step100140 : Forces 14 118 13 [1,3,0,6,0,9,11,0,10,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step58425 : Forces 14 118 12 [1,3,0,6,0,9,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100137⟩, True.intro⟩, step100138⟩, True.intro⟩, True.intro⟩, step100139⟩, True.intro⟩, step100140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100141 : Forces 14 118 13 [1,3,0,6,0,9,0,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step100142 : Forces 14 118 13 [1,3,12,6,0,9,0,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step100143 : Forces 14 118 13 [1,3,0,6,12,9,0,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step100144 : Forces 14 118 13 [1,3,0,6,0,9,12,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step100145 : Forces 14 118 13 [1,3,0,6,0,9,0,11,10,12,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1524e622394834518828c2),(1,p 0x1524e62239482c518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step58426 : Forces 14 118 12 [1,3,0,6,0,9,0,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step100141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100142⟩, True.intro⟩, step100143⟩, True.intro⟩, step100144⟩, True.intro⟩, True.intro⟩, step100145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58427 : Forces 14 118 12 [1,3,0,6,0,9,0,0,10,11,8,5,2] [] Required := by
  refine priced 10000 [(175,p 0x5d524e622414834518828c2),(351,p 0x5d524e622394834518828c2),(176,p 0x55324e61e39482c518828c2),(351,p 0x55320e61e314824418820c2),(175,p 0x4d320e61a314824418820c2),(176,p 0x2239ce),(175,p 0x4210)] ?_
  decide +kernel

theorem step31698 : Forces 14 118 11 [1,3,0,6,0,9,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step58422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58423⟩, True.intro⟩, step58424⟩, True.intro⟩, step58425⟩, step58426⟩, True.intro⟩, step58427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31699 : Forces 14 118 11 [1,3,0,6,0,9,0,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17307 : Forces 14 118 10 [1,3,0,6,0,9,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step31693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31694⟩, True.intro⟩, step31695⟩, True.intro⟩, step31696⟩, step31697⟩, step31698⟩, step31699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
