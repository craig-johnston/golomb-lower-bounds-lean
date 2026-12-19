import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12972 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,0,0,2,5] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step12973 : Forces 14 118 10 [1,3,9,8,0,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0xdb66a925d54d11ca40c51852882942),(2,p 0x1b6ca524aa689e3148),(2,p 0x1b294a2689e314a)] ?_
  decide +kernel

theorem step12974 : Forces 14 118 10 [1,3,0,8,9,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(154,p 0xdb66a925d54c9314398834518828c2),(615,p 0xdb66a925d54c8314398834518828c2),(154,p 0xdb66a925534c8314398834518828c2),(154,p 0x1b294a2699e318a24318818c2),(154,p 0x1ab5933c631818c6)] ?_
  decide +kernel

theorem step24330 : Forces 14 118 11 [1,3,0,8,0,9,0,0,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step24331 : Forces 14 118 11 [1,3,10,8,0,9,0,0,6,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step24332 : Forces 14 118 11 [1,3,0,8,10,9,0,0,6,0,0,2,5] [] Required := by
  refine priced 10001 [(455,p 0x6db354932a92730939441c834618830c2),(227,p 0x6db35492ea92730839439c834518828c2),(227,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step45098 : Forces 14 118 12 [1,3,0,8,0,9,10,0,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step45099 : Forces 14 118 12 [1,3,11,8,0,9,10,0,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step45100 : Forces 14 118 12 [1,3,0,8,11,9,10,0,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step83662 : Forces 14 118 13 [1,3,0,8,0,9,10,11,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83663 : Forces 14 118 13 [1,3,12,8,0,9,10,11,6,0,0,2,5] [] Required := by
  refine priced 4 [(1,p 0xdae529229481a2948)] ?_
  decide +kernel

theorem step83664 : Forces 14 118 13 [1,3,0,8,12,9,10,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step83665 : Forces 14 118 13 [1,3,0,8,0,9,10,11,6,12,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d6822394834518828c2),(527,p 0x366ad435691e31482c518828c2)] ?_
  decide +kernel

theorem step83666 : Forces 14 118 13 [1,3,0,8,0,9,10,11,6,0,12,2,5] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step45101 : Forces 14 118 12 [1,3,0,8,0,9,10,11,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83663⟩, True.intro⟩, step83664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83665⟩, step83666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45102 : Forces 14 118 12 [1,3,0,8,0,9,10,0,6,11,0,2,5] [] Required := by
  refine priced 1667 [(145,p 0x366ad435692e520e250622394834518828c2),(24,p 0x366ad435692a520e25061a294824418820c2)] ?_
  decide +kernel

theorem step45103 : Forces 14 118 12 [1,3,0,8,0,9,10,0,6,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c518828c2)] ?_
  decide +kernel

theorem step24333 : Forces 14 118 11 [1,3,0,8,0,9,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45099⟩, True.intro⟩, step45100⟩, True.intro⟩, True.intro⟩, step45101⟩, True.intro⟩, step45102⟩, step45103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45104 : Forces 14 118 12 [1,3,0,8,0,9,0,10,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45105 : Forces 14 118 12 [1,3,11,8,0,9,0,10,6,0,0,2,5] [] Required := by
  refine priced 10002 [(139,p 0x36d9aa48d520b9473131ca40c51862883142),(278,p 0x36d9aa48b520a9273131ca40c51862883142),(416,p 0xdb66a9229482649cc3c62902946),(556,p 0x36a94a4931ce61a2948)] ?_
  decide +kernel

theorem step45106 : Forces 14 118 12 [1,3,0,8,11,9,0,10,6,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83667 : Forces 14 118 13 [1,3,0,8,0,9,11,10,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83668 : Forces 14 118 13 [1,3,12,8,0,9,11,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step83669 : Forces 14 118 13 [1,3,0,8,12,9,11,10,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step83670 : Forces 14 118 13 [1,3,0,8,0,9,11,10,6,12,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d6822394834518828c2),(527,p 0x366ad435691e31482c518828c2)] ?_
  decide +kernel

theorem step131245 : Forces 14 118 14 [1,3,0,8,0,9,11,10,6,0,12,2,5] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131246 : Forces 14 118 14 [1,3,13,8,0,9,11,10,6,0,12,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step131247 : Forces 14 118 14 [1,3,0,8,13,9,11,10,6,0,12,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step131248 : Forces 14 118 14 [1,3,0,8,0,9,11,10,6,13,12,2,5] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step83671 : Forces 14 118 13 [1,3,0,8,0,9,11,10,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step131245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131246⟩, True.intro⟩, step131247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45107 : Forces 14 118 12 [1,3,0,8,0,9,11,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83668⟩, True.intro⟩, step83669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83670⟩, step83671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45108 : Forces 14 118 12 [1,3,0,8,0,9,0,10,6,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83672 : Forces 14 118 13 [1,3,0,8,0,9,0,10,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83673 : Forces 14 118 13 [1,3,12,8,0,9,0,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step83674 : Forces 14 118 13 [1,3,0,8,12,9,0,10,6,0,11,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159806 : Forces 14 118 15 [1,3,0,8,0,9,12,10,6,0,11,2,5] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159807 : Forces 14 118 15 [1,3,14,8,0,9,12,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step159808 : Forces 14 118 15 [1,3,0,8,14,9,12,10,6,0,11,2,5] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step159809 : Forces 14 118 15 [1,3,0,8,0,9,12,10,6,14,11,2,5] [] Required := by
  refine collision 5 8 8 11 31 ?_
  decide +kernel

theorem step131249 : Forces 14 118 14 [1,3,0,8,0,9,12,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step159806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159807⟩, True.intro⟩, step159808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83675 : Forces 14 118 13 [1,3,0,8,0,9,12,10,6,0,11,2,5] [] Required := by
  refine advance 10 12 ?_ step131249
  decide +kernel

theorem step83676 : Forces 14 118 13 [1,3,0,8,0,9,0,10,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45109 : Forces 14 118 12 [1,3,0,8,0,9,0,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83673⟩, True.intro⟩, step83674⟩, True.intro⟩, step83675⟩, True.intro⟩, True.intro⟩, step83676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24334 : Forces 14 118 11 [1,3,0,8,0,9,0,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45105⟩, True.intro⟩, step45106⟩, True.intro⟩, step45107⟩, True.intro⟩, True.intro⟩, step45108⟩, step45109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24335 : Forces 14 118 11 [1,3,0,8,0,9,0,0,6,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad25d524e622394834518828c2),(1,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step24336 : Forces 14 118 11 [1,3,0,8,0,9,0,0,6,0,10,2,5] [] Required := by
  refine priced 10000 [(833,p 0x36629255324e61e31482c518828c2),(417,p 0x36629255324e61e314824418820c2),(1250,p 0x44739c294a)] ?_
  decide +kernel

theorem step12975 : Forces 14 118 10 [1,3,0,8,0,9,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24331⟩, True.intro⟩, step24332⟩, True.intro⟩, step24333⟩, step24334⟩, True.intro⟩, step24335⟩, step24336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12976 : Forces 14 118 10 [1,3,0,8,0,0,9,0,6,0,0,2,5] [] Required := by
  refine priced 10000 [(781,p 0xdb66a9254a41c9a239482c518828c2),(156,p 0xdb6629254941c99e31482c418820c2),(157,p 0xdb252924c941c89e314824418820c2),(156,p 0xdaa52924c941c79a294824418820c2),(469,p 0x16b588420318c)] ?_
  decide +kernel

theorem step24337 : Forces 14 118 11 [1,3,0,8,0,0,0,9,6,0,0,2,5] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step24338 : Forces 14 118 11 [1,3,10,8,0,0,0,9,6,0,0,2,5] [] Required := by
  refine priced 58 [(4,p 0x6db354916a4154d11ca40c51852882942),(2,p 0xdb6529229482689e3148),(2,p 0x6ca52889e314a)] ?_
  decide +kernel

theorem step24339 : Forces 14 118 11 [1,3,0,8,10,0,0,9,6,0,0,2,5] [] Required := by
  refine priced 9997 [(208,p 0x6db35491aa4154c9314418834618830c2),(625,p 0x6db354916a4154c8314398834518828c2),(417,p 0x6ca52889a318a1c318818c2)] ?_
  decide +kernel

theorem step45110 : Forces 14 118 12 [1,3,0,8,0,10,0,9,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step45111 : Forces 14 118 12 [1,3,11,8,0,10,0,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step45112 : Forces 14 118 12 [1,3,0,8,11,10,0,9,6,0,0,2,5] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83677 : Forces 14 118 13 [1,3,0,8,0,10,11,9,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83678 : Forces 14 118 13 [1,3,12,8,0,10,11,9,6,0,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step83679 : Forces 14 118 13 [1,3,0,8,12,10,11,9,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step83680 : Forces 14 118 13 [1,3,0,8,0,10,11,9,6,12,0,2,5] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad22d6822394834518828c2),(527,p 0x366ad435691e31482c518828c2)] ?_
  decide +kernel

theorem step131250 : Forces 14 118 14 [1,3,0,8,0,10,11,9,6,0,12,2,5] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step131251 : Forces 14 118 14 [1,3,13,8,0,10,11,9,6,0,12,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step131252 : Forces 14 118 14 [1,3,0,8,13,10,11,9,6,0,12,2,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step131253 : Forces 14 118 14 [1,3,0,8,0,10,11,9,6,13,12,2,5] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step83681 : Forces 14 118 13 [1,3,0,8,0,10,11,9,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step131250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131251⟩, True.intro⟩, step131252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45113 : Forces 14 118 12 [1,3,0,8,0,10,11,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83678⟩, True.intro⟩, step83679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83680⟩, step83681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45114 : Forces 14 118 12 [1,3,0,8,0,10,0,9,6,11,0,2,5] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83682 : Forces 14 118 13 [1,3,0,8,0,10,0,9,6,0,11,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83683 : Forces 14 118 13 [1,3,12,8,0,10,0,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step83684 : Forces 14 118 13 [1,3,0,8,12,10,0,9,6,0,11,2,5] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159810 : Forces 14 118 15 [1,3,0,8,0,10,12,9,6,0,11,2,5] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159811 : Forces 14 118 15 [1,3,14,8,0,10,12,9,6,0,11,2,5] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step159812 : Forces 14 118 15 [1,3,0,8,14,10,12,9,6,0,11,2,5] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step159813 : Forces 14 118 15 [1,3,0,8,0,10,12,9,6,14,11,2,5] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step131254 : Forces 14 118 14 [1,3,0,8,0,10,12,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step159810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159811⟩, True.intro⟩, step159812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83685 : Forces 14 118 13 [1,3,0,8,0,10,12,9,6,0,11,2,5] [] Required := by
  refine advance 10 12 ?_ step131254
  decide +kernel

theorem step83686 : Forces 14 118 13 [1,3,0,8,0,10,0,9,6,12,11,2,5] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step45115 : Forces 14 118 12 [1,3,0,8,0,10,0,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step83682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83683⟩, True.intro⟩, step83684⟩, True.intro⟩, step83685⟩, True.intro⟩, True.intro⟩, step83686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24340 : Forces 14 118 11 [1,3,0,8,0,10,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45111⟩, True.intro⟩, step45112⟩, True.intro⟩, step45113⟩, True.intro⟩, True.intro⟩, step45114⟩, step45115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45116 : Forces 14 118 12 [1,3,0,8,0,0,10,9,6,0,0,2,5] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step45117 : Forces 14 118 12 [1,3,11,8,0,0,10,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step45118 : Forces 14 118 12 [1,3,0,8,11,0,10,9,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step83687 : Forces 14 118 13 [1,3,0,8,0,11,10,9,6,0,0,2,5] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step83688 : Forces 14 118 13 [1,3,12,8,0,11,10,9,6,0,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step83689 : Forces 14 118 13 [1,3,0,8,12,11,10,9,6,0,0,2,5] [] Required := by
  refine priced 10004 [(938,p 0x36d9aa48a520528e2c518828c2),(312,p 0xdaa529224418818c2),(625,p 0x5ad6)] ?_
  decide +kernel

theorem step83690 : Forces 14 118 13 [1,3,0,8,0,11,10,9,6,12,0,2,5] [] Required := by
  refine priced 10002 [(714,p 0x366ad431692239482c518820c2),(715,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step83691 : Forces 14 118 13 [1,3,0,8,0,11,10,9,6,0,12,2,5] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step45119 : Forces 14 118 12 [1,3,0,8,0,11,10,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step83687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83688⟩, True.intro⟩, step83689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83690⟩, step83691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45120 : Forces 14 118 12 [1,3,0,8,0,0,10,9,6,11,0,2,5] [] Required := by
  refine priced 10003 [(80,p 0x1b356a1ab48d5a09a6394834618830c2),(16,p 0x1b356a1ab48b5a09a6394834618830c2),(605,p 0x1b356a1ab48b5a09a2394834518828c2),(127,p 0xd9ab50c5a499e31482c418820c2),(159,p 0xd98b50b5a499e294824418820c2),(32,p 0xd5ac79a294824418820c2),(255,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step45121 : Forces 14 118 12 [1,3,0,8,0,0,10,9,6,0,11,2,5] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c9a239482c518828c2),(417,p 0x54a52479a294824418820c2),(417,p 0x1a294a)] ?_
  decide +kernel

theorem step24341 : Forces 14 118 11 [1,3,0,8,0,0,10,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step45116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45117⟩, True.intro⟩, step45118⟩, step45119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step45120⟩, step45121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24342 : Forces 14 118 11 [1,3,0,8,0,0,0,9,6,10,0,2,5] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d682a9a2394834518828c2),(1,p 0x1b356a2689e314824418820c2)] ?_
  decide +kernel

theorem step24343 : Forces 14 118 11 [1,3,0,8,0,0,0,9,6,0,10,2,5] [] Required := by
  refine priced 10000 [(278,p 0x366a9231482a9a239482c518828c2),(833,p 0x36629229482699e31482c518828c2),(556,p 0x79a294a),(833,p 0x1e318c)] ?_
  decide +kernel

theorem step12977 : Forces 14 118 10 [1,3,0,8,0,0,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step24337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24338⟩, True.intro⟩, step24339⟩, step24340⟩, step24341⟩, True.intro⟩, True.intro⟩, step24342⟩, step24343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12978 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,9,0,2,5] [] Required := by
  refine priced 1667 [(145,p 0xd9ab50d5a4baa9a2394834518828c2),(24,p 0xd9ab50d5a4aa679a294824418820c2)] ?_
  decide +kernel

theorem step12979 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,0,9,2,5] [] Required := by
  refine priced 10005 [(152,p 0x6cd524caa9a6394834518828c2),(606,p 0x6cd524aa699e39482c518828c2),(303,p 0x6cd524aa699e31482c418820c2),(909,p 0x4cf34529418c6),(454,p 0x1e318c)] ?_
  decide +kernel

theorem step6133 : Forces 14 118 9 [1,3,0,8,0,0,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step12972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12973⟩, True.intro⟩, step12974⟩, step12975⟩, step12976⟩, step12977⟩, True.intro⟩, step12978⟩, step12979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6134 : Forces 14 118 9 [1,3,0,0,8,0,0,0,6,0,0,2,5] [] Required := by
  refine priced 10001 [(143,p 0x1b6cd524caa992628f34618830c2),(143,p 0x1b6cd524caa992628f34518828c2),(285,p 0x1b6cd524aaa990628f2c518828c2),(286,p 0x1b6cd524aa6990628d2c518828c2),(572,p 0x1b54a5249a278c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
