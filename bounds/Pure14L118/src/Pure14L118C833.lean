import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11061 : Forces 14 118 9 [1,0,6,0,0,4,0,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f1883162882),(2,p 0x1b6ca524aa641cc3cd1083122082),(2,p 0x1b294a2688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38721 : Forces 14 118 11 [1,8,6,0,0,4,0,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step38722 : Forces 14 118 11 [1,8,6,10,0,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x6db35492ea9473111ca40c51862883142),(1053,p 0x36a94a493447398314a),(526,p 0x36a94a4933c7398314a)] ?_
  decide +kernel

theorem step38723 : Forces 14 118 11 [1,8,6,0,10,4,0,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38724 : Forces 14 118 11 [1,8,6,0,0,4,10,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step73640 : Forces 14 118 12 [1,8,6,0,0,4,0,10,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step73641 : Forces 14 118 12 [1,8,6,11,0,4,0,10,7,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step73642 : Forces 14 118 12 [1,8,6,0,11,4,0,10,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step73643 : Forces 14 118 12 [1,8,6,0,0,4,11,10,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121049 : Forces 14 118 13 [1,8,6,0,0,4,0,10,7,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121050 : Forces 14 118 13 [1,8,6,12,0,4,0,10,7,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step121051 : Forces 14 118 13 [1,8,6,0,12,4,0,10,7,11,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x1b356a1ab48d5a0a94730939478c41862083102),(357,p 0x1b356a1ab48b5a0a94730939478c41862083102),(715,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step121052 : Forces 14 118 13 [1,8,6,0,0,4,12,10,7,11,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xc5ac6922106)] ?_
  decide +kernel

theorem step121053 : Forces 14 118 13 [1,8,6,0,0,4,0,10,7,11,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step73644 : Forces 14 118 12 [1,8,6,0,0,4,0,10,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step121049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121050⟩, step121051⟩, True.intro⟩, step121052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73645 : Forces 14 118 12 [1,8,6,0,0,4,0,10,7,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38725 : Forces 14 118 11 [1,8,6,0,0,4,0,10,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73641⟩, step73642⟩, True.intro⟩, step73643⟩, True.intro⟩, True.intro⟩, step73644⟩, step73645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73646 : Forces 14 118 12 [1,8,6,0,0,4,0,0,7,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step73647 : Forces 14 118 12 [1,8,6,11,0,4,0,0,7,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step73648 : Forces 14 118 12 [1,8,6,0,11,4,0,0,7,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step73649 : Forces 14 118 12 [1,8,6,0,0,4,11,0,7,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121054 : Forces 14 118 13 [1,8,6,0,0,4,0,11,7,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121055 : Forces 14 118 13 [1,8,6,12,0,4,0,11,7,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step121056 : Forces 14 118 13 [1,8,6,0,12,4,0,11,7,10,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x1b356a1ab48d5a0a94730939478c41862083102),(357,p 0x1b356a1ab48b5a0a94730939478c41862083102),(715,p 0x6ad63c73982108)] ?_
  decide +kernel

theorem step154613 : Forces 14 118 14 [1,8,6,0,0,4,12,11,7,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154614 : Forces 14 118 14 [1,8,6,13,0,4,12,11,7,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step154615 : Forces 14 118 14 [1,8,6,0,13,4,12,11,7,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154616 : Forces 14 118 14 [1,8,6,0,0,4,12,11,7,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step121057 : Forces 14 118 13 [1,8,6,0,0,4,12,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step154613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154614⟩, step154615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121058 : Forces 14 118 13 [1,8,6,0,0,4,0,11,7,10,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73650 : Forces 14 118 12 [1,8,6,0,0,4,0,11,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step121054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121055⟩, step121056⟩, True.intro⟩, step121057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73651 : Forces 14 118 12 [1,8,6,0,0,4,0,0,7,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38726 : Forces 14 118 11 [1,8,6,0,0,4,0,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step73646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73647⟩, step73648⟩, True.intro⟩, step73649⟩, step73650⟩, True.intro⟩, True.intro⟩, step73651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38727 : Forces 14 118 11 [1,8,6,0,0,4,0,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20806 : Forces 14 118 10 [1,8,6,0,0,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step38721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38722⟩, step38723⟩, True.intro⟩, step38724⟩, step38725⟩, True.intro⟩, step38726⟩, step38727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11062 : Forces 14 118 9 [1,8,6,0,0,4,0,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20806
  decide +kernel

theorem step11063 : Forces 14 118 9 [1,0,6,8,0,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0xdb65a9255324e61e394818a3122082),(715,p 0xdb65a9255324e61a314818a3122082)] ?_
  decide +kernel

theorem step11064 : Forces 14 118 9 [1,0,6,0,8,4,0,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0xdb66a9265524e612728f1c831a3082),(384,p 0xdb66a9255524e612728d1883162882),(769,p 0x1b54a52499e39cc10840e1882)] ?_
  decide +kernel

theorem step20807 : Forces 14 118 10 [1,0,6,0,0,4,8,0,7,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f1883162882),(2,p 0xdb6529254941c420c3cd1083122082),(2,p 0x6ca528990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73652 : Forces 14 118 12 [1,9,6,0,0,4,8,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step73653 : Forces 14 118 12 [1,9,6,11,0,4,8,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(256,p 0x36d9aa49529071283111ca40e51862883142),(1026,p 0xdb65a9254941c4a0c3c62902946),(86,p 0x1b54a5249928388418314a),(85,p 0xd94a508420294a)] ?_
  decide +kernel

theorem step73654 : Forces 14 118 12 [1,9,6,0,11,4,8,0,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73655 : Forces 14 118 12 [1,9,6,0,0,4,8,11,7,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdae529229481e68841842082102),(1,p 0x1b54a5247922106),(1,p 0x1b54a5246922106),(2,p 0x5294)] ?_
  decide +kernel

theorem step73656 : Forces 14 118 12 [1,9,6,0,0,4,8,0,7,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062278c41842082102)] ?_
  decide +kernel

theorem step73657 : Forces 14 118 12 [1,9,6,0,0,4,8,0,7,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38728 : Forces 14 118 11 [1,9,6,0,0,4,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step73652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73653⟩, step73654⟩, True.intro⟩, True.intro⟩, step73655⟩, True.intro⟩, step73656⟩, step73657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20808 : Forces 14 118 10 [1,9,6,0,0,4,8,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38728
  decide +kernel

theorem step20809 : Forces 14 118 10 [1,0,6,9,0,4,8,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(254,p 0x6db35492a520e29062239481ca31a3082),(28,p 0x6db35492a4a0e25061e394818a3162882),(650,p 0x6db35492a4a0e25061e314818a3122082),(537,p 0x36a94a493250710830d14a4122082),(28,p 0x529421080e1882)] ?_
  decide +kernel

theorem step20810 : Forces 14 118 10 [1,0,6,0,9,4,8,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20811 : Forces 14 118 10 [1,0,6,0,0,4,8,9,7,0,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x6db35491aa40c51c528c55324831e3882),(257,p 0x36d9aa48b520528e44f1883162882),(769,p 0x1b6ca52452903cd1083122082),(641,p 0xdaa52923c910830e1882)] ?_
  decide +kernel

theorem step20812 : Forces 14 118 10 [1,0,6,0,0,4,8,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20813 : Forces 14 118 10 [1,0,6,0,0,4,8,0,7,0,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11065 : Forces 14 118 9 [1,0,6,0,0,4,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step20807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20808⟩, True.intro⟩, step20809⟩, step20810⟩, True.intro⟩, True.intro⟩, step20811⟩, True.intro⟩, step20812⟩, step20813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11066 : Forces 14 118 9 [1,0,6,0,0,4,0,8,7,0,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0xdb66a9235482a51cc4cf1c831a3082),(384,p 0xdb6629229482649cc3cd1883122082),(769,p 0x6d529492239cc34910830e1882)] ?_
  decide +kernel

theorem step11067 : Forces 14 118 9 [1,0,6,0,0,4,0,0,7,8,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11068 : Forces 14 118 9 [1,0,6,0,0,4,0,0,7,0,8,3,2] [] Required := by
  refine priced 10000 [(114,p 0x6cd524baa49cc44f18831a3082),(57,p 0x6cd524aa649cc44f18831a3082),(115,p 0x6cd524aa649cc44f1883162882),(714,p 0x6cd524aa649cc3cd1883122082),(29,p 0xa5289a239cc34910830e1882),(714,p 0x294a2688e730d10840e1882),(28,p 0x294a2688e730b10840e1882)] ?_
  decide +kernel

theorem step4707 : Forces 14 118 8 [1,0,6,0,0,4,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11062⟩, True.intro⟩, step11063⟩, step11064⟩, True.intro⟩, step11065⟩, step11066⟩, True.intro⟩, step11067⟩, step11068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11069 : Forces 14 118 9 [1,0,6,0,0,4,0,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f1883162882),(2,p 0x1b356a2aaa641cc3cd1083122082),(2,p 0xd5ac9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38729 : Forces 14 118 11 [1,8,6,0,0,4,0,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step38730 : Forces 14 118 11 [1,8,6,10,0,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x6cd5a8daea9473111ca40c51862883142),(285,p 0x1b356a2eaa641cc3c62903146),(858,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step38731 : Forces 14 118 11 [1,8,6,0,10,4,0,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step38732 : Forces 14 118 11 [1,8,6,0,0,4,10,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step73658 : Forces 14 118 12 [1,8,6,0,0,4,0,10,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73659 : Forces 14 118 12 [1,8,6,11,0,4,0,10,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step73660 : Forces 14 118 12 [1,8,6,0,11,4,0,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step73661 : Forces 14 118 12 [1,8,6,0,0,4,11,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121059 : Forces 14 118 13 [1,8,6,0,0,4,0,10,11,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121060 : Forces 14 118 13 [1,8,6,12,0,4,0,10,11,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step121061 : Forces 14 118 13 [1,8,6,0,12,4,0,10,11,7,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step154617 : Forces 14 118 14 [1,8,6,0,0,4,12,10,11,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154618 : Forces 14 118 14 [1,8,6,13,0,4,12,10,11,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step186810 : Forces 14 118 20 [1,8,6,0,13,4,12,10,11,7,0,3,2] [19] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186811 : Forces 14 118 20 [1,8,6,19,13,4,12,10,11,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step186812 : Forces 14 118 20 [1,8,6,0,13,4,12,10,11,7,19,3,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step186663 : Forces 14 118 19 [1,8,6,0,13,4,12,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step186810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186060 : Forces 14 118 18 [1,8,6,0,13,4,12,10,11,7,0,3,2] [] Required := by
  refine advance 8 10 ?_ step186663
  decide +kernel

theorem step184130 : Forces 14 118 17 [1,8,6,0,13,4,12,10,11,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step186060
  decide +kernel

theorem step179243 : Forces 14 118 16 [1,8,6,0,13,4,12,10,11,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step184130
  decide +kernel

theorem step170634 : Forces 14 118 15 [1,8,6,0,13,4,12,10,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step179243
  decide +kernel

theorem step154619 : Forces 14 118 14 [1,8,6,0,13,4,12,10,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170634
  decide +kernel

theorem step154620 : Forces 14 118 14 [1,8,6,0,0,4,12,10,11,7,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step121062 : Forces 14 118 13 [1,8,6,0,0,4,12,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step154617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154618⟩, step154619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121063 : Forces 14 118 13 [1,8,6,0,0,4,0,10,11,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step73662 : Forces 14 118 12 [1,8,6,0,0,4,0,10,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step121059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121060⟩, step121061⟩, True.intro⟩, step121062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73663 : Forces 14 118 12 [1,8,6,0,0,4,0,10,0,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38733 : Forces 14 118 11 [1,8,6,0,0,4,0,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step73658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73659⟩, step73660⟩, True.intro⟩, step73661⟩, True.intro⟩, step73662⟩, True.intro⟩, step73663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73664 : Forces 14 118 12 [1,8,6,0,0,4,0,0,10,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step73665 : Forces 14 118 12 [1,8,6,11,0,4,0,0,10,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step73666 : Forces 14 118 12 [1,8,6,0,11,4,0,0,10,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step73667 : Forces 14 118 12 [1,8,6,0,0,4,11,0,10,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step121064 : Forces 14 118 13 [1,8,6,0,0,4,0,11,10,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step121065 : Forces 14 118 13 [1,8,6,12,0,4,0,11,10,7,0,3,2] [] Required := by
  refine priced 9998 [(185,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(185,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(741,p 0x366ad431692a49cc3c62903146)] ?_
  decide +kernel

theorem step121066 : Forces 14 118 13 [1,8,6,0,12,4,0,11,10,7,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478c41862083102),(715,p 0x62d63c73982108)] ?_
  decide +kernel

theorem step154621 : Forces 14 118 14 [1,8,6,0,0,4,12,11,10,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step154622 : Forces 14 118 14 [1,8,6,13,0,4,12,11,10,7,0,3,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step154623 : Forces 14 118 14 [1,8,6,0,13,4,12,11,10,7,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step154624 : Forces 14 118 14 [1,8,6,0,0,4,12,11,10,7,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121067 : Forces 14 118 13 [1,8,6,0,0,4,12,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step154621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154622⟩, step154623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121068 : Forces 14 118 13 [1,8,6,0,0,4,0,11,10,7,12,3,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step73668 : Forces 14 118 12 [1,8,6,0,0,4,0,11,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step121064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121065⟩, step121066⟩, True.intro⟩, step121067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73669 : Forces 14 118 12 [1,8,6,0,0,4,0,0,10,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38734 : Forces 14 118 11 [1,8,6,0,0,4,0,0,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step73664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73665⟩, step73666⟩, True.intro⟩, step73667⟩, step73668⟩, True.intro⟩, True.intro⟩, step73669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38735 : Forces 14 118 11 [1,8,6,0,0,4,0,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20814 : Forces 14 118 10 [1,8,6,0,0,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step38729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38730⟩, step38731⟩, True.intro⟩, step38732⟩, step38733⟩, step38734⟩, True.intro⟩, step38735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11070 : Forces 14 118 9 [1,8,6,0,0,4,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20814
  decide +kernel

theorem step11071 : Forces 14 118 9 [1,0,6,8,0,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(377,p 0xd9ab51b5d528e62239481ca31a3082),(189,p 0xd9ab51b55524e61e314818a3122082),(377,p 0x6cd5a8aaa990730f18a4122082),(378,p 0x6cd5a8aaa890730d18a4122082),(188,p 0x4d11ce70e1082)] ?_
  decide +kernel

theorem step20815 : Forces 14 118 10 [1,0,6,0,8,4,0,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73670 : Forces 14 118 12 [1,9,6,0,8,4,0,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step73671 : Forces 14 118 12 [1,9,6,11,8,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step73672 : Forces 14 118 12 [1,9,6,0,8,4,11,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step154625 : Forces 14 118 14 [1,9,6,0,8,4,0,11,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step154626 : Forces 14 118 14 [1,9,6,13,8,4,0,11,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step154627 : Forces 14 118 14 [1,9,6,0,8,4,13,11,0,7,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a366250292714930949478e41862083102),(1,p 0xd9ab5152528162106)] ?_
  decide +kernel

theorem step154628 : Forces 14 118 14 [1,9,6,0,8,4,0,11,13,7,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab48d5a0a94730939478e41862083102),(715,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step154629 : Forces 14 118 14 [1,9,6,0,8,4,0,11,0,7,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121069 : Forces 14 118 13 [1,9,6,0,8,4,0,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step154625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154626⟩, True.intro⟩, True.intro⟩, step154627⟩, True.intro⟩, step154628⟩, True.intro⟩, step154629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73673 : Forces 14 118 12 [1,9,6,0,8,4,0,11,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step121069
  decide +kernel

theorem step73674 : Forces 14 118 12 [1,9,6,0,8,4,0,0,11,7,0,3,2] [] Required := by
  refine priced 10005 [(539,p 0x366ad4356936a94730939478c41862083102),(120,p 0x366ad435692aa92730839478c41862083102),(60,p 0x366ad435692a990730839468c41842082102),(958,p 0x18b5913c73982108)] ?_
  decide +kernel

theorem step73675 : Forces 14 118 12 [1,9,6,0,8,4,0,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38736 : Forces 14 118 11 [1,9,6,0,8,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step73670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73671⟩, True.intro⟩, True.intro⟩, step73672⟩, step73673⟩, step73674⟩, True.intro⟩, step73675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20816 : Forces 14 118 10 [1,9,6,0,8,4,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38736
  decide +kernel

theorem step20817 : Forces 14 118 10 [1,0,6,9,8,4,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20818 : Forces 14 118 10 [1,0,6,0,8,4,9,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20819 : Forces 14 118 10 [1,0,6,0,8,4,0,9,0,7,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20820 : Forces 14 118 10 [1,0,6,0,8,4,0,0,9,7,0,3,2] [] Required := by
  refine priced 9996 [(156,p 0x6cd5a86ad26d528e614728f1c831a3082),(781,p 0x6cd5a86ad255524e610728d1883162882),(157,p 0x6ad64cf1ce60e1882),(156,p 0x62d644f1ce60e1882),(156,p 0x18b5911ce70e1882)] ?_
  decide +kernel

theorem step20821 : Forces 14 118 10 [1,0,6,0,8,4,0,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step11072 : Forces 14 118 9 [1,0,6,0,8,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20816⟩, True.intro⟩, step20817⟩, True.intro⟩, True.intro⟩, step20818⟩, step20819⟩, step20820⟩, True.intro⟩, step20821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20822 : Forces 14 118 10 [1,0,6,0,0,4,8,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f1883162882),(2,p 0xd9ab51554941c420c3cd1083122082),(2,p 0x356b26990838d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73676 : Forces 14 118 12 [1,9,6,0,0,4,8,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step73677 : Forces 14 118 12 [1,9,6,11,0,4,8,0,0,7,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad46d529071483111ca40c51862883142),(3,p 0x6cd5a8aaa4a0e21061e3148),(1,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step73678 : Forces 14 118 12 [1,9,6,0,11,4,8,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step154630 : Forces 14 118 14 [1,9,6,0,0,4,8,11,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step154631 : Forces 14 118 14 [1,9,6,13,0,4,8,11,0,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step154632 : Forces 14 118 14 [1,9,6,0,13,4,8,11,0,7,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x1b356a365250292714930949478e41862083102),(371,p 0xd9ab515292812938949868a41842082102),(1111,p 0xd96b5152528122106)] ?_
  decide +kernel

theorem step154633 : Forces 14 118 14 [1,9,6,0,0,4,8,11,13,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692278c41842082102)] ?_
  decide +kernel

theorem step154634 : Forces 14 118 14 [1,9,6,0,0,4,8,11,0,7,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121070 : Forces 14 118 13 [1,9,6,0,0,4,8,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step154630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154631⟩, step154632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154633⟩, True.intro⟩, step154634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73679 : Forces 14 118 12 [1,9,6,0,0,4,8,11,0,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step121070
  decide +kernel

theorem step73680 : Forces 14 118 12 [1,9,6,0,0,4,8,0,11,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25062278c41842082102)] ?_
  decide +kernel

theorem step73681 : Forces 14 118 12 [1,9,6,0,0,4,8,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38737 : Forces 14 118 11 [1,9,6,0,0,4,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step73676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73677⟩, step73678⟩, True.intro⟩, True.intro⟩, step73679⟩, step73680⟩, True.intro⟩, step73681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20823 : Forces 14 118 10 [1,9,6,0,0,4,8,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38737
  decide +kernel

theorem step20824 : Forces 14 118 10 [1,0,6,9,0,4,8,0,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8dae520e250622394818a3162882),(1,p 0x366ad4555250710830f18a4122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step20825 : Forces 14 118 10 [1,0,6,0,9,4,8,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20826 : Forces 14 118 10 [1,0,6,0,0,4,8,9,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20827 : Forces 14 118 10 [1,0,6,0,0,4,8,0,9,7,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a86ad254a41c520c44f1c83162882),(667,p 0x6cd5a86ad254a41c4a0c44d1883122082),(83,p 0x6cd5a86ad254941c4a0c3cd1483122082),(84,p 0x356b10840d10840e1882)] ?_
  decide +kernel

theorem step20828 : Forces 14 118 10 [1,0,6,0,0,4,8,0,0,7,9,3,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step11073 : Forces 14 118 9 [1,0,6,0,0,4,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20823⟩, True.intro⟩, step20824⟩, step20825⟩, True.intro⟩, True.intro⟩, step20826⟩, step20827⟩, True.intro⟩, step20828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20829 : Forces 14 118 10 [1,0,6,0,0,4,0,8,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step73682 : Forces 14 118 12 [1,9,6,0,0,4,0,8,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step73683 : Forces 14 118 12 [1,9,6,11,0,4,0,8,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step73684 : Forces 14 118 12 [1,9,6,0,11,4,0,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step73685 : Forces 14 118 12 [1,9,6,0,0,4,11,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step73686 : Forces 14 118 12 [1,9,6,0,0,4,0,8,11,7,0,3,2] [] Required := by
  refine priced 10001 [(435,p 0x366ad435691ab41528e62678c41862083102),(217,p 0x366ad4356916b41528e62268c41842082102),(435,p 0xd9ab51320e61e68841842082102)] ?_
  decide +kernel

theorem step73687 : Forces 14 118 12 [1,9,6,0,0,4,0,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38738 : Forces 14 118 11 [1,9,6,0,0,4,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step73682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73683⟩, step73684⟩, True.intro⟩, step73685⟩, True.intro⟩, step73686⟩, True.intro⟩, step73687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20830 : Forces 14 118 10 [1,9,6,0,0,4,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38738
  decide +kernel

theorem step20831 : Forces 14 118 10 [1,0,6,9,0,4,0,8,0,7,0,3,2] [] Required := by
  refine priced 10000 [(133,p 0x6cd5a8d96941528e62241481ca31a3082),(334,p 0x6cd5a8d96941524e622394818a3162882),(133,p 0x6cd5a8b94941320e61e314814a3122082),(600,p 0x366ad454a4a0990730f18a4122082),(133,p 0x366ad454a4a0890730d18a4122082),(400,p 0x25290a1082)] ?_
  decide +kernel

theorem step20832 : Forces 14 118 10 [1,0,6,0,9,4,0,8,0,7,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x6cd5a8d9a941528e61272911c831a3082),(178,p 0x6cd5a8d9a941524e610728f18831a3082),(476,p 0x6cd5a8a92941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step20833 : Forces 14 118 10 [1,0,6,0,0,4,9,8,0,7,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step20834 : Forces 14 118 10 [1,0,6,0,0,4,0,8,9,7,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step20835 : Forces 14 118 10 [1,0,6,0,0,4,0,8,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282a51cc4cf1c831a3082),(31,p 0x1b2d282a51cc4cf1c831a3082),(427,p 0x1b29282a49cc44d1883162882),(183,p 0x1929282649cc44d1883162882),(183,p 0x1529282641cc44b1483122082),(122,p 0x1529282641cc3cb1483122082),(609,p 0x1525282239cc34910830e1882),(61,p 0x94a439ce14a50e1882)] ?_
  decide +kernel

theorem step11074 : Forces 14 118 9 [1,0,6,0,0,4,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20830⟩, True.intro⟩, step20831⟩, step20832⟩, True.intro⟩, step20833⟩, True.intro⟩, step20834⟩, True.intro⟩, step20835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11075 : Forces 14 118 9 [1,0,6,0,0,4,0,0,8,7,0,3,2] [] Required := by
  refine priced 10001 [(182,p 0xd9ab50d5a4daa51cc4cf1c831a3082),(485,p 0xd9ab50d5a4aaa49cc44d1883162882),(363,p 0xd9ab50d5a4aaa49cc3cd1483122082),(61,p 0x356b2278e730d10840e1882),(121,p 0x89e39cc14a50e1882)] ?_
  decide +kernel

theorem step11076 : Forces 14 118 9 [1,0,6,0,0,4,0,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(30,p 0x36daa51cc4cf1c831a3082),(31,p 0x36baa51cc4cf1c831a3082),(427,p 0x36aaa49cc44d1883162882),(183,p 0x32aa649cc44d1883162882),(183,p 0x2aaa641cc44b1483122082),(122,p 0x2aaa641cc3cb1483122082),(609,p 0x2a9a239cc34910830e1882),(61,p 0x9a239ce14a50e1882)] ?_
  decide +kernel

theorem step4708 : Forces 14 118 8 [1,0,6,0,0,4,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11070⟩, True.intro⟩, step11071⟩, step11072⟩, True.intro⟩, step11073⟩, step11074⟩, step11075⟩, True.intro⟩, step11076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4709 : Forces 14 118 8 [1,0,6,0,0,4,0,0,0,0,7,3,2] [] Required := by
  refine priced 10003 [(203,p 0xdb6ba649cc44d1883162882),(540,p 0xdb6aa649cc44d1883122082),(203,p 0xdaa9a641cc3cd1483122082),(68,p 0xdaa9a239cc34d1483122082),(878,p 0xba69a239cc34910830e1882)] ?_
  decide +kernel

theorem step4710 : Forces 14 118 8 [1,0,0,6,0,4,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc4472906962882),(2,p 0x36daaaa641cc3c62904922082),(2,p 0xdaa9a688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20836 : Forces 14 118 10 [1,7,0,6,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step20837 : Forces 14 118 10 [1,7,9,6,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb6daaa9273111ca40c51862883142),(3,p 0x1b5d54d120e61a2948),(1,p 0x1b5d54d11ce61a2948),(1,p 0xaa64210),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step20838 : Forces 14 118 10 [1,7,0,6,9,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0xdb6db6a92730939441c834618830c2),(417,p 0xdb6daea92730839441c834618830c2),(208,p 0xdb6dae992730839441c834618830c2),(417,p 0x36aa689e39cc)] ?_
  decide +kernel

theorem step20839 : Forces 14 118 10 [1,7,0,6,0,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

end Pure14L118
