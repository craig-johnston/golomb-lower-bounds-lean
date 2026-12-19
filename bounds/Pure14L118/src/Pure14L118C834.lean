import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38739 : Forces 14 118 11 [1,7,0,6,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step38740 : Forces 14 118 11 [1,7,10,6,0,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xdb2a94941120e61a3148),(1,p 0xdaaa92941120e61a3148),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step38741 : Forces 14 118 11 [1,7,0,6,10,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 68 [(4,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6cb4a0992730839441c834618830c2),(2,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step38742 : Forces 14 118 11 [1,7,0,6,0,4,10,9,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step73688 : Forces 14 118 12 [1,7,0,6,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73689 : Forces 14 118 12 [1,7,11,6,0,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step73690 : Forces 14 118 12 [1,7,0,6,11,4,0,9,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step121071 : Forces 14 118 13 [1,7,0,6,0,4,11,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121072 : Forces 14 118 13 [1,7,12,6,0,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step121073 : Forces 14 118 13 [1,7,0,6,12,4,11,9,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step121074 : Forces 14 118 13 [1,7,0,6,0,4,11,9,10,12,0,3,2] [] Required := by
  refine priced 10001 [(267,p 0x6cd5a86ad235682641483c618830c2),(133,p 0x366ad435692239482c418820c2),(933,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121075 : Forces 14 118 13 [1,7,0,6,0,4,11,9,10,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73691 : Forces 14 118 12 [1,7,0,6,0,4,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step121071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121072⟩, True.intro⟩, step121073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121074⟩, step121075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73692 : Forces 14 118 12 [1,7,0,6,0,4,0,9,10,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab41528e622414834618830c2),(333,p 0xd9ab51324e61e314824418820c2),(334,p 0xd9ab51320e61a314824418820c2)] ?_
  decide +kernel

theorem step121076 : Forces 14 118 13 [1,7,0,6,0,4,0,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121077 : Forces 14 118 13 [1,7,12,6,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step121078 : Forces 14 118 13 [1,7,0,6,12,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121079 : Forces 14 118 13 [1,7,0,6,0,4,12,9,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121080 : Forces 14 118 13 [1,7,0,6,0,4,0,9,10,12,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step73693 : Forces 14 118 12 [1,7,0,6,0,4,0,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step121076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121077⟩, True.intro⟩, step121078⟩, True.intro⟩, step121079⟩, True.intro⟩, True.intro⟩, step121080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38743 : Forces 14 118 11 [1,7,0,6,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73689⟩, True.intro⟩, step73690⟩, True.intro⟩, step73691⟩, True.intro⟩, True.intro⟩, step73692⟩, step73693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38744 : Forces 14 118 11 [1,7,0,6,0,4,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step73694 : Forces 14 118 12 [1,7,0,6,0,4,0,9,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step73695 : Forces 14 118 12 [1,7,11,6,0,4,0,9,0,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step73696 : Forces 14 118 12 [1,7,0,6,11,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73697 : Forces 14 118 12 [1,7,0,6,0,4,11,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121081 : Forces 14 118 13 [1,7,0,6,0,4,0,9,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121082 : Forces 14 118 13 [1,7,12,6,0,4,0,9,11,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step121083 : Forces 14 118 13 [1,7,0,6,12,4,0,9,11,0,10,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step170635 : Forces 14 118 15 [1,7,0,6,0,4,12,9,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170636 : Forces 14 118 15 [1,7,14,6,0,4,12,9,11,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step170637 : Forces 14 118 15 [1,7,0,6,14,4,12,9,11,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step170638 : Forces 14 118 15 [1,7,0,6,0,4,12,9,11,14,10,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step154635 : Forces 14 118 14 [1,7,0,6,0,4,12,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170636⟩, True.intro⟩, step170637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121084 : Forces 14 118 13 [1,7,0,6,0,4,12,9,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154635
  decide +kernel

theorem step121085 : Forces 14 118 13 [1,7,0,6,0,4,0,9,11,12,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step73698 : Forces 14 118 12 [1,7,0,6,0,4,0,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step121081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121082⟩, True.intro⟩, step121083⟩, True.intro⟩, step121084⟩, True.intro⟩, True.intro⟩, step121085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73699 : Forces 14 118 12 [1,7,0,6,0,4,0,9,0,11,10,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38745 : Forces 14 118 11 [1,7,0,6,0,4,0,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step73694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73695⟩, True.intro⟩, step73696⟩, True.intro⟩, step73697⟩, True.intro⟩, step73698⟩, step73699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20840 : Forces 14 118 10 [1,7,0,6,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38740⟩, True.intro⟩, step38741⟩, True.intro⟩, step38742⟩, True.intro⟩, step38743⟩, step38744⟩, step38745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38746 : Forces 14 118 11 [1,7,0,6,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step38747 : Forces 14 118 11 [1,7,10,6,0,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(159,p 0x6db35492aa9473111ca40c51862883142),(158,p 0x6db35492aa92730f1ca40c51862883142),(477,p 0x1b6cb524aa649cc3c62902946),(317,p 0xdb6529255320e61a3148),(476,p 0xdae52924d120e61a3148)] ?_
  decide +kernel

theorem step38748 : Forces 14 118 11 [1,7,0,6,10,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step73700 : Forces 14 118 12 [1,7,0,6,0,4,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121086 : Forces 14 118 13 [1,7,11,6,0,4,10,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step121087 : Forces 14 118 13 [1,7,11,6,12,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step121088 : Forces 14 118 13 [1,7,11,6,0,4,10,12,9,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xdb6529229481e3148),(1,p 0x6d529491a3148)] ?_
  decide +kernel

theorem step154636 : Forces 14 118 14 [1,7,11,6,0,4,10,0,9,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step154637 : Forces 14 118 14 [1,7,11,6,13,4,10,0,9,12,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step154638 : Forces 14 118 14 [1,7,11,6,0,4,10,13,9,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad43c62902946)] ?_
  decide +kernel

theorem step154639 : Forces 14 118 14 [1,7,11,6,0,4,10,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step121089 : Forces 14 118 13 [1,7,11,6,0,4,10,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step154636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154637⟩, True.intro⟩, True.intro⟩, step154638⟩, True.intro⟩, True.intro⟩, step154639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121090 : Forces 14 118 13 [1,7,11,6,0,4,10,0,9,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step73701 : Forces 14 118 12 [1,7,11,6,0,4,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121087⟩, True.intro⟩, True.intro⟩, step121088⟩, True.intro⟩, step121089⟩, step121090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73702 : Forces 14 118 12 [1,7,0,6,11,4,10,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(455,p 0x36d9aa497290714830941442083c618830c2),(151,p 0x1b6cd524a928389418420a34518828c2),(303,p 0x1b6cd524a928389418420a2c418820c2),(455,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step121091 : Forces 14 118 13 [1,7,0,6,0,4,10,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121092 : Forces 14 118 13 [1,7,12,6,0,4,10,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step121093 : Forces 14 118 13 [1,7,0,6,12,4,10,11,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step121094 : Forces 14 118 13 [1,7,0,6,0,4,10,11,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step154640 : Forces 14 118 14 [1,7,0,6,0,4,10,11,9,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step154641 : Forces 14 118 14 [1,7,13,6,0,4,10,11,9,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step154642 : Forces 14 118 14 [1,7,0,6,13,4,10,11,9,0,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step154643 : Forces 14 118 14 [1,7,0,6,0,4,10,11,9,13,12,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step121095 : Forces 14 118 13 [1,7,0,6,0,4,10,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step154640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154641⟩, True.intro⟩, step154642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73703 : Forces 14 118 12 [1,7,0,6,0,4,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121092⟩, True.intro⟩, step121093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121094⟩, step121095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121096 : Forces 14 118 13 [1,7,0,6,0,4,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121097 : Forces 14 118 13 [1,7,12,6,0,4,10,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step121098 : Forces 14 118 13 [1,7,0,6,12,4,10,0,9,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step154644 : Forces 14 118 14 [1,7,0,6,0,4,10,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154645 : Forces 14 118 14 [1,7,13,6,0,4,10,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step154646 : Forces 14 118 14 [1,7,0,6,13,4,10,12,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step154647 : Forces 14 118 14 [1,7,0,6,0,4,10,12,9,11,13,3,2] [] Required := by
  refine priced 5000 [(185,p 0x22394824418820c2),(463,p 0x1e314824418820c2),(278,p 0x1e314824318818c2)] ?_
  decide +kernel

theorem step121099 : Forces 14 118 13 [1,7,0,6,0,4,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154645⟩, True.intro⟩, step154646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121100 : Forces 14 118 13 [1,7,0,6,0,4,10,0,9,11,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73704 : Forces 14 118 12 [1,7,0,6,0,4,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step121096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121097⟩, True.intro⟩, step121098⟩, True.intro⟩, True.intro⟩, step121099⟩, True.intro⟩, True.intro⟩, step121100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73705 : Forces 14 118 12 [1,7,0,6,0,4,10,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38749 : Forces 14 118 11 [1,7,0,6,0,4,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73701⟩, True.intro⟩, step73702⟩, True.intro⟩, True.intro⟩, step73703⟩, True.intro⟩, step73704⟩, step73705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73706 : Forces 14 118 12 [1,7,0,6,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step73707 : Forces 14 118 12 [1,7,11,6,0,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step73708 : Forces 14 118 12 [1,7,0,6,11,4,0,10,9,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x36d9aa48d520a94730939441c834618830c2),(416,p 0x36d9aa48b520992730939441c834618830c2)] ?_
  decide +kernel

theorem step121101 : Forces 14 118 13 [1,7,0,6,0,4,11,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step121102 : Forces 14 118 13 [1,7,12,6,0,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step121103 : Forces 14 118 13 [1,7,0,6,12,4,11,10,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step121104 : Forces 14 118 13 [1,7,0,6,0,4,11,10,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step121105 : Forces 14 118 13 [1,7,0,6,0,4,11,10,9,0,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73709 : Forces 14 118 12 [1,7,0,6,0,4,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step121101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121102⟩, True.intro⟩, step121103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121104⟩, step121105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121106 : Forces 14 118 13 [1,7,0,6,0,4,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step121107 : Forces 14 118 13 [1,7,12,6,0,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step121108 : Forces 14 118 13 [1,7,0,6,12,4,0,10,9,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step121109 : Forces 14 118 13 [1,7,0,6,0,4,12,10,9,11,0,3,2] [] Required := by
  refine priced 10001 [(267,p 0x6cd5a86ad235682641483c618830c2),(133,p 0x366ad435692239482c418820c2),(933,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step121110 : Forces 14 118 13 [1,7,0,6,0,4,0,10,9,11,12,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step73710 : Forces 14 118 12 [1,7,0,6,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step121106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121107⟩, True.intro⟩, step121108⟩, True.intro⟩, step121109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121111 : Forces 14 118 13 [1,7,0,6,0,4,0,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121112 : Forces 14 118 13 [1,7,12,6,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step121113 : Forces 14 118 13 [1,7,0,6,12,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step121114 : Forces 14 118 13 [1,7,0,6,0,4,12,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step121115 : Forces 14 118 13 [1,7,0,6,0,4,0,10,9,12,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1524e622414834518828c2),(416,p 0x1324e61e39482c418820c2),(417,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step73711 : Forces 14 118 12 [1,7,0,6,0,4,0,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step121111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121112⟩, True.intro⟩, step121113⟩, True.intro⟩, step121114⟩, True.intro⟩, True.intro⟩, step121115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38750 : Forces 14 118 11 [1,7,0,6,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73707⟩, True.intro⟩, step73708⟩, True.intro⟩, step73709⟩, True.intro⟩, True.intro⟩, step73710⟩, step73711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73712 : Forces 14 118 12 [1,7,0,6,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step73713 : Forces 14 118 12 [1,7,11,6,0,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step73714 : Forces 14 118 12 [1,7,0,6,11,4,0,0,9,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step121116 : Forces 14 118 13 [1,7,0,6,0,4,11,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121117 : Forces 14 118 13 [1,7,12,6,0,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step121118 : Forces 14 118 13 [1,7,0,6,12,4,11,0,9,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step154648 : Forces 14 118 14 [1,7,0,6,0,4,11,12,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154649 : Forces 14 118 14 [1,7,13,6,0,4,11,12,9,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step154650 : Forces 14 118 14 [1,7,0,6,13,4,11,12,9,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step154651 : Forces 14 118 14 [1,7,0,6,0,4,11,12,9,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step121119 : Forces 14 118 13 [1,7,0,6,0,4,11,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154649⟩, True.intro⟩, step154650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121120 : Forces 14 118 13 [1,7,0,6,0,4,11,0,9,10,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73715 : Forces 14 118 12 [1,7,0,6,0,4,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step121116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121117⟩, True.intro⟩, step121118⟩, True.intro⟩, True.intro⟩, step121119⟩, True.intro⟩, True.intro⟩, step121120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121121 : Forces 14 118 13 [1,7,0,6,0,4,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step121122 : Forces 14 118 13 [1,7,12,6,0,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step121123 : Forces 14 118 13 [1,7,0,6,12,4,0,11,9,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154652 : Forces 14 118 14 [1,7,0,6,0,4,12,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154653 : Forces 14 118 14 [1,7,13,6,0,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step154654 : Forces 14 118 14 [1,7,0,6,13,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step154655 : Forces 14 118 14 [1,7,0,6,0,4,12,11,9,10,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121124 : Forces 14 118 13 [1,7,0,6,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154653⟩, True.intro⟩, step154654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121125 : Forces 14 118 13 [1,7,0,6,0,4,0,11,9,10,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73716 : Forces 14 118 12 [1,7,0,6,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step121121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121122⟩, True.intro⟩, step121123⟩, True.intro⟩, step121124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73717 : Forces 14 118 12 [1,7,0,6,0,4,0,0,9,10,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step38751 : Forces 14 118 11 [1,7,0,6,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step73712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73713⟩, True.intro⟩, step73714⟩, True.intro⟩, step73715⟩, step73716⟩, True.intro⟩, True.intro⟩, step73717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73718 : Forces 14 118 12 [1,7,0,6,0,4,0,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step73719 : Forces 14 118 12 [1,7,11,6,0,4,0,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step73720 : Forces 14 118 12 [1,7,0,6,11,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step73721 : Forces 14 118 12 [1,7,0,6,0,4,11,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step121126 : Forces 14 118 13 [1,7,0,6,0,4,0,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step121127 : Forces 14 118 13 [1,7,12,6,0,4,0,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step121128 : Forces 14 118 13 [1,7,0,6,12,4,0,11,9,0,10,3,2] [] Required := by
  refine priced 10002 [(370,p 0xd9aa48d520a94730939441c834618830c2),(371,p 0xd9aa48d520992730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step170639 : Forces 14 118 15 [1,7,0,6,0,4,12,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step170640 : Forces 14 118 15 [1,7,14,6,0,4,12,11,9,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step170641 : Forces 14 118 15 [1,7,0,6,14,4,12,11,9,0,10,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step170642 : Forces 14 118 15 [1,7,0,6,0,4,12,11,9,14,10,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step154656 : Forces 14 118 14 [1,7,0,6,0,4,12,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step170639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170640⟩, True.intro⟩, step170641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121129 : Forces 14 118 13 [1,7,0,6,0,4,12,11,9,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step154656
  decide +kernel

theorem step121130 : Forces 14 118 13 [1,7,0,6,0,4,0,11,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step73722 : Forces 14 118 12 [1,7,0,6,0,4,0,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step121126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121127⟩, True.intro⟩, step121128⟩, True.intro⟩, step121129⟩, True.intro⟩, True.intro⟩, step121130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73723 : Forces 14 118 12 [1,7,0,6,0,4,0,0,9,11,10,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step38752 : Forces 14 118 11 [1,7,0,6,0,4,0,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step73718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73719⟩, True.intro⟩, step73720⟩, True.intro⟩, step73721⟩, step73722⟩, True.intro⟩, step73723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20841 : Forces 14 118 10 [1,7,0,6,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38747⟩, True.intro⟩, step38748⟩, True.intro⟩, step38749⟩, step38750⟩, True.intro⟩, step38751⟩, step38752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38753 : Forces 14 118 11 [1,7,0,6,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step38754 : Forces 14 118 11 [1,7,10,6,0,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x6cd5a8daea9473111ca40c51862883142),(285,p 0x1b356a2eaa641cc3c62903146),(858,p 0xd9ab51555320e61e3148)] ?_
  decide +kernel

theorem step38755 : Forces 14 118 11 [1,7,0,6,10,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd5a8db6a94730939441c834618830c2),(278,p 0x6cd5a8daea92730839441c834618830c2),(185,p 0x6cd5a8daa992730839439c834518828c2),(185,p 0x366ad455344839839ca24318818c2),(185,p 0x366ad455344739839ca24318818c2)] ?_
  decide +kernel

theorem step73724 : Forces 14 118 12 [1,7,0,6,0,4,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step73725 : Forces 14 118 12 [1,7,11,6,0,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x366ad46d529071483111ca40c51862883142),(3,p 0x6cd5a8aaa4a0e21061e3148),(1,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step73726 : Forces 14 118 12 [1,7,0,6,11,4,10,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step73727 : Forces 14 118 12 [1,7,0,6,0,4,10,11,0,9,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cd4a0524e29262641483c618830c2),(271,p 0x366ad45ca4a04a4e25261e394824418820c2),(810,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step121131 : Forces 14 118 13 [1,7,0,6,0,4,10,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121132 : Forces 14 118 13 [1,7,12,6,0,4,10,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step121133 : Forces 14 118 13 [1,7,0,6,12,4,10,0,11,9,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step154657 : Forces 14 118 14 [1,7,0,6,0,4,10,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154658 : Forces 14 118 14 [1,7,13,6,0,4,10,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step154659 : Forces 14 118 14 [1,7,0,6,13,4,10,12,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step154660 : Forces 14 118 14 [1,7,0,6,0,4,10,12,11,9,13,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step121134 : Forces 14 118 13 [1,7,0,6,0,4,10,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step154657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154658⟩, True.intro⟩, step154659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121135 : Forces 14 118 13 [1,7,0,6,0,4,10,0,11,9,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step73728 : Forces 14 118 12 [1,7,0,6,0,4,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step121131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121132⟩, True.intro⟩, step121133⟩, True.intro⟩, True.intro⟩, step121134⟩, True.intro⟩, True.intro⟩, step121135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73729 : Forces 14 118 12 [1,7,0,6,0,4,10,0,0,9,11,3,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step38756 : Forces 14 118 11 [1,7,0,6,0,4,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step73724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73725⟩, True.intro⟩, step73726⟩, True.intro⟩, True.intro⟩, step73727⟩, step73728⟩, True.intro⟩, step73729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38757 : Forces 14 118 11 [1,7,0,6,0,4,0,10,0,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step73730 : Forces 14 118 12 [1,7,0,6,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step73731 : Forces 14 118 12 [1,7,11,6,0,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step73732 : Forces 14 118 12 [1,7,0,6,11,4,0,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x366ad435692ea92730839439c834518828c2),(185,p 0x366ad431692a990730839439c834518828c2),(185,p 0xd9ab51344839839ca24318818c2)] ?_
  decide +kernel

theorem step121136 : Forces 14 118 13 [1,7,0,6,0,4,11,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step121137 : Forces 14 118 13 [1,7,12,6,0,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step121138 : Forces 14 118 13 [1,7,0,6,12,4,11,0,10,9,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a4a948389418420a34518828c2),(370,p 0xd9ab50d5a4a948389418420a2c418820c2)] ?_
  decide +kernel

theorem step154661 : Forces 14 118 14 [1,7,0,6,0,4,11,12,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154662 : Forces 14 118 14 [1,7,13,6,0,4,11,12,10,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step154663 : Forces 14 118 14 [1,7,0,6,13,4,11,12,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step154664 : Forces 14 118 14 [1,7,0,6,0,4,11,12,10,9,13,3,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step121139 : Forces 14 118 13 [1,7,0,6,0,4,11,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154662⟩, True.intro⟩, step154663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121140 : Forces 14 118 13 [1,7,0,6,0,4,11,0,10,9,12,3,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step73733 : Forces 14 118 12 [1,7,0,6,0,4,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step121136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121137⟩, True.intro⟩, step121138⟩, True.intro⟩, True.intro⟩, step121139⟩, True.intro⟩, True.intro⟩, step121140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121141 : Forces 14 118 13 [1,7,0,6,0,4,0,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step121142 : Forces 14 118 13 [1,7,12,6,0,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step121143 : Forces 14 118 13 [1,7,0,6,12,4,0,11,10,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step154665 : Forces 14 118 14 [1,7,0,6,0,4,12,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step154666 : Forces 14 118 14 [1,7,13,6,0,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step154667 : Forces 14 118 14 [1,7,0,6,13,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step154668 : Forces 14 118 14 [1,7,0,6,0,4,12,11,10,9,13,3,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step121144 : Forces 14 118 13 [1,7,0,6,0,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step154665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154666⟩, True.intro⟩, step154667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121145 : Forces 14 118 13 [1,7,0,6,0,4,0,11,10,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step73734 : Forces 14 118 12 [1,7,0,6,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step121141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121142⟩, True.intro⟩, step121143⟩, True.intro⟩, step121144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73735 : Forces 14 118 12 [1,7,0,6,0,4,0,0,10,9,11,3,2] [] Required := by
  refine priced 10001 [(417,p 0x65524e622414834518828c2),(416,p 0x55324e61e39482c418820c2),(417,p 0x4d320e61a31482c418820c2)] ?_
  decide +kernel

theorem step38758 : Forces 14 118 11 [1,7,0,6,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step73730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73731⟩, True.intro⟩, step73732⟩, True.intro⟩, step73733⟩, step73734⟩, True.intro⟩, True.intro⟩, step73735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38759 : Forces 14 118 11 [1,7,0,6,0,4,0,0,0,9,10,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20842 : Forces 14 118 10 [1,7,0,6,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38754⟩, True.intro⟩, step38755⟩, True.intro⟩, step38756⟩, step38757⟩, step38758⟩, True.intro⟩, step38759⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
