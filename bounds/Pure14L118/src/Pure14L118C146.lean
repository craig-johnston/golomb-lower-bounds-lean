import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26235 : Forces 14 118 11 [1,6,0,9,0,8,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step26236 : Forces 14 118 11 [1,6,10,9,0,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(741,p 0x6db35492aa92730f18a40c51852882942),(370,p 0xdaa52925531ce61a2948),(741,p 0xdaa52924d11ce61a2948)] ?_
  decide +kernel

theorem step26237 : Forces 14 118 11 [1,6,0,9,10,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step48497 : Forces 14 118 12 [1,6,0,9,0,8,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48498 : Forces 14 118 12 [1,6,11,9,0,8,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48499 : Forces 14 118 12 [1,6,0,9,11,8,10,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86633 : Forces 14 118 13 [1,6,0,9,0,8,10,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86634 : Forces 14 118 13 [1,6,12,9,0,8,10,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86635 : Forces 14 118 13 [1,6,0,9,12,8,10,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step86636 : Forces 14 118 13 [1,6,0,9,0,8,10,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step132778 : Forces 14 118 14 [1,6,0,9,0,8,10,11,4,0,12,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step132779 : Forces 14 118 14 [1,6,13,9,0,8,10,11,4,0,12,2,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step132780 : Forces 14 118 14 [1,6,0,9,13,8,10,11,4,0,12,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step132781 : Forces 14 118 14 [1,6,0,9,0,8,10,11,4,13,12,2,3] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step86637 : Forces 14 118 13 [1,6,0,9,0,8,10,11,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step132778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132779⟩, True.intro⟩, step132780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48500 : Forces 14 118 12 [1,6,0,9,0,8,10,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86634⟩, True.intro⟩, step86635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86636⟩, step86637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48501 : Forces 14 118 12 [1,6,0,9,0,8,10,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86638 : Forces 14 118 13 [1,6,0,9,0,8,10,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step86639 : Forces 14 118 13 [1,6,12,9,0,8,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step160581 : Forces 14 118 15 [1,6,0,9,12,8,10,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160582 : Forces 14 118 15 [1,6,14,9,12,8,10,0,4,0,11,2,3] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step160583 : Forces 14 118 15 [1,6,0,9,12,8,10,14,4,0,11,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step160584 : Forces 14 118 15 [1,6,0,9,12,8,10,0,4,14,11,2,3] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step132782 : Forces 14 118 14 [1,6,0,9,12,8,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160583⟩, True.intro⟩, step160584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86640 : Forces 14 118 13 [1,6,0,9,12,8,10,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132782
  decide +kernel

theorem step86641 : Forces 14 118 13 [1,6,0,9,0,8,10,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86642 : Forces 14 118 13 [1,6,0,9,0,8,10,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48502 : Forces 14 118 12 [1,6,0,9,0,8,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86639⟩, True.intro⟩, step86640⟩, True.intro⟩, True.intro⟩, step86641⟩, True.intro⟩, step86642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26238 : Forces 14 118 11 [1,6,0,9,0,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48498⟩, True.intro⟩, step48499⟩, True.intro⟩, True.intro⟩, step48500⟩, True.intro⟩, step48501⟩, step48502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48503 : Forces 14 118 12 [1,6,0,9,0,8,0,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86643 : Forces 14 118 13 [1,6,11,9,0,8,0,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86644 : Forces 14 118 13 [1,6,11,9,12,8,0,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step86645 : Forces 14 118 13 [1,6,11,9,0,8,12,10,4,0,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step86646 : Forces 14 118 13 [1,6,11,9,0,8,0,10,4,12,0,2,3] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step86647 : Forces 14 118 13 [1,6,11,9,0,8,0,10,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48504 : Forces 14 118 12 [1,6,11,9,0,8,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86644⟩, True.intro⟩, step86645⟩, True.intro⟩, True.intro⟩, step86646⟩, step86647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48505 : Forces 14 118 12 [1,6,0,9,11,8,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86648 : Forces 14 118 13 [1,6,0,9,0,8,11,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86649 : Forces 14 118 13 [1,6,12,9,0,8,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86650 : Forces 14 118 13 [1,6,0,9,12,8,11,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step86651 : Forces 14 118 13 [1,6,0,9,0,8,11,10,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86652 : Forces 14 118 13 [1,6,0,9,0,8,11,10,4,0,12,2,3] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step48506 : Forces 14 118 12 [1,6,0,9,0,8,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86649⟩, True.intro⟩, step86650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86651⟩, step86652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48507 : Forces 14 118 12 [1,6,0,9,0,8,0,10,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48508 : Forces 14 118 12 [1,6,0,9,0,8,0,10,4,0,11,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b35491aa41524e622394834518828c2),(454,p 0x1b354914a41324e61e31482c418820c2),(2273,p 0xe738529418c6)] ?_
  decide +kernel

theorem step26239 : Forces 14 118 11 [1,6,0,9,0,8,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48504⟩, True.intro⟩, step48505⟩, True.intro⟩, step48506⟩, True.intro⟩, True.intro⟩, step48507⟩, step48508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26240 : Forces 14 118 11 [1,6,0,9,0,8,0,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(278,p 0x6cd5a86ad265528e622394834618830c2),(278,p 0x6cd5a86ad255528e622394834518828c2),(555,p 0x6cd5a862d255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step48509 : Forces 14 118 12 [1,6,0,9,0,8,0,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step48510 : Forces 14 118 12 [1,6,11,9,0,8,0,0,4,0,10,2,3] [] Required := by
  refine priced 10000 [(769,p 0x6cd524aa649cc3c62902946),(769,p 0x2a52924cf1ce61a2948),(770,p 0x52944cf1ce61a2948),(769,p 0x14a5133c7398294a)] ?_
  decide +kernel

theorem step48511 : Forces 14 118 12 [1,6,0,9,11,8,0,0,4,0,10,2,3] [] Required := by
  refine priced 20 [(1,p 0x1b354932992730839439c834518828c2),(1,p 0x1b35492a992730739439c834518828c2),(3,p 0x2239ce)] ?_
  decide +kernel

theorem step48512 : Forces 14 118 12 [1,6,0,9,0,8,11,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step48513 : Forces 14 118 12 [1,6,0,9,0,8,0,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48514 : Forces 14 118 12 [1,6,0,9,0,8,0,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26241 : Forces 14 118 11 [1,6,0,9,0,8,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48510⟩, True.intro⟩, step48511⟩, True.intro⟩, step48512⟩, step48513⟩, True.intro⟩, step48514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13616 : Forces 14 118 10 [1,6,0,9,0,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26236⟩, True.intro⟩, step26237⟩, True.intro⟩, step26238⟩, step26239⟩, True.intro⟩, step26240⟩, step26241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26242 : Forces 14 118 11 [1,6,0,0,9,8,0,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step26243 : Forces 14 118 11 [1,6,10,0,9,8,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step26244 : Forces 14 118 11 [1,6,0,10,9,8,0,0,4,0,0,2,3] [] Required := by
  refine priced 10006 [(313,p 0x6db354932a92730939441c834618830c2),(312,p 0x6db35492ea92730939439c834518828c2),(313,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step48515 : Forces 14 118 12 [1,6,0,0,9,8,10,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step48516 : Forces 14 118 12 [1,6,11,0,9,8,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step48517 : Forces 14 118 12 [1,6,0,11,9,8,10,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48518 : Forces 14 118 12 [1,6,0,0,9,8,10,11,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step48519 : Forces 14 118 12 [1,6,0,0,9,8,10,0,4,11,0,2,3] [] Required := by
  refine priced 5001 [(121,p 0x366ad4356936520e290612828f34518828c2),(282,p 0x366ad435692e520e250610828f34518828c2),(81,p 0x1b356a1ab495250710830d2c418820c2)] ?_
  decide +kernel

theorem step86653 : Forces 14 118 13 [1,6,0,0,9,8,10,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step86654 : Forces 14 118 13 [1,6,12,0,9,8,10,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step86655 : Forces 14 118 13 [1,6,0,12,9,8,10,0,4,0,11,2,3] [] Required := by
  refine priced 20 [(1,p 0x6cd524b9483894184a0a34518828c2),(1,p 0x6cd524a9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step86656 : Forces 14 118 13 [1,6,0,0,9,8,10,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86657 : Forces 14 118 13 [1,6,0,0,9,8,10,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48520 : Forces 14 118 12 [1,6,0,0,9,8,10,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86654⟩, step86655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86656⟩, True.intro⟩, step86657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26245 : Forces 14 118 11 [1,6,0,0,9,8,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48516⟩, step48517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48518⟩, True.intro⟩, step48519⟩, step48520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26246 : Forces 14 118 11 [1,6,0,0,9,8,0,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26247 : Forces 14 118 11 [1,6,0,0,9,8,0,0,4,10,0,2,3] [] Required := by
  refine priced 80 [(1,p 0x6cd5a86ad26d528e612728f34518828c2),(5,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x6cd5a86ad255524e60e728d2c418820c2),(2,p 0x739c18c6)] ?_
  decide +kernel

theorem step48521 : Forces 14 118 12 [1,6,0,0,9,8,0,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step48522 : Forces 14 118 12 [1,6,11,0,9,8,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step48523 : Forces 14 118 12 [1,6,0,11,9,8,0,0,4,0,10,2,3] [] Required := by
  refine priced 10002 [(455,p 0x1b354936a92730939439c834618830c2),(454,p 0x1b35492a992730839439c834518828c2),(455,p 0x2239ce),(454,p 0x39ce)] ?_
  decide +kernel

theorem step132783 : Forces 14 118 14 [1,6,0,0,9,8,11,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132784 : Forces 14 118 14 [1,6,13,0,9,8,11,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step160585 : Forces 14 118 15 [1,6,0,13,9,8,11,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160586 : Forces 14 118 15 [1,6,14,13,9,8,11,0,4,0,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a),(1,p 0xa5284a10)] ?_
  decide +kernel

theorem step180705 : Forces 14 118 17 [1,6,0,13,9,8,11,14,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180706 : Forces 14 118 17 [1,6,16,13,9,8,11,14,4,0,10,2,3] [] Required := by
  refine collision 2 4 6 9 29 ?_
  decide +kernel

theorem step180707 : Forces 14 118 17 [1,6,0,13,9,8,11,14,4,16,10,2,3] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step173700 : Forces 14 118 16 [1,6,0,13,9,8,11,14,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160587 : Forces 14 118 15 [1,6,0,13,9,8,11,14,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173700
  decide +kernel

theorem step160588 : Forces 14 118 15 [1,6,0,13,9,8,11,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step132785 : Forces 14 118 14 [1,6,0,13,9,8,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160587⟩, True.intro⟩, step160588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132786 : Forces 14 118 14 [1,6,0,0,9,8,11,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132787 : Forces 14 118 14 [1,6,0,0,9,8,11,0,4,13,10,2,3] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step86658 : Forces 14 118 13 [1,6,0,0,9,8,11,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132784⟩, step132785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132786⟩, True.intro⟩, step132787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48524 : Forces 14 118 12 [1,6,0,0,9,8,11,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86658
  decide +kernel

theorem step48525 : Forces 14 118 12 [1,6,0,0,9,8,0,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48526 : Forces 14 118 12 [1,6,0,0,9,8,0,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26248 : Forces 14 118 11 [1,6,0,0,9,8,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48522⟩, step48523⟩, True.intro⟩, True.intro⟩, step48524⟩, step48525⟩, True.intro⟩, step48526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13617 : Forces 14 118 10 [1,6,0,0,9,8,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26243⟩, step26244⟩, True.intro⟩, True.intro⟩, step26245⟩, step26246⟩, True.intro⟩, step26247⟩, step26248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26249 : Forces 14 118 11 [1,6,0,0,0,8,9,0,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step26250 : Forces 14 118 11 [1,6,10,0,0,8,9,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step48527 : Forces 14 118 12 [1,6,0,10,0,8,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step48528 : Forces 14 118 12 [1,6,11,10,0,8,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48529 : Forces 14 118 12 [1,6,0,10,11,8,9,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step86659 : Forces 14 118 13 [1,6,0,10,0,8,9,11,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86660 : Forces 14 118 13 [1,6,12,10,0,8,9,11,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step86661 : Forces 14 118 13 [1,6,0,10,12,8,9,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step86662 : Forces 14 118 13 [1,6,0,10,0,8,9,11,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step86663 : Forces 14 118 13 [1,6,0,10,0,8,9,11,4,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step48530 : Forces 14 118 12 [1,6,0,10,0,8,9,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86660⟩, True.intro⟩, step86661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86662⟩, step86663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48531 : Forces 14 118 12 [1,6,0,10,0,8,9,0,4,11,0,2,3] [] Required := by
  refine priced 10003 [(769,p 0x366ad435692e520e250622394834518828c2),(257,p 0x366ad435692a520e25061e31482c418820c2),(256,p 0x842018c6)] ?_
  decide +kernel

theorem step86664 : Forces 14 118 13 [1,6,0,10,0,8,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step160589 : Forces 14 118 15 [1,6,12,10,0,8,9,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step160590 : Forces 14 118 15 [1,6,12,10,14,8,9,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step160591 : Forces 14 118 15 [1,6,12,10,0,8,9,14,4,0,11,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step160592 : Forces 14 118 15 [1,6,12,10,0,8,9,0,4,14,11,2,3] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step132788 : Forces 14 118 14 [1,6,12,10,0,8,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160590⟩, True.intro⟩, True.intro⟩, step160591⟩, True.intro⟩, step160592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86665 : Forces 14 118 13 [1,6,12,10,0,8,9,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132788
  decide +kernel

theorem step160593 : Forces 14 118 15 [1,6,0,10,12,8,9,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160594 : Forces 14 118 15 [1,6,14,10,12,8,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step173701 : Forces 14 118 16 [1,6,0,10,12,8,9,14,4,0,11,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173702 : Forces 14 118 16 [1,6,15,10,12,8,9,14,4,0,11,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step173703 : Forces 14 118 16 [1,6,0,10,12,8,9,14,4,15,11,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step160595 : Forces 14 118 15 [1,6,0,10,12,8,9,14,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step173701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160596 : Forces 14 118 15 [1,6,0,10,12,8,9,0,4,14,11,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step132789 : Forces 14 118 14 [1,6,0,10,12,8,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160595⟩, True.intro⟩, step160596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86666 : Forces 14 118 13 [1,6,0,10,12,8,9,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132789
  decide +kernel

theorem step86667 : Forces 14 118 13 [1,6,0,10,0,8,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86668 : Forces 14 118 13 [1,6,0,10,0,8,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48532 : Forces 14 118 12 [1,6,0,10,0,8,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86665⟩, True.intro⟩, step86666⟩, True.intro⟩, True.intro⟩, step86667⟩, True.intro⟩, step86668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26251 : Forces 14 118 11 [1,6,0,10,0,8,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48528⟩, True.intro⟩, step48529⟩, True.intro⟩, True.intro⟩, step48530⟩, True.intro⟩, step48531⟩, step48532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48533 : Forces 14 118 12 [1,6,0,0,10,8,9,0,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step48534 : Forces 14 118 12 [1,6,11,0,10,8,9,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48535 : Forces 14 118 12 [1,6,0,11,10,8,9,0,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step48536 : Forces 14 118 12 [1,6,0,0,10,8,9,11,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step48537 : Forces 14 118 12 [1,6,0,0,10,8,9,0,4,11,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x366ad435692e520e250610828f34518828c2),(172,p 0x366ad435692a520e250610828d2c418820c2)] ?_
  decide +kernel

theorem step86669 : Forces 14 118 13 [1,6,0,0,10,8,9,0,4,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step86670 : Forces 14 118 13 [1,6,12,0,10,8,9,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step160597 : Forces 14 118 15 [1,6,0,12,10,8,9,0,4,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step160598 : Forces 14 118 15 [1,6,14,12,10,8,9,0,4,0,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a),(1,p 0xa5284a10)] ?_
  decide +kernel

theorem step160599 : Forces 14 118 15 [1,6,0,12,10,8,9,14,4,0,11,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step160600 : Forces 14 118 15 [1,6,0,12,10,8,9,0,4,14,11,2,3] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step132790 : Forces 14 118 14 [1,6,0,12,10,8,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step160597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160599⟩, True.intro⟩, step160600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86671 : Forces 14 118 13 [1,6,0,12,10,8,9,0,4,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132790
  decide +kernel

theorem step86672 : Forces 14 118 13 [1,6,0,0,10,8,9,12,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step86673 : Forces 14 118 13 [1,6,0,0,10,8,9,0,4,12,11,2,3] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step48538 : Forces 14 118 12 [1,6,0,0,10,8,9,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step86669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86670⟩, step86671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86672⟩, True.intro⟩, step86673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26252 : Forces 14 118 11 [1,6,0,0,10,8,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48534⟩, step48535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48536⟩, True.intro⟩, step48537⟩, step48538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48539 : Forces 14 118 12 [1,6,0,0,0,8,9,10,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step48540 : Forces 14 118 12 [1,6,11,0,0,8,9,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step86674 : Forces 14 118 13 [1,6,0,11,0,8,9,10,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86675 : Forces 14 118 13 [1,6,12,11,0,8,9,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step86676 : Forces 14 118 13 [1,6,0,11,12,8,9,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step86677 : Forces 14 118 13 [1,6,0,11,0,8,9,10,4,12,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step86678 : Forces 14 118 13 [1,6,0,11,0,8,9,10,4,0,12,2,3] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step48541 : Forces 14 118 12 [1,6,0,11,0,8,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86675⟩, True.intro⟩, step86676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86677⟩, step86678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48542 : Forces 14 118 12 [1,6,0,0,11,8,9,10,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step48543 : Forces 14 118 12 [1,6,0,0,0,8,9,10,4,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step48544 : Forces 14 118 12 [1,6,0,0,0,8,9,10,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0xa52859218c6)] ?_
  decide +kernel

theorem step26253 : Forces 14 118 11 [1,6,0,0,0,8,9,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48540⟩, step48541⟩, step48542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step48543⟩, step48544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26254 : Forces 14 118 11 [1,6,0,0,0,8,9,0,4,10,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c4a0c44f34518828c2),(741,p 0x6cd5a86ad254a41c4a0c44f2c418820c2)] ?_
  decide +kernel

theorem step48545 : Forces 14 118 12 [1,6,0,0,0,8,9,0,4,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step48546 : Forces 14 118 12 [1,6,11,0,0,8,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step48547 : Forces 14 118 12 [1,6,0,11,0,8,9,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step132791 : Forces 14 118 14 [1,6,0,0,11,8,9,0,4,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step132792 : Forces 14 118 14 [1,6,13,0,11,8,9,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step160601 : Forces 14 118 15 [1,6,0,13,11,8,9,0,4,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step180708 : Forces 14 118 17 [1,6,14,13,11,8,9,0,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step180709 : Forces 14 118 17 [1,6,14,13,11,8,9,16,4,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step180710 : Forces 14 118 17 [1,6,14,13,11,8,9,0,4,16,10,2,3] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step173704 : Forces 14 118 16 [1,6,14,13,11,8,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180709⟩, True.intro⟩, step180710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160602 : Forces 14 118 15 [1,6,14,13,11,8,9,0,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173704
  decide +kernel

theorem step180711 : Forces 14 118 17 [1,6,0,13,11,8,9,14,4,0,10,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180712 : Forces 14 118 17 [1,6,16,13,11,8,9,14,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step180713 : Forces 14 118 17 [1,6,0,13,11,8,9,14,4,16,10,2,3] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173705 : Forces 14 118 16 [1,6,0,13,11,8,9,14,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step180711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160603 : Forces 14 118 15 [1,6,0,13,11,8,9,14,4,0,10,2,3] [] Required := by
  refine advance 10 13 ?_ step173705
  decide +kernel

theorem step160604 : Forces 14 118 15 [1,6,0,13,11,8,9,0,4,14,10,2,3] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step132793 : Forces 14 118 14 [1,6,0,13,11,8,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step160601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160603⟩, True.intro⟩, step160604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132794 : Forces 14 118 14 [1,6,0,0,11,8,9,13,4,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132795 : Forces 14 118 14 [1,6,0,0,11,8,9,0,4,13,10,2,3] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step86679 : Forces 14 118 13 [1,6,0,0,11,8,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step132791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132792⟩, step132793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132794⟩, True.intro⟩, step132795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48548 : Forces 14 118 12 [1,6,0,0,11,8,9,0,4,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step86679
  decide +kernel

theorem step48549 : Forces 14 118 12 [1,6,0,0,0,8,9,11,4,0,10,2,3] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step48550 : Forces 14 118 12 [1,6,0,0,0,8,9,0,4,11,10,2,3] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step26255 : Forces 14 118 11 [1,6,0,0,0,8,9,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step48545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48546⟩, step48547⟩, step48548⟩, True.intro⟩, True.intro⟩, step48549⟩, True.intro⟩, step48550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13618 : Forces 14 118 10 [1,6,0,0,0,8,9,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26250⟩, step26251⟩, step26252⟩, True.intro⟩, True.intro⟩, step26253⟩, True.intro⟩, step26254⟩, step26255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26256 : Forces 14 118 11 [1,6,0,0,0,8,0,9,4,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step48551 : Forces 14 118 12 [1,6,10,0,0,8,0,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step86680 : Forces 14 118 13 [1,6,10,11,0,8,0,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86681 : Forces 14 118 13 [1,6,10,11,12,8,0,9,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa48c520a92730939439c8),(382,p 0x36d9aa48b520a92730939439c8),(76,p 0x36d9aa48a520992730739439c8),(229,p 0x1b6cd52452904c939839ca),(153,p 0x1b6cc52452904c939839ca),(382,p 0x6d529492639cc),(76,p 0x6d529491e39cc)] ?_
  decide +kernel

theorem step86682 : Forces 14 118 13 [1,6,10,11,0,8,12,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86683 : Forces 14 118 13 [1,6,10,11,0,8,0,9,4,12,0,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step86684 : Forces 14 118 13 [1,6,10,11,0,8,0,9,4,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48552 : Forces 14 118 12 [1,6,10,11,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86681⟩, True.intro⟩, step86682⟩, True.intro⟩, True.intro⟩, step86683⟩, step86684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48553 : Forces 14 118 12 [1,6,10,0,11,8,0,9,4,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x36d9aa48d520a94730939478c41862083102),(1,p 0x36d9aa48d520a92730939478c41862083102),(1,p 0x36a94a4931ce6162106),(2,p 0x36a94a4911ce6122106)] ?_
  decide +kernel

theorem step48554 : Forces 14 118 12 [1,6,10,0,0,8,11,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa48d520528e29462678c41862083102),(1111,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step48555 : Forces 14 118 12 [1,6,10,0,0,8,0,9,4,11,0,2,3] [] Required := by
  refine priced 10000 [(526,p 0x366ad435691ab41528e62678c41862083102),(132,p 0x366ad435691ab41528e62268c41852082902),(263,p 0xd98b51320e61a58841842082102),(263,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step48556 : Forces 14 118 12 [1,6,10,0,0,8,0,9,4,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26257 : Forces 14 118 11 [1,6,10,0,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48552⟩, step48553⟩, True.intro⟩, step48554⟩, True.intro⟩, True.intro⟩, step48555⟩, step48556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48557 : Forces 14 118 12 [1,6,0,10,0,8,0,9,4,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step86685 : Forces 14 118 13 [1,6,11,10,0,8,0,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step86686 : Forces 14 118 13 [1,6,11,10,12,8,0,9,4,0,0,2,3] [] Required := by
  refine priced 10000 [(76,p 0x36d9aa48c520a92730939439c8),(382,p 0x36d9aa48b520a92730939439c8),(76,p 0x36d9aa48a520992730739439c8),(229,p 0x1b6cd52452904c939839ca),(153,p 0x1b6cc52452904c939839ca),(382,p 0x6d529492639cc),(76,p 0x6d529491e39cc)] ?_
  decide +kernel

theorem step86687 : Forces 14 118 13 [1,6,11,10,0,8,12,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step86688 : Forces 14 118 13 [1,6,11,10,0,8,0,9,4,12,0,2,3] [] Required := by
  refine priced 5002 [(278,p 0x1b356a1ab48d5a0a9473131ca40c51862883142),(185,p 0x366ad435692a49cc3c62902946),(185,p 0x39ce)] ?_
  decide +kernel

theorem step86689 : Forces 14 118 13 [1,6,11,10,0,8,0,9,4,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48558 : Forces 14 118 12 [1,6,11,10,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86686⟩, True.intro⟩, step86687⟩, True.intro⟩, True.intro⟩, step86688⟩, step86689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48559 : Forces 14 118 12 [1,6,0,10,11,8,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step86690 : Forces 14 118 13 [1,6,0,10,0,8,11,9,4,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step86691 : Forces 14 118 13 [1,6,12,10,0,8,11,9,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step86692 : Forces 14 118 13 [1,6,0,10,12,8,11,9,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step86693 : Forces 14 118 13 [1,6,0,10,0,8,11,9,4,12,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x366ad4356922394834518828c2),(1,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step173706 : Forces 14 118 16 [1,6,0,10,0,8,11,9,4,0,12,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173707 : Forces 14 118 16 [1,6,15,10,0,8,11,9,4,0,12,2,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step180714 : Forces 14 118 17 [1,6,0,10,15,8,11,9,4,0,12,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180715 : Forces 14 118 17 [1,6,16,10,15,8,11,9,4,0,12,2,3] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step180716 : Forces 14 118 17 [1,6,0,10,15,8,11,9,4,16,12,2,3] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step173708 : Forces 14 118 16 [1,6,0,10,15,8,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step180714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173709 : Forces 14 118 16 [1,6,0,10,0,8,11,9,4,15,12,2,3] [] Required := by
  refine collision 5 9 9 13 32 ?_
  decide +kernel

theorem step160605 : Forces 14 118 15 [1,6,0,10,0,8,11,9,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step173706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173707⟩, True.intro⟩, step173708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132796 : Forces 14 118 14 [1,6,0,10,0,8,11,9,4,0,12,2,3] [] Required := by
  refine advance 10 12 ?_ step160605
  decide +kernel

theorem step86694 : Forces 14 118 13 [1,6,0,10,0,8,11,9,4,0,12,2,3] [] Required := by
  refine advance 7 9 ?_ step132796
  decide +kernel

theorem step48560 : Forces 14 118 12 [1,6,0,10,0,8,11,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step86690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86691⟩, True.intro⟩, step86692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86693⟩, step86694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48561 : Forces 14 118 12 [1,6,0,10,0,8,0,9,4,11,0,2,3] [] Required := by
  refine priced 10002 [(345,p 0x366ad435691ab41528e626414834618830c2),(345,p 0x366ad435691ab41528e622394834518828c2),(344,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step48562 : Forces 14 118 12 [1,6,0,10,0,8,0,9,4,0,11,2,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step26258 : Forces 14 118 11 [1,6,0,10,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step48557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48558⟩, True.intro⟩, step48559⟩, True.intro⟩, step48560⟩, True.intro⟩, True.intro⟩, step48561⟩, step48562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26259 : Forces 14 118 11 [1,6,0,0,10,8,0,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step26260 : Forces 14 118 11 [1,6,0,0,0,8,10,9,4,0,0,2,3] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa40a51c528c4cf34518828c2),(1111,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step26261 : Forces 14 118 11 [1,6,0,0,0,8,0,9,4,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step26262 : Forces 14 118 11 [1,6,0,0,0,8,0,9,4,0,10,2,3] [] Required := by
  refine priced 9999 [(769,p 0x366a9235482a49cc44d2c418820c2),(3077,p 0x739c59218c6),(1539,p 0x59218c6)] ?_
  decide +kernel

theorem step13619 : Forces 14 118 10 [1,6,0,0,0,8,0,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step26256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26257⟩, step26258⟩, step26259⟩, True.intro⟩, step26260⟩, True.intro⟩, True.intro⟩, step26261⟩, step26262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13620 : Forces 14 118 10 [1,6,0,0,0,8,0,0,4,9,0,2,3] [] Required := by
  refine priced 9999 [(345,p 0xd9ab50d5a4caa51cc4cf34618830c2),(345,p 0xd9ab50d5a4aaa49cc44f34418820c2),(344,p 0xd9ab50d5a4aa649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step13621 : Forces 14 118 10 [1,6,0,0,0,8,0,0,4,0,9,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd524aa649cc3cd2c418820c2),(1,p 0x44739c69218c6),(1,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step13622 : Forces 14 118 10 [1,6,0,0,0,0,8,0,4,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
