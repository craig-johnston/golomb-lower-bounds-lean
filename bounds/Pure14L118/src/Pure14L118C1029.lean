import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42954 : Forces 14 118 11 [3,1,0,0,0,9,0,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42955 : Forces 14 118 11 [3,1,10,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step82104 : Forces 14 118 12 [3,1,0,10,0,9,0,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82105 : Forces 14 118 12 [3,1,11,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x1b5ca52452904c839878c520528c2944),(435,p 0x6d7294914a41320e61a3148),(1304,p 0x6d7294914a4111ce61a2948),(435,p 0x6d5294914a4111ce61a2948)] ?_
  decide +kernel

theorem step82106 : Forces 14 118 12 [3,1,0,10,11,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x36d9aa48d520a94730939441c834618830c2),(351,p 0x36d9aa48d520a92730939439c834618830c2),(526,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step130426 : Forces 14 118 13 [3,1,0,10,0,9,11,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130427 : Forces 14 118 13 [3,1,12,10,0,9,11,8,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step130428 : Forces 14 118 13 [3,1,0,10,12,9,11,8,6,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0xdaa529224418818c2)] ?_
  decide +kernel

theorem step130429 : Forces 14 118 13 [3,1,0,10,0,9,11,8,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130430 : Forces 14 118 13 [3,1,0,10,0,9,11,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step82107 : Forces 14 118 12 [3,1,0,10,0,9,11,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130427⟩, True.intro⟩, step130428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130429⟩, step130430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82108 : Forces 14 118 12 [3,1,0,10,0,9,0,8,6,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step130431 : Forces 14 118 13 [3,1,0,10,0,9,0,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130432 : Forces 14 118 13 [3,1,12,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130433 : Forces 14 118 13 [3,1,0,10,12,9,0,8,6,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159441 : Forces 14 118 14 [3,1,0,10,0,9,12,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159442 : Forces 14 118 14 [3,1,13,10,0,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step180417 : Forces 14 118 16 [3,1,0,10,13,9,12,8,6,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180418 : Forces 14 118 16 [3,1,15,10,13,9,12,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step180419 : Forces 14 118 16 [3,1,0,10,13,9,12,8,6,15,11,5,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step172980 : Forces 14 118 15 [3,1,0,10,13,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step180417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159443 : Forces 14 118 14 [3,1,0,10,13,9,12,8,6,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step172980
  decide +kernel

theorem step159444 : Forces 14 118 14 [3,1,0,10,0,9,12,8,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step130434 : Forces 14 118 13 [3,1,0,10,0,9,12,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159442⟩, True.intro⟩, step159443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130435 : Forces 14 118 13 [3,1,0,10,0,9,0,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82109 : Forces 14 118 12 [3,1,0,10,0,9,0,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130432⟩, True.intro⟩, step130433⟩, True.intro⟩, step130434⟩, True.intro⟩, True.intro⟩, step130435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42956 : Forces 14 118 11 [3,1,0,10,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82105⟩, True.intro⟩, step82106⟩, True.intro⟩, step82107⟩, True.intro⟩, True.intro⟩, step82108⟩, step82109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42957 : Forces 14 118 11 [3,1,0,0,10,9,0,8,6,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step82110 : Forces 14 118 12 [3,1,0,0,0,9,10,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step82111 : Forces 14 118 12 [3,1,11,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1b6cb524529029471e58841842082102),(1515,p 0xdae529229481e58841842082102),(606,p 0x6d529491a2108),(454,p 0x5d529491a2108),(606,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step130436 : Forces 14 118 13 [3,1,0,11,0,9,10,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130437 : Forces 14 118 13 [3,1,12,11,0,9,10,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step130438 : Forces 14 118 13 [3,1,0,11,12,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x6db35491aa40b51c528c34618830c2),(1,p 0xdaa529224418818c2)] ?_
  decide +kernel

theorem step130439 : Forces 14 118 13 [3,1,0,11,0,9,10,8,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130440 : Forces 14 118 13 [3,1,0,11,0,9,10,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82112 : Forces 14 118 12 [3,1,0,11,0,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130437⟩, True.intro⟩, step130438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130439⟩, step130440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82113 : Forces 14 118 12 [3,1,0,0,11,9,10,8,6,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step82114 : Forces 14 118 12 [3,1,0,0,0,9,10,8,6,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step82115 : Forces 14 118 12 [3,1,0,0,0,9,10,8,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42958 : Forces 14 118 11 [3,1,0,0,0,9,10,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82111⟩, step82112⟩, step82113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82114⟩, step82115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42959 : Forces 14 118 11 [3,1,0,0,0,9,0,8,6,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step82116 : Forces 14 118 12 [3,1,0,0,0,9,0,8,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step82117 : Forces 14 118 12 [3,1,11,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step130441 : Forces 14 118 13 [3,1,0,11,0,9,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130442 : Forces 14 118 13 [3,1,12,11,0,9,0,8,6,0,10,5,2] [] Required := by
  refine priced 5 [(1,p 0x2a5292447398314a),(1,p 0xa94a48739c294a),(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step159445 : Forces 14 118 14 [3,1,0,11,12,9,0,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159446 : Forces 14 118 14 [3,1,13,11,12,9,0,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159447 : Forces 14 118 14 [3,1,0,11,12,9,13,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159448 : Forces 14 118 14 [3,1,0,11,12,9,0,8,6,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step130443 : Forces 14 118 13 [3,1,0,11,12,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159447⟩, True.intro⟩, True.intro⟩, step159448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159449 : Forces 14 118 14 [3,1,0,11,0,9,12,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159450 : Forces 14 118 14 [3,1,13,11,0,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step184732 : Forces 14 118 17 [3,1,0,11,13,9,12,8,6,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184733 : Forces 14 118 17 [3,1,16,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step184734 : Forces 14 118 17 [3,1,0,11,13,9,12,8,6,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step180420 : Forces 14 118 16 [3,1,0,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step184732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172981 : Forces 14 118 15 [3,1,0,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step180420
  decide +kernel

theorem step159451 : Forces 14 118 14 [3,1,0,11,13,9,12,8,6,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step172981
  decide +kernel

theorem step159452 : Forces 14 118 14 [3,1,0,11,0,9,12,8,6,13,10,5,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step130444 : Forces 14 118 13 [3,1,0,11,0,9,12,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159450⟩, True.intro⟩, step159451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130445 : Forces 14 118 13 [3,1,0,11,0,9,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82118 : Forces 14 118 12 [3,1,0,11,0,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130442⟩, True.intro⟩, step130443⟩, True.intro⟩, step130444⟩, True.intro⟩, True.intro⟩, step130445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130446 : Forces 14 118 13 [3,1,0,0,11,9,0,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130447 : Forces 14 118 13 [3,1,12,0,11,9,0,8,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step130448 : Forces 14 118 13 [3,1,0,12,11,9,0,8,6,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step130449 : Forces 14 118 13 [3,1,0,0,11,9,12,8,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step130450 : Forces 14 118 13 [3,1,0,0,11,9,0,8,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step82119 : Forces 14 118 12 [3,1,0,0,11,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130447⟩, step130448⟩, True.intro⟩, True.intro⟩, step130449⟩, True.intro⟩, True.intro⟩, step130450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130451 : Forces 14 118 13 [3,1,0,0,0,9,11,8,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step130452 : Forces 14 118 13 [3,1,12,0,0,9,11,8,6,0,10,5,2] [] Required := by
  refine priced 2 [(2,p 0xa5282108)] ?_
  decide +kernel

theorem step159453 : Forces 14 118 14 [3,1,0,12,0,9,11,8,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159454 : Forces 14 118 14 [3,1,13,12,0,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159455 : Forces 14 118 14 [3,1,0,12,13,9,11,8,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step159456 : Forces 14 118 14 [3,1,0,12,0,9,11,8,6,13,10,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step130453 : Forces 14 118 13 [3,1,0,12,0,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159454⟩, True.intro⟩, step159455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130454 : Forces 14 118 13 [3,1,0,0,12,9,11,8,6,0,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step130455 : Forces 14 118 13 [3,1,0,0,0,9,11,8,6,12,10,5,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step82120 : Forces 14 118 12 [3,1,0,0,0,9,11,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130452⟩, step130453⟩, step130454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82121 : Forces 14 118 12 [3,1,0,0,0,9,0,8,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42960 : Forces 14 118 11 [3,1,0,0,0,9,0,8,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step82116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82117⟩, step82118⟩, step82119⟩, True.intro⟩, step82120⟩, True.intro⟩, True.intro⟩, step82121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22643 : Forces 14 118 10 [3,1,0,0,0,9,0,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42955⟩, step42956⟩, step42957⟩, True.intro⟩, step42958⟩, True.intro⟩, True.intro⟩, step42959⟩, step42960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42961 : Forces 14 118 11 [3,1,0,0,0,0,9,8,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step42962 : Forces 14 118 11 [3,1,10,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step82122 : Forces 14 118 12 [3,1,0,10,0,0,9,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step82123 : Forces 14 118 12 [3,1,11,10,0,0,9,8,6,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a48a52089a2948)] ?_
  decide +kernel

theorem step82124 : Forces 14 118 12 [3,1,0,10,11,0,9,8,6,0,0,5,2] [] Required := by
  refine priced 9999 [(816,p 0x36d9aa48b520528e4c931439882c518828c2),(408,p 0x6d529491e318a24418818c2),(205,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130456 : Forces 14 118 13 [3,1,0,10,0,11,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130457 : Forces 14 118 13 [3,1,12,10,0,11,9,8,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step130458 : Forces 14 118 13 [3,1,0,10,12,11,9,8,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step130459 : Forces 14 118 13 [3,1,0,10,0,11,9,8,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130460 : Forces 14 118 13 [3,1,0,10,0,11,9,8,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step82125 : Forces 14 118 12 [3,1,0,10,0,11,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130457⟩, True.intro⟩, step130458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130459⟩, step130460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82126 : Forces 14 118 12 [3,1,0,10,0,0,9,8,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step130461 : Forces 14 118 13 [3,1,0,10,0,0,9,8,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130462 : Forces 14 118 13 [3,1,12,10,0,0,9,8,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130463 : Forces 14 118 13 [3,1,0,10,12,0,9,8,6,0,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48b520528e4c831439882c518828c2),(1333,p 0x1529491e318a1c318818c2)] ?_
  decide +kernel

theorem step159457 : Forces 14 118 14 [3,1,0,10,0,12,9,8,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159458 : Forces 14 118 14 [3,1,13,10,0,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step159459 : Forces 14 118 14 [3,1,0,10,13,12,9,8,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step159460 : Forces 14 118 14 [3,1,0,10,0,12,9,8,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step130464 : Forces 14 118 13 [3,1,0,10,0,12,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159458⟩, True.intro⟩, step159459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130465 : Forces 14 118 13 [3,1,0,10,0,0,9,8,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82127 : Forces 14 118 12 [3,1,0,10,0,0,9,8,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130462⟩, True.intro⟩, step130463⟩, step130464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42963 : Forces 14 118 11 [3,1,0,10,0,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82123⟩, True.intro⟩, step82124⟩, step82125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82126⟩, step82127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42964 : Forces 14 118 11 [3,1,0,0,10,0,9,8,6,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x6db354916a40a51c992628f2c518828c2),(385,p 0x1b54a52478c628b24418818c2),(384,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step82128 : Forces 14 118 12 [3,1,0,0,0,10,9,8,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step82129 : Forces 14 118 12 [3,1,11,0,0,10,9,8,6,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1b6cb524529029471e58841842082102),(1515,p 0xdae529229481e58841842082102),(606,p 0x6d529491a2108),(454,p 0x5d529491a2108),(606,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step130466 : Forces 14 118 13 [3,1,0,11,0,10,9,8,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130467 : Forces 14 118 13 [3,1,12,11,0,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step130468 : Forces 14 118 13 [3,1,0,11,12,10,9,8,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step130469 : Forces 14 118 13 [3,1,0,11,0,10,9,8,6,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step130470 : Forces 14 118 13 [3,1,0,11,0,10,9,8,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82130 : Forces 14 118 12 [3,1,0,11,0,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130467⟩, True.intro⟩, step130468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130469⟩, step130470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82131 : Forces 14 118 12 [3,1,0,0,11,10,9,8,6,0,0,5,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step82132 : Forces 14 118 12 [3,1,0,0,0,10,9,8,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step82133 : Forces 14 118 12 [3,1,0,0,0,10,9,8,6,0,11,5,2] [] Required := by
  refine priced 10000 [(278,p 0xd9aa48c520528e4cf2c518828c2),(555,p 0x6cb52452903cd24418820c2),(1389,p 0x2a529234b1c318818c2)] ?_
  decide +kernel

theorem step42965 : Forces 14 118 11 [3,1,0,0,0,10,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82129⟩, step82130⟩, step82131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82132⟩, step82133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42966 : Forces 14 118 11 [3,1,0,0,0,0,9,8,6,10,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x366ad4356916b4154cf2c518828c2),(833,p 0x366ad4356916b41544d2c518828c2),(333,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step42967 : Forces 14 118 11 [3,1,0,0,0,0,9,8,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22644 : Forces 14 118 10 [3,1,0,0,0,0,9,8,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42962⟩, step42963⟩, step42964⟩, step42965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42966⟩, step42967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22645 : Forces 14 118 10 [3,1,0,0,0,0,0,8,6,9,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xd9ab50d5a46ad05554cf34618828c2),(454,p 0xd9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

theorem step22646 : Forces 14 118 10 [3,1,0,0,0,0,0,8,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step12165 : Forces 14 118 9 [3,1,0,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b356a1ab49955544f34518828c2),(1,p 0x1b356a1ab4955533cd2c518828c2),(1,p 0xf34529418c6)] ?_
  decide +kernel

theorem step22647 : Forces 14 118 10 [3,1,0,0,0,0,0,0,6,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step22648 : Forces 14 118 10 [3,1,9,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step42968 : Forces 14 118 11 [3,1,0,9,0,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step42969 : Forces 14 118 11 [3,1,10,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0x366a925d54d11ca40c51852882942),(62,p 0x365a925534511ca40a51852882942),(27,p 0x365a9255344f18a40a51852882942),(418,p 0x6cb524aa689e3148),(27,p 0x6cb5249a679e3148),(10,p 0xc5289a279a3148),(99,p 0xb5289a279a2948),(275,p 0x294a2689e314a),(89,p 0x294a2689a314a),(10,p 0x294a2289a294a),(179,p 0x2279a294a)] ?_
  decide +kernel

theorem step42970 : Forces 14 118 11 [3,1,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x366a925534c731439882c518828c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step82134 : Forces 14 118 12 [3,1,0,9,0,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step82135 : Forces 14 118 12 [3,1,11,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step82136 : Forces 14 118 12 [3,1,0,9,11,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a992730739439c82c518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step130471 : Forces 14 118 13 [3,1,0,9,0,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130472 : Forces 14 118 13 [3,1,12,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130473 : Forces 14 118 13 [3,1,0,9,12,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172982 : Forces 14 118 15 [3,1,0,9,0,10,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172983 : Forces 14 118 15 [3,1,14,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172984 : Forces 14 118 15 [3,1,0,9,14,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172985 : Forces 14 118 15 [3,1,0,9,0,10,11,12,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159461 : Forces 14 118 14 [3,1,0,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172983⟩, True.intro⟩, step172984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130474 : Forces 14 118 13 [3,1,0,9,0,10,11,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159461
  decide +kernel

theorem step130475 : Forces 14 118 13 [3,1,0,9,0,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82137 : Forces 14 118 12 [3,1,0,9,0,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130472⟩, True.intro⟩, step130473⟩, True.intro⟩, True.intro⟩, step130474⟩, True.intro⟩, step130475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130476 : Forces 14 118 13 [3,1,0,9,0,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130477 : Forces 14 118 13 [3,1,12,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130478 : Forces 14 118 13 [3,1,0,9,12,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca2c518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step172986 : Forces 14 118 15 [3,1,0,9,0,10,12,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172987 : Forces 14 118 15 [3,1,14,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172988 : Forces 14 118 15 [3,1,0,9,14,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172989 : Forces 14 118 15 [3,1,0,9,0,10,12,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159462 : Forces 14 118 14 [3,1,0,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172987⟩, True.intro⟩, step172988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130479 : Forces 14 118 13 [3,1,0,9,0,10,12,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159462
  decide +kernel

theorem step130480 : Forces 14 118 13 [3,1,0,9,0,10,0,11,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82138 : Forces 14 118 12 [3,1,0,9,0,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130477⟩, True.intro⟩, step130478⟩, True.intro⟩, step130479⟩, True.intro⟩, True.intro⟩, step130480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82139 : Forces 14 118 12 [3,1,0,9,0,10,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42971 : Forces 14 118 11 [3,1,0,9,0,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82135⟩, True.intro⟩, step82136⟩, True.intro⟩, step82137⟩, step82138⟩, True.intro⟩, step82139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82140 : Forces 14 118 12 [3,1,0,9,0,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step82141 : Forces 14 118 12 [3,1,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step82142 : Forces 14 118 12 [3,1,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step130481 : Forces 14 118 13 [3,1,0,9,0,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130482 : Forces 14 118 13 [3,1,12,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130483 : Forces 14 118 13 [3,1,0,9,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172990 : Forces 14 118 15 [3,1,0,9,0,11,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172991 : Forces 14 118 15 [3,1,14,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184735 : Forces 14 118 17 [3,1,0,9,14,11,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184736 : Forces 14 118 17 [3,1,16,9,14,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step184737 : Forces 14 118 17 [3,1,0,9,14,11,10,12,6,16,8,5,2] [] Required := by
  refine collision 4 7 8 12 35 ?_
  decide +kernel

theorem step180421 : Forces 14 118 16 [3,1,0,9,14,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172992 : Forces 14 118 15 [3,1,0,9,14,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180421
  decide +kernel

theorem step172993 : Forces 14 118 15 [3,1,0,9,0,11,10,12,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159463 : Forces 14 118 14 [3,1,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172991⟩, True.intro⟩, step172992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130484 : Forces 14 118 13 [3,1,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159463
  decide +kernel

theorem step130485 : Forces 14 118 13 [3,1,0,9,0,11,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82143 : Forces 14 118 12 [3,1,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130482⟩, True.intro⟩, step130483⟩, True.intro⟩, True.intro⟩, step130484⟩, True.intro⟩, step130485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130486 : Forces 14 118 13 [3,1,0,9,0,0,10,11,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130487 : Forces 14 118 13 [3,1,12,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130488 : Forces 14 118 13 [3,1,0,9,12,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step172994 : Forces 14 118 15 [3,1,0,9,0,12,10,11,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172995 : Forces 14 118 15 [3,1,14,9,0,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184738 : Forces 14 118 17 [3,1,0,9,14,12,10,11,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184739 : Forces 14 118 17 [3,1,16,9,14,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184740 : Forces 14 118 17 [3,1,0,9,14,12,10,11,6,16,8,5,2] [] Required := by
  refine collision 3 6 8 12 35 ?_
  decide +kernel

theorem step180422 : Forces 14 118 16 [3,1,0,9,14,12,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step184738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172996 : Forces 14 118 15 [3,1,0,9,14,12,10,11,6,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180422
  decide +kernel

theorem step172997 : Forces 14 118 15 [3,1,0,9,0,12,10,11,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step159464 : Forces 14 118 14 [3,1,0,9,0,12,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172995⟩, True.intro⟩, step172996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130489 : Forces 14 118 13 [3,1,0,9,0,12,10,11,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159464
  decide +kernel

theorem step130490 : Forces 14 118 13 [3,1,0,9,0,0,10,11,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step82144 : Forces 14 118 12 [3,1,0,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130487⟩, True.intro⟩, step130488⟩, step130489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82145 : Forces 14 118 12 [3,1,0,9,0,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42972 : Forces 14 118 11 [3,1,0,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82141⟩, True.intro⟩, step82142⟩, step82143⟩, True.intro⟩, step82144⟩, True.intro⟩, step82145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82146 : Forces 14 118 12 [3,1,0,9,0,0,0,10,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step82147 : Forces 14 118 12 [3,1,11,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step82148 : Forces 14 118 12 [3,1,0,9,11,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b354914a4134c731431882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step130491 : Forces 14 118 13 [3,1,0,9,0,11,0,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130492 : Forces 14 118 13 [3,1,12,9,0,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130493 : Forces 14 118 13 [3,1,0,9,12,11,0,10,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd52452904c939839ca2c518828c2),(2,p 0x39ce)] ?_
  decide +kernel

theorem step172998 : Forces 14 118 15 [3,1,0,9,0,11,12,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172999 : Forces 14 118 15 [3,1,14,9,0,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173000 : Forces 14 118 15 [3,1,0,9,14,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step173001 : Forces 14 118 15 [3,1,0,9,0,11,12,10,6,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159465 : Forces 14 118 14 [3,1,0,9,0,11,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172999⟩, True.intro⟩, step173000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130494 : Forces 14 118 13 [3,1,0,9,0,11,12,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159465
  decide +kernel

theorem step130495 : Forces 14 118 13 [3,1,0,9,0,11,0,10,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82149 : Forces 14 118 12 [3,1,0,9,0,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130492⟩, True.intro⟩, step130493⟩, True.intro⟩, step130494⟩, True.intro⟩, True.intro⟩, step130495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130496 : Forces 14 118 13 [3,1,0,9,0,0,11,10,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130497 : Forces 14 118 13 [3,1,12,9,0,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130498 : Forces 14 118 13 [3,1,0,9,12,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step173002 : Forces 14 118 15 [3,1,0,9,0,12,11,10,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173003 : Forces 14 118 15 [3,1,14,9,0,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step173004 : Forces 14 118 15 [3,1,0,9,14,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step173005 : Forces 14 118 15 [3,1,0,9,0,12,11,10,6,14,8,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step159466 : Forces 14 118 14 [3,1,0,9,0,12,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step173002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173003⟩, True.intro⟩, step173004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130499 : Forces 14 118 13 [3,1,0,9,0,12,11,10,6,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159466
  decide +kernel

theorem step130500 : Forces 14 118 13 [3,1,0,9,0,0,11,10,6,12,8,5,2] [] Required := by
  refine collision 6 9 9 13 27 ?_
  decide +kernel

theorem step82150 : Forces 14 118 12 [3,1,0,9,0,0,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step130496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130497⟩, True.intro⟩, step130498⟩, step130499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82151 : Forces 14 118 12 [3,1,0,9,0,0,0,10,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step42973 : Forces 14 118 11 [3,1,0,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step82146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82147⟩, True.intro⟩, step82148⟩, step82149⟩, step82150⟩, True.intro⟩, True.intro⟩, step82151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42974 : Forces 14 118 11 [3,1,0,9,0,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step22649 : Forces 14 118 10 [3,1,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42969⟩, True.intro⟩, step42970⟩, step42971⟩, step42972⟩, step42973⟩, True.intro⟩, step42974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
