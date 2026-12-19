import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38230 : Forces 14 118 11 [1,7,0,0,4,0,0,6,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step72404 : Forces 14 118 12 [1,7,10,0,4,0,0,6,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step72405 : Forces 14 118 12 [1,7,10,11,4,0,0,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step72406 : Forces 14 118 12 [1,7,10,0,4,11,0,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step72407 : Forces 14 118 12 [1,7,10,0,4,0,11,6,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step72408 : Forces 14 118 12 [1,7,10,0,4,0,0,6,9,11,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x366ad4356918b4154c931478c41852082902),(476,p 0x366ad4356916b4154c831468c41852082902),(477,p 0x1e318c)] ?_
  decide +kernel

theorem step72409 : Forces 14 118 12 [1,7,10,0,4,0,0,6,9,0,11,3,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa4154c931478c41852082902),(1333,p 0x14a5113463142908)] ?_
  decide +kernel

theorem step38231 : Forces 14 118 11 [1,7,10,0,4,0,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72405⟩, True.intro⟩, step72406⟩, step72407⟩, True.intro⟩, True.intro⟩, step72408⟩, step72409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38232 : Forces 14 118 11 [1,7,0,10,4,0,0,6,9,0,0,3,2] [] Required := by
  refine priced 9999 [(161,p 0x6db35491aa4154c9314418834618830c2),(484,p 0x6db35491aa4154c9314418834518828c2),(215,p 0x6db294914a41344731431882c518828c2),(323,p 0x6ca52889a318a24318818c2)] ?_
  decide +kernel

theorem step38233 : Forces 14 118 11 [1,7,0,0,4,10,0,6,9,0,0,3,2] [] Required := by
  refine priced 10004 [(180,p 0x6db35491aa41528e612729134618830c2),(361,p 0x6db35491aa41524e612729134618830c2),(180,p 0x6db35491aa41524e612728f34518828c2),(450,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step72410 : Forces 14 118 12 [1,7,0,0,4,0,10,6,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step119470 : Forces 14 118 13 [1,7,11,0,4,0,10,6,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119471 : Forces 14 118 13 [1,7,11,12,4,0,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step119472 : Forces 14 118 13 [1,7,11,0,4,12,10,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step119473 : Forces 14 118 13 [1,7,11,0,4,0,10,6,9,12,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119474 : Forces 14 118 13 [1,7,11,0,4,0,10,6,9,0,12,3,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step72411 : Forces 14 118 12 [1,7,11,0,4,0,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step119470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119471⟩, True.intro⟩, step119472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119473⟩, step119474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72412 : Forces 14 118 12 [1,7,0,11,4,0,10,6,9,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step72413 : Forces 14 118 12 [1,7,0,0,4,11,10,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step72414 : Forces 14 118 12 [1,7,0,0,4,0,10,6,9,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72415 : Forces 14 118 12 [1,7,0,0,4,0,10,6,9,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step38234 : Forces 14 118 11 [1,7,0,0,4,0,10,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step72410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72411⟩, step72412⟩, True.intro⟩, step72413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72414⟩, step72415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38235 : Forces 14 118 11 [1,7,0,0,4,0,0,6,9,10,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38236 : Forces 14 118 11 [1,7,0,0,4,0,0,6,9,0,10,3,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step20599 : Forces 14 118 10 [1,7,0,0,4,0,0,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38231⟩, step38232⟩, True.intro⟩, step38233⟩, step38234⟩, True.intro⟩, True.intro⟩, step38235⟩, step38236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38237 : Forces 14 118 11 [1,7,0,0,4,0,0,6,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step72416 : Forces 14 118 12 [1,7,10,0,4,0,0,6,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72417 : Forces 14 118 12 [1,7,10,11,4,0,0,6,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119475 : Forces 14 118 13 [1,7,10,0,4,11,0,6,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119476 : Forces 14 118 13 [1,7,10,12,4,11,0,6,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119477 : Forces 14 118 13 [1,7,10,0,4,11,12,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119478 : Forces 14 118 13 [1,7,10,0,4,11,0,6,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119479 : Forces 14 118 13 [1,7,10,0,4,11,0,6,0,9,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72418 : Forces 14 118 12 [1,7,10,0,4,11,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119476⟩, True.intro⟩, True.intro⟩, step119477⟩, True.intro⟩, step119478⟩, True.intro⟩, step119479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72419 : Forces 14 118 12 [1,7,10,0,4,0,11,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step72420 : Forces 14 118 12 [1,7,10,0,4,0,0,6,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step72421 : Forces 14 118 12 [1,7,10,0,4,0,0,6,0,9,11,3,2] [] Required := by
  refine priced 10001 [(556,p 0xa9294113c631458a41842082102),(1666,p 0x2a4a5044f18c5162106),(1667,p 0x99294113463142108)] ?_
  decide +kernel

theorem step38238 : Forces 14 118 11 [1,7,10,0,4,0,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72417⟩, True.intro⟩, step72418⟩, step72419⟩, True.intro⟩, step72420⟩, True.intro⟩, step72421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38239 : Forces 14 118 11 [1,7,0,10,4,0,0,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step72422 : Forces 14 118 12 [1,7,0,0,4,10,0,6,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119480 : Forces 14 118 13 [1,7,11,0,4,10,0,6,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119481 : Forces 14 118 13 [1,7,11,12,4,10,0,6,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119482 : Forces 14 118 13 [1,7,11,0,4,10,12,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119483 : Forces 14 118 13 [1,7,11,0,4,10,0,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119484 : Forces 14 118 13 [1,7,11,0,4,10,0,6,0,9,12,3,2] [] Required := by
  refine priced 10003 [(385,p 0x6cb4a0990730839468c41852082902),(769,p 0x1529282241cc1ce51a2906),(1154,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step72423 : Forces 14 118 12 [1,7,11,0,4,10,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119481⟩, True.intro⟩, True.intro⟩, step119482⟩, True.intro⟩, step119483⟩, True.intro⟩, step119484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72424 : Forces 14 118 12 [1,7,0,11,4,10,0,6,0,9,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x366ad46cd4a0a92730939441c834618830c2),(270,p 0x366ad45ca4a0990730839439c82c518828c2),(270,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step72425 : Forces 14 118 12 [1,7,0,0,4,10,11,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(278,p 0xd9ab515292812938d2c418820c2),(555,p 0xd9ab515292812938d2c318818c2),(278,p 0xd9ab515292812938d24318818c2)] ?_
  decide +kernel

theorem step72426 : Forces 14 118 12 [1,7,0,0,4,10,0,6,11,9,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72427 : Forces 14 118 12 [1,7,0,0,4,10,0,6,0,9,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38240 : Forces 14 118 11 [1,7,0,0,4,10,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72423⟩, step72424⟩, True.intro⟩, True.intro⟩, step72425⟩, True.intro⟩, step72426⟩, True.intro⟩, step72427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72428 : Forces 14 118 12 [1,7,0,0,4,0,10,6,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119485 : Forces 14 118 13 [1,7,11,0,4,0,10,6,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119486 : Forces 14 118 13 [1,7,11,12,4,0,10,6,0,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step119487 : Forces 14 118 13 [1,7,11,0,4,12,10,6,0,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step119488 : Forces 14 118 13 [1,7,11,0,4,0,10,6,12,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step119489 : Forces 14 118 13 [1,7,11,0,4,0,10,6,0,9,12,3,2] [] Required := by
  refine priced 3 [(1,p 0xa92940f18c5162106)] ?_
  decide +kernel

theorem step72429 : Forces 14 118 12 [1,7,11,0,4,0,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step119485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119486⟩, True.intro⟩, step119487⟩, True.intro⟩, True.intro⟩, step119488⟩, True.intro⟩, step119489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72430 : Forces 14 118 12 [1,7,0,11,4,0,10,6,0,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72431 : Forces 14 118 12 [1,7,0,0,4,11,10,6,0,9,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72432 : Forces 14 118 12 [1,7,0,0,4,0,10,6,11,9,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72433 : Forces 14 118 12 [1,7,0,0,4,0,10,6,0,9,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step38241 : Forces 14 118 11 [1,7,0,0,4,0,10,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step72428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72429⟩, step72430⟩, True.intro⟩, step72431⟩, True.intro⟩, True.intro⟩, step72432⟩, True.intro⟩, step72433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38242 : Forces 14 118 11 [1,7,0,0,4,0,0,6,10,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38243 : Forces 14 118 11 [1,7,0,0,4,0,0,6,0,9,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525282268c628b1c318818c2),(1,p 0x4a5244d18c51618c6)] ?_
  decide +kernel

theorem step20600 : Forces 14 118 10 [1,7,0,0,4,0,0,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step38237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38238⟩, step38239⟩, True.intro⟩, step38240⟩, step38241⟩, True.intro⟩, step38242⟩, True.intro⟩, step38243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38244 : Forces 14 118 11 [1,7,0,0,4,0,0,6,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step38245 : Forces 14 118 11 [1,7,10,0,4,0,0,6,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x32a9294113463142908),(1,p 0x2e99294113463142908),(1,p 0x2a99294113463142908),(1,p 0xa9294913463142908)] ?_
  decide +kernel

theorem step38246 : Forces 14 118 11 [1,7,0,10,4,0,0,6,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step38247 : Forces 14 118 11 [1,7,0,0,4,10,0,6,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step72434 : Forces 14 118 12 [1,7,0,0,4,0,10,6,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step72435 : Forces 14 118 12 [1,7,11,0,4,0,10,6,0,0,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x6d5252812938f1cc5162106),(1,p 0xba64a503c63142908),(1,p 0x2a99294063182908),(1,p 0xa9294863182908)] ?_
  decide +kernel

theorem step72436 : Forces 14 118 12 [1,7,0,11,4,0,10,6,0,0,9,3,2] [] Required := by
  refine priced 9998 [(204,p 0x1b6cd4a0524e4c8314398834518828c2),(612,p 0x1b64a4a04a4e44831431882c518828c2),(613,p 0xaa64a5034631418c6),(1224,p 0x2a4a5234631418c6),(612,p 0x5494a418c6)] ?_
  decide +kernel

theorem step72437 : Forces 14 118 12 [1,7,0,0,4,11,10,6,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step72438 : Forces 14 118 12 [1,7,0,0,4,0,10,6,11,0,9,3,2] [] Required := by
  refine priced 5002 [(345,p 0x1b35491aa40a51c992628f34518828c2),(517,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step72439 : Forces 14 118 12 [1,7,0,0,4,0,10,6,0,11,9,3,2] [] Required := by
  refine priced 10004 [(455,p 0xd9a940a49c990628f2c518828c2),(454,p 0x5494a078c628b24318818c2),(455,p 0x4c94a078c628b24318818c2),(454,p 0x4c94a078c628b1c318818c2),(909,p 0x12948d18c51618c6)] ?_
  decide +kernel

theorem step38248 : Forces 14 118 11 [1,7,0,0,4,0,10,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step72434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72435⟩, step72436⟩, True.intro⟩, step72437⟩, True.intro⟩, True.intro⟩, step72438⟩, step72439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38249 : Forces 14 118 11 [1,7,0,0,4,0,0,6,10,0,9,3,2] [] Required := by
  refine priced 10004 [(667,p 0x366a9235482a992628f34518828c2),(1000,p 0x294a2268c628b1c318818c2),(333,p 0x529444d18c51618c6)] ?_
  decide +kernel

theorem step38250 : Forces 14 118 11 [1,7,0,0,4,0,0,6,0,10,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525282268c628b1c318818c2),(1,p 0x4a5244d18c51618c6)] ?_
  decide +kernel

theorem step20601 : Forces 14 118 10 [1,7,0,0,4,0,0,6,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step38244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38245⟩, step38246⟩, True.intro⟩, step38247⟩, step38248⟩, True.intro⟩, step38249⟩, step38250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10953 : Forces 14 118 9 [1,0,7,0,4,0,0,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38251 : Forces 14 118 11 [1,8,7,0,4,0,0,6,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step38252 : Forces 14 118 11 [1,8,7,10,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step72440 : Forces 14 118 12 [1,8,7,0,4,10,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72441 : Forces 14 118 12 [1,8,7,11,4,10,0,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step119490 : Forces 14 118 13 [1,8,7,0,4,10,11,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step119491 : Forces 14 118 13 [1,8,7,12,4,10,11,6,0,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step119492 : Forces 14 118 13 [1,8,7,0,4,10,11,6,12,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1b6cd5246a90294714a30a51488e41862083102),(3,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153613 : Forces 14 118 14 [1,8,7,0,4,10,11,6,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153614 : Forces 14 118 14 [1,8,7,13,4,10,11,6,0,12,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153615 : Forces 14 118 14 [1,8,7,0,4,10,11,6,13,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step153616 : Forces 14 118 14 [1,8,7,0,4,10,11,6,0,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119493 : Forces 14 118 13 [1,8,7,0,4,10,11,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step153613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153615⟩, True.intro⟩, step153616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119494 : Forces 14 118 13 [1,8,7,0,4,10,11,6,0,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72442 : Forces 14 118 12 [1,8,7,0,4,10,11,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step119490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119492⟩, step119493⟩, step119494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119495 : Forces 14 118 13 [1,8,7,0,4,10,0,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step119496 : Forces 14 118 13 [1,8,7,12,4,10,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119497 : Forces 14 118 13 [1,8,7,0,4,10,12,6,11,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x1b6cd5246a90294714a30a51488e41862083102),(3,p 0x6ca5282108)] ?_
  decide +kernel

theorem step119498 : Forces 14 118 13 [1,8,7,0,4,10,0,6,11,12,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce),(384,p 0x39ce)] ?_
  decide +kernel

theorem step119499 : Forces 14 118 13 [1,8,7,0,4,10,0,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step72443 : Forces 14 118 12 [1,8,7,0,4,10,0,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119496⟩, True.intro⟩, True.intro⟩, step119497⟩, True.intro⟩, True.intro⟩, step119498⟩, step119499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119500 : Forces 14 118 13 [1,8,7,0,4,10,0,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119501 : Forces 14 118 13 [1,8,7,12,4,10,0,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153617 : Forces 14 118 14 [1,8,7,0,4,10,12,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153618 : Forces 14 118 14 [1,8,7,13,4,10,12,6,0,11,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step185969 : Forces 14 118 18 [1,8,7,0,4,10,12,6,13,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185970 : Forces 14 118 18 [1,8,7,17,4,10,12,6,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step185971 : Forces 14 118 18 [1,8,7,0,4,10,12,6,13,11,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183954 : Forces 14 118 17 [1,8,7,0,4,10,12,6,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step185969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178914 : Forces 14 118 16 [1,8,7,0,4,10,12,6,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183954
  decide +kernel

theorem step170124 : Forces 14 118 15 [1,8,7,0,4,10,12,6,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178914
  decide +kernel

theorem step153619 : Forces 14 118 14 [1,8,7,0,4,10,12,6,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170124
  decide +kernel

theorem step153620 : Forces 14 118 14 [1,8,7,0,4,10,12,6,0,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119502 : Forces 14 118 13 [1,8,7,0,4,10,12,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153619⟩, True.intro⟩, step153620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153621 : Forces 14 118 14 [1,8,7,0,4,10,0,6,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153622 : Forces 14 118 14 [1,8,7,13,4,10,0,6,12,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153623 : Forces 14 118 14 [1,8,7,0,4,10,13,6,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153624 : Forces 14 118 14 [1,8,7,0,4,10,0,6,12,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119503 : Forces 14 118 13 [1,8,7,0,4,10,0,6,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153622⟩, True.intro⟩, True.intro⟩, step153623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119504 : Forces 14 118 13 [1,8,7,0,4,10,0,6,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72444 : Forces 14 118 12 [1,8,7,0,4,10,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119501⟩, True.intro⟩, True.intro⟩, step119502⟩, True.intro⟩, step119503⟩, True.intro⟩, step119504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72445 : Forces 14 118 12 [1,8,7,0,4,10,0,6,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38253 : Forces 14 118 11 [1,8,7,0,4,10,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72441⟩, True.intro⟩, True.intro⟩, step72442⟩, True.intro⟩, step72443⟩, step72444⟩, step72445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38254 : Forces 14 118 11 [1,8,7,0,4,0,10,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step38255 : Forces 14 118 11 [1,8,7,0,4,0,0,6,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step72446 : Forces 14 118 12 [1,8,7,0,4,0,0,6,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72447 : Forces 14 118 12 [1,8,7,11,4,0,0,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72448 : Forces 14 118 12 [1,8,7,0,4,11,0,6,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119505 : Forces 14 118 13 [1,8,7,0,4,0,11,6,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119506 : Forces 14 118 13 [1,8,7,12,4,0,11,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119507 : Forces 14 118 13 [1,8,7,0,4,12,11,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153625 : Forces 14 118 14 [1,8,7,0,4,0,11,6,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153626 : Forces 14 118 14 [1,8,7,13,4,0,11,6,12,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step153627 : Forces 14 118 14 [1,8,7,0,4,13,11,6,12,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step153628 : Forces 14 118 14 [1,8,7,0,4,0,11,6,12,10,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step119508 : Forces 14 118 13 [1,8,7,0,4,0,11,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153626⟩, True.intro⟩, step153627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119509 : Forces 14 118 13 [1,8,7,0,4,0,11,6,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72449 : Forces 14 118 12 [1,8,7,0,4,0,11,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119506⟩, True.intro⟩, step119507⟩, True.intro⟩, True.intro⟩, step119508⟩, True.intro⟩, step119509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72450 : Forces 14 118 12 [1,8,7,0,4,0,0,6,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step72451 : Forces 14 118 12 [1,8,7,0,4,0,0,6,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38256 : Forces 14 118 11 [1,8,7,0,4,0,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72447⟩, True.intro⟩, step72448⟩, step72449⟩, True.intro⟩, step72450⟩, True.intro⟩, step72451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38257 : Forces 14 118 11 [1,8,7,0,4,0,0,6,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20602 : Forces 14 118 10 [1,8,7,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38252⟩, True.intro⟩, step38253⟩, step38254⟩, True.intro⟩, step38255⟩, step38256⟩, step38257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10954 : Forces 14 118 9 [1,8,7,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20602
  decide +kernel

theorem step10955 : Forces 14 118 9 [1,0,7,8,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20603 : Forces 14 118 10 [1,0,7,0,4,8,0,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f1883162882),(2,p 0xdb6a94941320e60e728d1083122082),(2,p 0x1b55325282239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72452 : Forces 14 118 12 [1,9,7,0,4,8,0,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72453 : Forces 14 118 12 [1,9,7,11,4,8,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step72454 : Forces 14 118 12 [1,9,7,0,4,8,11,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step72455 : Forces 14 118 12 [1,9,7,0,4,8,0,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step153629 : Forces 14 118 14 [1,9,7,0,4,8,0,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153630 : Forces 14 118 14 [1,9,7,13,4,8,0,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153631 : Forces 14 118 14 [1,9,7,0,4,8,13,6,0,11,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x1b356a366a50292714930949488e41862083102),(1000,p 0x1b356a2a525025271a2906)] ?_
  decide +kernel

theorem step153632 : Forces 14 118 14 [1,9,7,0,4,8,0,6,13,11,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step153633 : Forces 14 118 14 [1,9,7,0,4,8,0,6,0,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step119510 : Forces 14 118 13 [1,9,7,0,4,8,0,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153630⟩, True.intro⟩, True.intro⟩, step153631⟩, True.intro⟩, step153632⟩, True.intro⟩, step153633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72456 : Forces 14 118 12 [1,9,7,0,4,8,0,6,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step119510
  decide +kernel

theorem step72457 : Forces 14 118 12 [1,9,7,0,4,8,0,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38258 : Forces 14 118 11 [1,9,7,0,4,8,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72453⟩, True.intro⟩, True.intro⟩, step72454⟩, True.intro⟩, step72455⟩, step72456⟩, step72457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20604 : Forces 14 118 10 [1,9,7,0,4,8,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38258
  decide +kernel

theorem step20605 : Forces 14 118 10 [1,0,7,9,4,8,0,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db65a5054939841ca1ce4162882),(2,p 0x1b6d529282641cc1ce5122082),(2,p 0xdaa99294111ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20606 : Forces 14 118 10 [1,0,7,0,4,8,9,6,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20607 : Forces 14 118 10 [1,0,7,0,4,8,0,6,9,0,0,3,2] [] Required := by
  refine priced 10002 [(649,p 0x6db35491aa41528e612728f1c831a3082),(38,p 0x1b54a52488e730910830e1882),(248,p 0x6ca52888e730910830e1882),(57,p 0x1b294a2239cc10840e1882),(287,p 0x6ca52839ce10840e1882),(38,p 0x3652941ce70e1882),(210,p 0x2e52941ce70e1882)] ?_
  decide +kernel

theorem step20608 : Forces 14 118 10 [1,0,7,0,4,8,0,6,0,9,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20609 : Forces 14 118 10 [1,0,7,0,4,8,0,6,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10956 : Forces 14 118 9 [1,0,7,0,4,8,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20604⟩, True.intro⟩, step20605⟩, True.intro⟩, True.intro⟩, step20606⟩, True.intro⟩, step20607⟩, step20608⟩, step20609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20610 : Forces 14 118 10 [1,0,7,0,4,0,8,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72458 : Forces 14 118 12 [1,9,7,0,4,0,8,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72459 : Forces 14 118 12 [1,9,7,11,4,0,8,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step72460 : Forces 14 118 12 [1,9,7,0,4,11,8,6,0,0,0,3,2] [] Required := by
  refine priced 80 [(2,p 0x36dae5250292712930949478c41852082902),(3,p 0xdb6a94940949c68a41842082102),(9,p 0x36caa52502527162906),(1,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step72461 : Forces 14 118 12 [1,9,7,0,4,0,8,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step119511 : Forces 14 118 13 [1,9,7,0,4,0,8,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119512 : Forces 14 118 13 [1,9,7,12,4,0,8,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step119513 : Forces 14 118 13 [1,9,7,0,4,12,8,6,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step119514 : Forces 14 118 13 [1,9,7,0,4,0,8,6,12,11,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119515 : Forces 14 118 13 [1,9,7,0,4,0,8,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72462 : Forces 14 118 12 [1,9,7,0,4,0,8,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119512⟩, True.intro⟩, step119513⟩, True.intro⟩, True.intro⟩, step119514⟩, True.intro⟩, step119515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72463 : Forces 14 118 12 [1,9,7,0,4,0,8,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38259 : Forces 14 118 11 [1,9,7,0,4,0,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72459⟩, True.intro⟩, step72460⟩, True.intro⟩, True.intro⟩, step72461⟩, step72462⟩, step72463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20611 : Forces 14 118 10 [1,9,7,0,4,0,8,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38259
  decide +kernel

theorem step20612 : Forces 14 118 10 [1,0,7,9,4,0,8,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20613 : Forces 14 118 10 [1,0,7,0,4,9,8,6,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20614 : Forces 14 118 10 [1,0,7,0,4,0,8,6,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20615 : Forces 14 118 10 [1,0,7,0,4,0,8,6,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20616 : Forces 14 118 10 [1,0,7,0,4,0,8,6,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step10957 : Forces 14 118 9 [1,0,7,0,4,0,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20611⟩, True.intro⟩, step20612⟩, True.intro⟩, step20613⟩, True.intro⟩, True.intro⟩, step20614⟩, step20615⟩, step20616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10958 : Forces 14 118 9 [1,0,7,0,4,0,0,6,8,0,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xdb66a9231482a992628f1883162882),(425,p 0xdb66a922d482a992628f1883162882),(213,p 0xdb66a922d482a992628d1883162882),(213,p 0x1b294a2268c628b10830e1882),(213,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step20617 : Forces 14 118 10 [1,0,7,0,4,0,0,6,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72464 : Forces 14 118 12 [1,9,7,0,4,0,0,6,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72465 : Forces 14 118 12 [1,9,7,11,4,0,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119516 : Forces 14 118 13 [1,9,7,0,4,11,0,6,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119517 : Forces 14 118 13 [1,9,7,12,4,11,0,6,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153634 : Forces 14 118 14 [1,9,7,0,4,11,12,6,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153635 : Forces 14 118 14 [1,9,7,13,4,11,12,6,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step153636 : Forces 14 118 14 [1,9,7,0,4,11,12,6,13,8,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step153637 : Forces 14 118 14 [1,9,7,0,4,11,12,6,0,8,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119518 : Forces 14 118 13 [1,9,7,0,4,11,12,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153636⟩, True.intro⟩, step153637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119519 : Forces 14 118 13 [1,9,7,0,4,11,0,6,12,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x1b356a1ab48d5a0a94730939468c41862083102),(834,p 0x39ce)] ?_
  decide +kernel

theorem step119520 : Forces 14 118 13 [1,9,7,0,4,11,0,6,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step72466 : Forces 14 118 12 [1,9,7,0,4,11,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step119516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119517⟩, True.intro⟩, True.intro⟩, step119518⟩, True.intro⟩, step119519⟩, True.intro⟩, step119520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72467 : Forces 14 118 12 [1,9,7,0,4,0,11,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step72468 : Forces 14 118 12 [1,9,7,0,4,0,0,6,11,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step72469 : Forces 14 118 12 [1,9,7,0,4,0,0,6,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38260 : Forces 14 118 11 [1,9,7,0,4,0,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step72464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72465⟩, True.intro⟩, step72466⟩, step72467⟩, True.intro⟩, step72468⟩, True.intro⟩, step72469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20618 : Forces 14 118 10 [1,9,7,0,4,0,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38260
  decide +kernel

theorem step20619 : Forces 14 118 10 [1,0,7,9,4,0,0,6,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20620 : Forces 14 118 10 [1,0,7,0,4,9,0,6,0,8,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20621 : Forces 14 118 10 [1,0,7,0,4,0,9,6,0,8,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20622 : Forces 14 118 10 [1,0,7,0,4,0,0,6,9,8,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20623 : Forces 14 118 10 [1,0,7,0,4,0,0,6,0,8,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step10959 : Forces 14 118 9 [1,0,7,0,4,0,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20618⟩, True.intro⟩, step20619⟩, True.intro⟩, step20620⟩, step20621⟩, True.intro⟩, step20622⟩, True.intro⟩, step20623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10960 : Forces 14 118 9 [1,0,7,0,4,0,0,6,0,0,8,3,2] [] Required := by
  refine priced 10001 [(458,p 0x6db35282a992628f1883162882),(35,p 0x6db2d2826890628d1483162882),(246,p 0x6d525282278e628b14830e1882),(1198,p 0x5d325282278c628b10830e1882),(70,p 0x154c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step4666 : Forces 14 118 8 [1,0,7,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10954⟩, True.intro⟩, step10955⟩, True.intro⟩, step10956⟩, step10957⟩, True.intro⟩, step10958⟩, step10959⟩, step10960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4667 : Forces 14 118 8 [1,0,0,7,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(159,p 0x1b6db35282e992628931079a3082),(158,p 0x1b6db2d282a99062883106962882),(318,p 0x1b6db2d282a89062883106962882),(159,p 0x1b6db2d282a89062873106962882),(158,p 0x1b6d525282688e62863105962882),(159,p 0x356b264a5044631838a1082)] ?_
  decide +kernel

end Pure14L118
