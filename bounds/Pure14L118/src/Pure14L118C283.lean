import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7546 : Forces 14 118 9 [1,3,0,0,7,6,0,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96941524e610728f34518828c2),(2,p 0x36db6a94941320e60e728d24418820c2),(2,p 0x1b6d54c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7547 : Forces 14 118 9 [1,3,8,0,7,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1b6db5cb4a0992730839468c41852082902),(2,p 0x6d75494a439ce)] ?_
  decide +kernel

theorem step7548 : Forces 14 118 9 [1,3,0,8,7,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(83,p 0x1b6db6cd4a0b94730939449c844818840c2),(124,p 0x1b6db6cb4a0a92730839441c834618830c2),(578,p 0x1b6db6cb4a0a92730839439c834518828c2),(124,p 0x1b6db5ca4a0992730839439c834518828c2),(1033,p 0x325ad6)] ?_
  decide +kernel

theorem step7549 : Forces 14 118 9 [1,3,0,0,7,6,8,5,0,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step7550 : Forces 14 118 9 [1,3,0,0,7,6,0,5,8,0,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step15567 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,8,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15568 : Forces 14 118 10 [1,3,9,0,7,6,0,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step15569 : Forces 14 118 10 [1,3,0,9,7,6,0,5,0,8,0,0,2] [] Required := by
  refine priced 82 [(1,p 0xdb66ad46cb4a0a92730839439c834618830c2),(6,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0xdb66ad45ca4a0890730839439c834518828c2)] ?_
  decide +kernel

theorem step15570 : Forces 14 118 10 [1,3,0,0,7,6,9,5,0,8,0,0,2] [] Required := by
  refine priced 9996 [(204,p 0xdb66ad46cd4a0624e2d2614929344818840c2),(123,p 0x6db356a2e5a50292712930d24418820c2),(716,p 0x36d9ab515292812938d24418820c2),(123,p 0x36d9ab515292812938d1c318818c2),(306,p 0x6cd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step15571 : Forces 14 118 10 [1,3,0,0,7,6,0,5,9,8,0,0,2] [] Required := by
  refine priced 12 [(1,p 0xdb66ad435691ab41528e612728d34618830c2)] ?_
  decide +kernel

theorem step15572 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,8,9,0,2] [] Required := by
  refine priced 9998 [(377,p 0xd9ac58d628d9a941728e612729134618830c2),(189,p 0xd9ac58d628b96941320e610728d2c518828c2),(377,p 0xd9ac58d628b94941120e610728d2c418820c2),(378,p 0x366b164c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29171 : Forces 14 118 11 [1,3,0,0,7,6,0,5,0,8,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29172 : Forces 14 118 11 [1,3,10,0,7,6,0,5,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step29173 : Forces 14 118 11 [1,3,0,10,7,6,0,5,0,8,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad46cc4a0a92730839441c834518828c2),(527,p 0x366ad45cb4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step29174 : Forces 14 118 11 [1,3,0,0,7,6,10,5,0,8,0,9,2] [] Required := by
  refine priced 9997 [(190,p 0x366ad46cd4a06a4e2d2614929344818840c2),(858,p 0xd9ab515292812938d24418820c2),(381,p 0xd96b515252812938b1c318818c2),(95,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step29175 : Forces 14 118 11 [1,3,0,0,7,6,0,5,10,8,0,9,2] [] Required := by
  refine priced 5002 [(115,p 0x366ad435691ab41728e612729134618830c2),(230,p 0x366ad435691ab41524e612729134618830c2),(172,p 0xd5ac88e73091c318818c2),(115,p 0xc5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step93524 : Forces 14 118 13 [1,3,0,0,7,6,0,5,0,8,10,9,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step162757 : Forces 14 118 15 [1,3,12,0,7,6,0,5,0,8,10,9,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step162758 : Forces 14 118 15 [1,3,12,14,7,6,0,5,0,8,10,9,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step162759 : Forces 14 118 15 [1,3,12,0,7,6,14,5,0,8,10,9,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step162760 : Forces 14 118 15 [1,3,12,0,7,6,0,5,14,8,10,9,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step136316 : Forces 14 118 14 [1,3,12,0,7,6,0,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step162757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162758⟩, True.intro⟩, True.intro⟩, step162759⟩, True.intro⟩, step162760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93525 : Forces 14 118 13 [1,3,12,0,7,6,0,5,0,8,10,9,2] [] Required := by
  refine advance 4 6 ?_ step136316
  decide +kernel

theorem step93526 : Forces 14 118 13 [1,3,0,12,7,6,0,5,0,8,10,9,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step93527 : Forces 14 118 13 [1,3,0,0,7,6,12,5,0,8,10,9,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step93528 : Forces 14 118 13 [1,3,0,0,7,6,0,5,12,8,10,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step53894 : Forces 14 118 12 [1,3,0,0,7,6,0,5,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step93524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93525⟩, step93526⟩, True.intro⟩, True.intro⟩, step93527⟩, True.intro⟩, step93528⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29176 : Forces 14 118 11 [1,3,0,0,7,6,0,5,0,8,10,9,2] [] Required := by
  refine advance 11 13 ?_ step53894
  decide +kernel

theorem step15573 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step29171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29172⟩, step29173⟩, True.intro⟩, True.intro⟩, step29174⟩, True.intro⟩, step29175⟩, True.intro⟩, step29176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7551 : Forces 14 118 9 [1,3,0,0,7,6,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step15567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15568⟩, step15569⟩, True.intro⟩, True.intro⟩, step15570⟩, True.intro⟩, step15571⟩, True.intro⟩, step15572⟩, step15573⟩, True.intro⟩
  decide +kernel

theorem step15574 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e610728f34518828c2),(2,p 0x1b358b36a94941320e60e728d24418820c2),(2,p 0xd9ac5954c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15575 : Forces 14 118 10 [1,3,9,0,7,6,0,5,0,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step15576 : Forces 14 118 10 [1,3,0,9,7,6,0,5,0,0,8,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step15577 : Forces 14 118 10 [1,3,0,0,7,6,9,5,0,0,8,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15578 : Forces 14 118 10 [1,3,0,0,7,6,0,5,9,0,8,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15579 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,9,8,0,2] [] Required := by
  refine priced 9998 [(377,p 0xd9ac58d628d9a941728e612729134618830c2),(189,p 0xd9ac58d628b96941320e610728d2c518828c2),(377,p 0xd9ac58d628b94941120e610728d2c418820c2),(378,p 0x366b164c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29177 : Forces 14 118 11 [1,3,0,0,7,6,0,5,0,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step29178 : Forces 14 118 11 [1,3,10,0,7,6,0,5,0,0,8,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step29179 : Forces 14 118 11 [1,3,0,10,7,6,0,5,0,0,8,9,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step29180 : Forces 14 118 11 [1,3,0,0,7,6,10,5,0,0,8,9,2] [] Required := by
  refine priced 9996 [(190,p 0x1b6cd4a06a4e2d2614929344818840c2),(858,p 0x6d5292812938d24418820c2),(381,p 0x5d5252812938b1c318818c2),(95,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step29181 : Forces 14 118 11 [1,3,0,0,7,6,0,5,10,0,8,9,2] [] Required := by
  refine priced 5002 [(115,p 0x1b35491aa41728e612729134618830c2),(230,p 0x1b35491aa41524e612729134618830c2),(172,p 0xa52888e73091c318818c2),(115,p 0xa52839ce1c318818c2)] ?_
  decide +kernel

theorem step93529 : Forces 14 118 13 [1,3,0,0,7,6,0,5,0,10,8,9,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93530 : Forces 14 118 13 [1,3,12,0,7,6,0,5,0,10,8,9,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step93531 : Forces 14 118 13 [1,3,0,12,7,6,0,5,0,10,8,9,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step93532 : Forces 14 118 13 [1,3,0,0,7,6,12,5,0,10,8,9,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93533 : Forces 14 118 13 [1,3,0,0,7,6,0,5,12,10,8,9,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53895 : Forces 14 118 12 [1,3,0,0,7,6,0,5,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step93529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93530⟩, step93531⟩, True.intro⟩, True.intro⟩, step93532⟩, True.intro⟩, step93533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29182 : Forces 14 118 11 [1,3,0,0,7,6,0,5,0,10,8,9,2] [] Required := by
  refine advance 11 13 ?_ step53895
  decide +kernel

theorem step15580 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step29177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29178⟩, step29179⟩, True.intro⟩, True.intro⟩, step29180⟩, True.intro⟩, step29181⟩, step29182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7552 : Forces 14 118 9 [1,3,0,0,7,6,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step15574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15575⟩, step15576⟩, True.intro⟩, True.intro⟩, step15577⟩, True.intro⟩, step15578⟩, step15579⟩, True.intro⟩, step15580⟩, True.intro⟩
  decide +kernel

theorem step15581 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step15582 : Forces 14 118 10 [1,3,9,0,7,6,0,5,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step15583 : Forces 14 118 10 [1,3,0,9,7,6,0,5,0,0,0,8,2] [] Required := by
  refine priced 9997 [(139,p 0x6db6cd4a0a94730939441c834618830c2),(694,p 0x6db6cb4a0a92730839441c834618830c2),(278,p 0x6d525291e39cc)] ?_
  decide +kernel

theorem step15584 : Forces 14 118 10 [1,3,0,0,7,6,9,5,0,0,0,8,2] [] Required := by
  refine priced 10008 [(73,p 0x6db6cd4a06a4e35261a92954c818840c2),(48,p 0x6db6cd4a06a4e2d261492954c818840c2),(73,p 0x6db6cd4a06a4e2d2614929544718838c2),(896,p 0x1b6d5292812938d24418820c2),(387,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step15585 : Forces 14 118 10 [1,3,0,0,7,6,0,5,9,0,0,8,2] [] Required := by
  refine priced 9998 [(56,p 0x6db35491aa41728e614729134618830c2),(281,p 0x6db35491aa41528e612729134618830c2),(112,p 0x6db354918a41524e612729134618830c2),(225,p 0x6db354918a41524e612728d34618830c2),(56,p 0x6db354918a41524e612728d34518828c2),(450,p 0x6ca52888e73091c318818c2),(224,p 0x5ad6)] ?_
  decide +kernel

theorem step53896 : Forces 14 118 12 [1,3,0,0,7,6,0,5,0,9,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93534 : Forces 14 118 13 [1,3,11,0,7,6,0,5,0,9,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step93535 : Forces 14 118 13 [1,3,11,12,7,6,0,5,0,9,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step93536 : Forces 14 118 13 [1,3,11,0,7,6,12,5,0,9,0,8,2] [] Required := by
  refine priced 10003 [(286,p 0x1b356a365a50292714930949488c41862083102),(857,p 0x6cd5a8a94940949c68a41842082102),(2000,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step93537 : Forces 14 118 13 [1,3,11,0,7,6,0,5,12,9,0,8,2] [] Required := by
  refine priced 10005 [(556,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(185,p 0x1b356a1ab48d5a0a92730839468c41862083102)] ?_
  decide +kernel

theorem step181260 : Forces 14 118 17 [1,3,11,0,7,6,0,5,0,9,12,8,2] [16] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step181261 : Forces 14 118 17 [1,3,11,16,7,6,0,5,0,9,12,8,2] [] Required := by
  refine collision 0 4 9 13 31 ?_
  decide +kernel

theorem step181262 : Forces 14 118 17 [1,3,11,0,7,6,16,5,0,9,12,8,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step181263 : Forces 14 118 17 [1,3,11,0,7,6,0,5,16,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step174525 : Forces 14 118 16 [1,3,11,0,7,6,0,5,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step181260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181261⟩, True.intro⟩, True.intro⟩, step181262⟩, True.intro⟩, step181263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162761 : Forces 14 118 15 [1,3,11,0,7,6,0,5,0,9,12,8,2] [] Required := by
  refine advance 0 3 ?_ step174525
  decide +kernel

theorem step136317 : Forces 14 118 14 [1,3,11,0,7,6,0,5,0,9,12,8,2] [] Required := by
  refine advance 1 3 ?_ step162761
  decide +kernel

theorem step93538 : Forces 14 118 13 [1,3,11,0,7,6,0,5,0,9,12,8,2] [] Required := by
  refine advance 4 6 ?_ step136317
  decide +kernel

theorem step53897 : Forces 14 118 12 [1,3,11,0,7,6,0,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step93534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step93535⟩, True.intro⟩, True.intro⟩, step93536⟩, True.intro⟩, step93537⟩, True.intro⟩, step93538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53898 : Forces 14 118 12 [1,3,0,11,7,6,0,5,0,9,0,8,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46cd4a0a94730939441c834618830c2),(192,p 0x366ad46cb4a0a92730839441c834618830c2),(385,p 0x1b356a2a525044839839ca24418820c2),(192,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step53899 : Forces 14 118 12 [1,3,0,0,7,6,11,5,0,9,0,8,2] [] Required := by
  refine priced 9999 [(231,p 0x366ad46cd4a05a4e292614929134618830c2),(1112,p 0xd9ab515292812938d24418820c2),(46,p 0xd96b515292812938b1c318818c2),(139,p 0x2d6b264a501c318818c2)] ?_
  decide +kernel

theorem step53900 : Forces 14 118 12 [1,3,0,0,7,6,0,5,11,9,0,8,2] [] Required := by
  refine priced 10004 [(753,p 0x366ad435691ab41528e612728f34618830c2),(215,p 0x6cb5a888e73091c318818c2),(107,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step93539 : Forces 14 118 13 [1,3,0,0,7,6,0,5,0,9,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step162762 : Forces 14 118 15 [1,3,12,0,7,6,0,5,0,9,11,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step162763 : Forces 14 118 15 [1,3,12,14,7,6,0,5,0,9,11,8,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step162764 : Forces 14 118 15 [1,3,12,0,7,6,14,5,0,9,11,8,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step162765 : Forces 14 118 15 [1,3,12,0,7,6,0,5,14,9,11,8,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step136318 : Forces 14 118 14 [1,3,12,0,7,6,0,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step162762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162763⟩, True.intro⟩, True.intro⟩, step162764⟩, True.intro⟩, step162765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93540 : Forces 14 118 13 [1,3,12,0,7,6,0,5,0,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step136318
  decide +kernel

theorem step93541 : Forces 14 118 13 [1,3,0,12,7,6,0,5,0,9,11,8,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step93542 : Forces 14 118 13 [1,3,0,0,7,6,12,5,0,9,11,8,2] [] Required := by
  refine collision 4 8 9 13 30 ?_
  decide +kernel

theorem step93543 : Forces 14 118 13 [1,3,0,0,7,6,0,5,12,9,11,8,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step53901 : Forces 14 118 12 [1,3,0,0,7,6,0,5,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step93539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93540⟩, step93541⟩, True.intro⟩, True.intro⟩, step93542⟩, True.intro⟩, step93543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29183 : Forces 14 118 11 [1,3,0,0,7,6,0,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step53896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53897⟩, step53898⟩, True.intro⟩, True.intro⟩, step53899⟩, True.intro⟩, step53900⟩, True.intro⟩, step53901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15586 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,9,0,8,2] [] Required := by
  refine advance 11 13 ?_ step29183
  decide +kernel

theorem step53902 : Forces 14 118 12 [1,3,0,0,7,6,0,5,0,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53903 : Forces 14 118 12 [1,3,11,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step53904 : Forces 14 118 12 [1,3,0,11,7,6,0,5,0,0,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x1b6cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step53905 : Forces 14 118 12 [1,3,0,0,7,6,11,5,0,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step53906 : Forces 14 118 12 [1,3,0,0,7,6,0,5,11,0,9,8,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step93544 : Forces 14 118 13 [1,3,0,0,7,6,0,5,0,11,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step162766 : Forces 14 118 15 [1,3,12,0,7,6,0,5,0,11,9,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839478c41852082902),(2,p 0x54a4a0990730739468841842082102),(2,p 0x264a504473982108)] ?_
  decide +kernel

theorem step162767 : Forces 14 118 15 [1,3,12,14,7,6,0,5,0,11,9,8,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step162768 : Forces 14 118 15 [1,3,12,0,7,6,14,5,0,11,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162769 : Forces 14 118 15 [1,3,12,0,7,6,0,5,14,11,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136319 : Forces 14 118 14 [1,3,12,0,7,6,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step162766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162767⟩, True.intro⟩, True.intro⟩, step162768⟩, True.intro⟩, step162769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93545 : Forces 14 118 13 [1,3,12,0,7,6,0,5,0,11,9,8,2] [] Required := by
  refine advance 4 6 ?_ step136319
  decide +kernel

theorem step93546 : Forces 14 118 13 [1,3,0,12,7,6,0,5,0,11,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step93547 : Forces 14 118 13 [1,3,0,0,7,6,12,5,0,11,9,8,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step93548 : Forces 14 118 13 [1,3,0,0,7,6,0,5,12,11,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step53907 : Forces 14 118 12 [1,3,0,0,7,6,0,5,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step93544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93545⟩, step93546⟩, True.intro⟩, True.intro⟩, step93547⟩, True.intro⟩, step93548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29184 : Forces 14 118 11 [1,3,0,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step53902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53903⟩, step53904⟩, True.intro⟩, True.intro⟩, step53905⟩, True.intro⟩, step53906⟩, step53907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15587 : Forces 14 118 10 [1,3,0,0,7,6,0,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29184
  decide +kernel

theorem step7553 : Forces 14 118 9 [1,3,0,0,7,6,0,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15582⟩, step15583⟩, True.intro⟩, True.intro⟩, step15584⟩, True.intro⟩, step15585⟩, step15586⟩, step15587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3240 : Forces 14 118 8 [1,3,0,0,7,6,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7547⟩, step7548⟩, True.intro⟩, True.intro⟩, step7549⟩, True.intro⟩, step7550⟩, step7551⟩, step7552⟩, step7553⟩, True.intro⟩
  decide +kernel

theorem step3241 : Forces 14 118 8 [1,3,0,0,0,6,7,5,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step7554 : Forces 14 118 9 [1,3,0,0,0,6,0,5,7,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a922d482a49cc44f34518828c2),(2,p 0x36db6529229482641cc3cd24418820c2),(2,p 0x6db294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7555 : Forces 14 118 9 [1,3,8,0,0,6,0,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step7556 : Forces 14 118 9 [1,3,0,8,0,6,0,5,7,0,0,0,2] [] Required := by
  refine priced 10002 [(333,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db35491aa41528e622414834618830c2),(667,p 0x1b6d7294914a41320e61a314824418820c2),(1000,p 0x325ad6)] ?_
  decide +kernel

theorem step7557 : Forces 14 118 9 [1,3,0,0,8,6,0,5,7,0,0,0,2] [] Required := by
  refine priced 10000 [(142,p 0x1b6db35491aa41728e614729134618830c2),(284,p 0x1b6db35491aa41524e612729134618830c2),(141,p 0x1b6db35491aa41524e612728f34618830c2),(142,p 0x1b6db354918a41524e612728d34618830c2),(497,p 0x1b6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step7558 : Forces 14 118 9 [1,3,0,0,0,6,8,5,7,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x1b6db35491aa40d51c6a8c5d544818840c2),(816,p 0x6db6ca52452903cd24418820c2),(409,p 0xdb652943491c318818c2)] ?_
  decide +kernel

theorem step7559 : Forces 14 118 9 [1,3,0,0,0,6,0,5,7,8,0,0,2] [] Required := by
  refine priced 10001 [(617,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(124,p 0x1b6cd5a86ad235682a51cc3cd34518828c2),(123,p 0x6db2d6a2a49cc34924418820c2)] ?_
  decide +kernel

theorem step15588 : Forces 14 118 10 [1,3,0,0,0,6,0,5,7,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15589 : Forces 14 118 10 [1,3,9,0,0,6,0,5,7,0,8,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step15590 : Forces 14 118 10 [1,3,0,9,0,6,0,5,7,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15591 : Forces 14 118 10 [1,3,0,0,9,6,0,5,7,0,8,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15592 : Forces 14 118 10 [1,3,0,0,0,6,9,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15593 : Forces 14 118 10 [1,3,0,0,0,6,0,5,7,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step29185 : Forces 14 118 11 [1,3,0,0,0,6,0,5,7,0,8,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29186 : Forces 14 118 11 [1,3,10,0,0,6,0,5,7,0,8,9,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step29187 : Forces 14 118 11 [1,3,0,10,0,6,0,5,7,0,8,9,2] [] Required := by
  refine priced 10001 [(414,p 0x1b35491aa41728e626414834618830c2),(69,p 0x1b35491aa41524e622414834618830c2),(69,p 0x192d4914a41320e61a31482c418820c2),(620,p 0x17294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step29188 : Forces 14 118 11 [1,3,0,0,10,6,0,5,7,0,8,9,2] [] Required := by
  refine priced 5002 [(115,p 0x1b35491aa41728e612729134618830c2),(230,p 0x1b35491aa41524e612729134618830c2),(172,p 0xa52888e73091c318818c2),(115,p 0xa52839ce1c318818c2)] ?_
  decide +kernel

theorem step29189 : Forces 14 118 11 [1,3,0,0,0,6,10,5,7,0,8,9,2] [] Required := by
  refine priced 10002 [(952,p 0xd96a48a520528e44f24418820c2),(477,p 0x2e52923cb24418820c2),(476,p 0x2a529234b1c318818c2)] ?_
  decide +kernel

theorem step29190 : Forces 14 118 11 [1,3,0,0,0,6,0,5,7,10,8,9,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step15594 : Forces 14 118 10 [1,3,0,0,0,6,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step29185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29186⟩, step29187⟩, step29188⟩, True.intro⟩, step29189⟩, True.intro⟩, True.intro⟩, step29190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7560 : Forces 14 118 9 [1,3,0,0,0,6,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step15588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15589⟩, step15590⟩, step15591⟩, True.intro⟩, step15592⟩, True.intro⟩, True.intro⟩, step15593⟩, True.intro⟩, step15594⟩, True.intro⟩
  decide +kernel

theorem step15595 : Forces 14 118 10 [1,3,0,0,0,6,0,5,7,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step15596 : Forces 14 118 10 [1,3,9,0,0,6,0,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step15597 : Forces 14 118 10 [1,3,0,9,0,6,0,5,7,0,0,8,2] [] Required := by
  refine priced 9997 [(379,p 0x6db35491aa41728e626414834618830c2),(113,p 0x6db35491aa41524e622414834618830c2),(38,p 0x6db2d4914a41324e61a314824418820c2),(644,p 0x6d7294914a41320e61a314824418820c2),(871,p 0x5ad6)] ?_
  decide +kernel

theorem step15598 : Forces 14 118 10 [1,3,0,0,9,6,0,5,7,0,0,8,2] [] Required := by
  refine priced 9998 [(56,p 0x6db35491aa41728e614729134618830c2),(281,p 0x6db35491aa41528e612729134618830c2),(112,p 0x6db354918a41524e612729134618830c2),(225,p 0x6db354918a41524e612728d34618830c2),(56,p 0x6db354918a41524e612728d34518828c2),(450,p 0x6ca52888e73091c318818c2),(224,p 0x5ad6)] ?_
  decide +kernel

theorem step15599 : Forces 14 118 10 [1,3,0,0,0,6,9,5,7,0,0,8,2] [] Required := by
  refine priced 10001 [(187,p 0x6db35491aa40c51c5a8c55344718838c2),(187,p 0x6db2d4914a40a51c528c4cd24418820c2),(654,p 0x1b6ca52452903cd24418820c2),(187,p 0x1b5ca52452903cd24418820c2),(280,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step15600 : Forces 14 118 10 [1,3,0,0,0,6,0,5,7,9,0,8,2] [] Required := by
  refine priced 9998 [(664,p 0x6cd5a86ad235682e51cc4cf34618830c2),(41,p 0x6cd5a86ad235682a51cc3cd34518828c2),(166,p 0x1b2d6a2649cc34924418820c2),(208,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step53908 : Forces 14 118 12 [1,3,0,0,0,6,0,5,7,0,9,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step53909 : Forces 14 118 12 [1,3,11,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step136320 : Forces 14 118 14 [1,3,0,11,0,6,0,5,7,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136321 : Forces 14 118 14 [1,3,13,11,0,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136322 : Forces 14 118 14 [1,3,0,11,13,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step136323 : Forces 14 118 14 [1,3,0,11,0,6,13,5,7,0,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step136324 : Forces 14 118 14 [1,3,0,11,0,6,0,5,7,13,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93549 : Forces 14 118 13 [1,3,0,11,0,6,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step136320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136321⟩, True.intro⟩, step136322⟩, True.intro⟩, step136323⟩, True.intro⟩, True.intro⟩, step136324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53910 : Forces 14 118 12 [1,3,0,11,0,6,0,5,7,0,9,8,2] [] Required := by
  refine advance 7 9 ?_ step93549
  decide +kernel

theorem step53911 : Forces 14 118 12 [1,3,0,0,11,6,0,5,7,0,9,8,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step53912 : Forces 14 118 12 [1,3,0,0,0,6,11,5,7,0,9,8,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step53913 : Forces 14 118 12 [1,3,0,0,0,6,0,5,7,11,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29191 : Forces 14 118 11 [1,3,0,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step53908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53909⟩, step53910⟩, step53911⟩, True.intro⟩, step53912⟩, True.intro⟩, True.intro⟩, step53913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15601 : Forces 14 118 10 [1,3,0,0,0,6,0,5,7,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29191
  decide +kernel

theorem step7561 : Forces 14 118 9 [1,3,0,0,0,6,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step15595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15596⟩, step15597⟩, step15598⟩, True.intro⟩, step15599⟩, True.intro⟩, True.intro⟩, step15600⟩, step15601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3242 : Forces 14 118 8 [1,3,0,0,0,6,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step7554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7555⟩, step7556⟩, step7557⟩, True.intro⟩, step7558⟩, True.intro⟩, True.intro⟩, step7559⟩, step7560⟩, step7561⟩, True.intro⟩
  decide +kernel

end Pure14L118
