import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22663 : Forces 14 118 10 [3,1,0,0,0,8,0,0,0,6,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22664 : Forces 14 118 10 [3,1,9,0,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b65528e62278c41862083102),(833,p 0xd9ab51555120e61e58841842082102),(417,p 0x16b59544f1ce61a2108),(416,p 0x1344739c294a)] ?_
  decide +kernel

theorem step22665 : Forces 14 118 10 [3,1,0,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10004 [(108,p 0xd9ab51b6d528e626414834618830c2),(161,p 0xd9ab51b5d528e622414834618830c2),(161,p 0xd9ab51b5d524e622394834618830c2),(645,p 0xd9ab51755320e61e314824418820c2),(162,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step43017 : Forces 14 118 11 [3,1,0,0,9,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step43018 : Forces 14 118 11 [3,1,10,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6cd5a8daea92730839478c41862083102),(454,p 0x6cd5a8baa990730839468a41852082902),(2273,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step43019 : Forces 14 118 11 [3,1,0,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a8daea92730839439c834518828c2),(278,p 0x366ad455344839839ca24418820c2)] ?_
  decide +kernel

theorem step82248 : Forces 14 118 12 [3,1,0,0,9,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step159523 : Forces 14 118 14 [3,1,11,0,9,8,10,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step159524 : Forces 14 118 14 [3,1,11,13,9,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173158 : Forces 14 118 15 [3,1,11,0,9,8,10,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173159 : Forces 14 118 15 [3,1,11,14,9,8,10,13,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173160 : Forces 14 118 15 [3,1,11,0,9,8,10,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step173161 : Forces 14 118 15 [3,1,11,0,9,8,10,13,0,6,14,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step159525 : Forces 14 118 14 [3,1,11,0,9,8,10,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173160⟩, True.intro⟩, step173161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159526 : Forces 14 118 14 [3,1,11,0,9,8,10,0,13,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step159527 : Forces 14 118 14 [3,1,11,0,9,8,10,0,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step130650 : Forces 14 118 13 [3,1,11,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159525⟩, step159526⟩, True.intro⟩, step159527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82249 : Forces 14 118 12 [3,1,11,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130650
  decide +kernel

theorem step82250 : Forces 14 118 12 [3,1,0,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a36b948389418420a34518828c2),(527,p 0x1b356a36a928388418420a2c518828c2)] ?_
  decide +kernel

theorem step130651 : Forces 14 118 13 [3,1,0,0,9,8,10,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173162 : Forces 14 118 15 [3,1,12,0,9,8,10,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173163 : Forces 14 118 15 [3,1,12,14,9,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step180440 : Forces 14 118 16 [3,1,12,0,9,8,10,11,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180441 : Forces 14 118 16 [3,1,12,15,9,8,10,11,14,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step180442 : Forces 14 118 16 [3,1,12,0,9,8,10,11,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step173164 : Forces 14 118 15 [3,1,12,0,9,8,10,11,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step180440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173165 : Forces 14 118 15 [3,1,12,0,9,8,10,11,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159528 : Forces 14 118 14 [3,1,12,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173164⟩, True.intro⟩, step173165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130652 : Forces 14 118 13 [3,1,12,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159528
  decide +kernel

theorem step130653 : Forces 14 118 13 [3,1,0,12,9,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130654 : Forces 14 118 13 [3,1,0,0,9,8,10,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step130655 : Forces 14 118 13 [3,1,0,0,9,8,10,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step82251 : Forces 14 118 12 [3,1,0,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130652⟩, step130653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130654⟩, True.intro⟩, step130655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82252 : Forces 14 118 12 [3,1,0,0,9,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step82253 : Forces 14 118 12 [3,1,0,0,9,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step43020 : Forces 14 118 11 [3,1,0,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82249⟩, step82250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82251⟩, step82252⟩, True.intro⟩, step82253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82254 : Forces 14 118 12 [3,1,0,0,9,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159529 : Forces 14 118 14 [3,1,11,0,9,8,0,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159530 : Forces 14 118 14 [3,1,11,13,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173166 : Forces 14 118 15 [3,1,11,0,9,8,13,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173167 : Forces 14 118 15 [3,1,11,14,9,8,13,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173168 : Forces 14 118 15 [3,1,11,0,9,8,13,10,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step173169 : Forces 14 118 15 [3,1,11,0,9,8,13,10,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step159531 : Forces 14 118 14 [3,1,11,0,9,8,13,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173168⟩, True.intro⟩, step173169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173170 : Forces 14 118 15 [3,1,11,0,9,8,0,10,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173171 : Forces 14 118 15 [3,1,11,14,9,8,0,10,13,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step184781 : Forces 14 118 17 [3,1,11,0,9,8,14,10,13,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184782 : Forces 14 118 17 [3,1,11,16,9,8,14,10,13,6,0,5,2] [] Required := by
  refine collision 1 5 6 9 37 ?_
  decide +kernel

theorem step184783 : Forces 14 118 17 [3,1,11,0,9,8,14,10,13,6,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step180443 : Forces 14 118 16 [3,1,11,0,9,8,14,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step184781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173172 : Forces 14 118 15 [3,1,11,0,9,8,14,10,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180443
  decide +kernel

theorem step173173 : Forces 14 118 15 [3,1,11,0,9,8,0,10,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step159532 : Forces 14 118 14 [3,1,11,0,9,8,0,10,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step173170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173171⟩, True.intro⟩, True.intro⟩, step173172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159533 : Forces 14 118 14 [3,1,11,0,9,8,0,10,0,6,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc2c420c2104)] ?_
  decide +kernel

theorem step130656 : Forces 14 118 13 [3,1,11,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159530⟩, True.intro⟩, True.intro⟩, step159531⟩, True.intro⟩, step159532⟩, True.intro⟩, step159533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82255 : Forces 14 118 12 [3,1,11,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130656
  decide +kernel

theorem step82256 : Forces 14 118 12 [3,1,0,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c834518828c2),(385,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step130657 : Forces 14 118 13 [3,1,0,0,9,8,11,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173174 : Forces 14 118 15 [3,1,12,0,9,8,11,10,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173175 : Forces 14 118 15 [3,1,12,14,9,8,11,10,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step180444 : Forces 14 118 16 [3,1,12,0,9,8,11,10,14,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180445 : Forces 14 118 16 [3,1,12,15,9,8,11,10,14,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step180446 : Forces 14 118 16 [3,1,12,0,9,8,11,10,14,6,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step173176 : Forces 14 118 15 [3,1,12,0,9,8,11,10,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step180444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173177 : Forces 14 118 15 [3,1,12,0,9,8,11,10,0,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step159534 : Forces 14 118 14 [3,1,12,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173176⟩, True.intro⟩, step173177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130658 : Forces 14 118 13 [3,1,12,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159534
  decide +kernel

theorem step130659 : Forces 14 118 13 [3,1,0,12,9,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step130660 : Forces 14 118 13 [3,1,0,0,9,8,11,10,12,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step130661 : Forces 14 118 13 [3,1,0,0,9,8,11,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82257 : Forces 14 118 12 [3,1,0,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130658⟩, step130659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130660⟩, True.intro⟩, step130661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82258 : Forces 14 118 12 [3,1,0,0,9,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step82259 : Forces 14 118 12 [3,1,0,0,9,8,0,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step43021 : Forces 14 118 11 [3,1,0,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82255⟩, step82256⟩, True.intro⟩, True.intro⟩, step82257⟩, True.intro⟩, step82258⟩, True.intro⟩, step82259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82260 : Forces 14 118 12 [3,1,0,0,9,8,0,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step82261 : Forces 14 118 12 [3,1,11,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x366ad435692ea92730839478c41862083102),(2308,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step82262 : Forces 14 118 12 [3,1,0,11,9,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step130662 : Forces 14 118 13 [3,1,0,0,9,8,11,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step130663 : Forces 14 118 13 [3,1,12,0,9,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step130664 : Forces 14 118 13 [3,1,0,12,9,8,11,0,10,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step130665 : Forces 14 118 13 [3,1,0,0,9,8,11,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step130666 : Forces 14 118 13 [3,1,0,0,9,8,11,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82263 : Forces 14 118 12 [3,1,0,0,9,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step130662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130663⟩, step130664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130665⟩, True.intro⟩, True.intro⟩, step130666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82264 : Forces 14 118 12 [3,1,0,0,9,8,0,11,10,6,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step82265 : Forces 14 118 12 [3,1,0,0,9,8,0,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step43022 : Forces 14 118 11 [3,1,0,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step82260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82261⟩, step82262⟩, True.intro⟩, True.intro⟩, step82263⟩, step82264⟩, True.intro⟩, True.intro⟩, step82265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43023 : Forces 14 118 11 [3,1,0,0,9,8,0,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step22666 : Forces 14 118 10 [3,1,0,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43018⟩, step43019⟩, True.intro⟩, True.intro⟩, step43020⟩, step43021⟩, step43022⟩, True.intro⟩, step43023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43024 : Forces 14 118 11 [3,1,0,0,0,8,9,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step43025 : Forces 14 118 11 [3,1,10,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x6cd5a8aaa420e21061e58841842082102),(1428,p 0x16b59521081a2108),(1429,p 0x132108162108)] ?_
  decide +kernel

theorem step43026 : Forces 14 118 11 [3,1,0,10,0,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8daa520e250622394834618828c2),(445,p 0x6cd5a8daa520e25062239482c518820c2),(666,p 0x6cd5a8aaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step82266 : Forces 14 118 12 [3,1,0,0,10,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step159535 : Forces 14 118 14 [3,1,11,0,10,8,9,0,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step159536 : Forces 14 118 14 [3,1,11,13,10,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step173178 : Forces 14 118 15 [3,1,11,0,10,8,9,13,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173179 : Forces 14 118 15 [3,1,11,14,10,8,9,13,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a5250)] ?_
  decide +kernel

theorem step173180 : Forces 14 118 15 [3,1,11,0,10,8,9,13,14,6,0,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step173181 : Forces 14 118 15 [3,1,11,0,10,8,9,13,0,6,14,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step159537 : Forces 14 118 14 [3,1,11,0,10,8,9,13,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173180⟩, True.intro⟩, step173181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159538 : Forces 14 118 14 [3,1,11,0,10,8,9,0,13,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step159539 : Forces 14 118 14 [3,1,11,0,10,8,9,0,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step130667 : Forces 14 118 13 [3,1,11,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159537⟩, step159538⟩, True.intro⟩, step159539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82267 : Forces 14 118 12 [3,1,11,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130667
  decide +kernel

theorem step82268 : Forces 14 118 12 [3,1,0,11,10,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a948389418420a2c518828c2),(417,p 0xd9ab51554841c420c24418820c2)] ?_
  decide +kernel

theorem step130668 : Forces 14 118 13 [3,1,0,0,10,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173182 : Forces 14 118 15 [3,1,12,0,10,8,9,11,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173183 : Forces 14 118 15 [3,1,12,14,10,8,9,11,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step173184 : Forces 14 118 15 [3,1,12,0,10,8,9,11,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step173185 : Forces 14 118 15 [3,1,12,0,10,8,9,11,0,6,14,5,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step159540 : Forces 14 118 14 [3,1,12,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173184⟩, True.intro⟩, step173185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130669 : Forces 14 118 13 [3,1,12,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159540
  decide +kernel

theorem step130670 : Forces 14 118 13 [3,1,0,12,10,8,9,11,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130671 : Forces 14 118 13 [3,1,0,0,10,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step130672 : Forces 14 118 13 [3,1,0,0,10,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step82269 : Forces 14 118 12 [3,1,0,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130669⟩, step130670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130671⟩, True.intro⟩, step130672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82270 : Forces 14 118 12 [3,1,0,0,10,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step82271 : Forces 14 118 12 [3,1,0,0,10,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step43027 : Forces 14 118 11 [3,1,0,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82267⟩, step82268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82269⟩, step82270⟩, True.intro⟩, step82271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82272 : Forces 14 118 12 [3,1,0,0,0,8,9,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step82273 : Forces 14 118 12 [3,1,11,0,0,8,9,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step82274 : Forces 14 118 12 [3,1,0,11,0,8,9,10,0,6,0,5,2] [] Required := by
  refine priced 10002 [(84,p 0x366ad46cd4a0624e292626414834618830c2),(168,p 0x366ad46cc4a0524e292626414834618830c2),(84,p 0x366ad46cc4a0524e292626414834618828c2),(1009,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step82275 : Forces 14 118 12 [3,1,0,0,11,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82276 : Forces 14 118 12 [3,1,0,0,0,8,9,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step82277 : Forces 14 118 12 [3,1,0,0,0,8,9,10,0,6,11,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step43028 : Forces 14 118 11 [3,1,0,0,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82273⟩, step82274⟩, step82275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82276⟩, True.intro⟩, step82277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82278 : Forces 14 118 12 [3,1,0,0,0,8,9,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step82279 : Forces 14 118 12 [3,1,11,0,0,8,9,0,10,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step82280 : Forces 14 118 12 [3,1,0,11,0,8,9,0,10,6,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step82281 : Forces 14 118 12 [3,1,0,0,11,8,9,0,10,6,0,5,2] [] Required := by
  refine priced 10000 [(541,p 0x366ad435692a520e250610828f2c518828c2),(540,p 0x366ad435692a520e250610828d2c518820c2),(270,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step82282 : Forces 14 118 12 [3,1,0,0,0,8,9,11,10,6,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step82283 : Forces 14 118 12 [3,1,0,0,0,8,9,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step43029 : Forces 14 118 11 [3,1,0,0,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step82278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82279⟩, step82280⟩, step82281⟩, True.intro⟩, True.intro⟩, step82282⟩, True.intro⟩, True.intro⟩, step82283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43030 : Forces 14 118 11 [3,1,0,0,0,8,9,0,0,6,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step22667 : Forces 14 118 10 [3,1,0,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43025⟩, step43026⟩, step43027⟩, True.intro⟩, True.intro⟩, step43028⟩, step43029⟩, True.intro⟩, step43030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43031 : Forces 14 118 11 [3,1,0,0,0,8,0,9,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step43032 : Forces 14 118 11 [3,1,10,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941120e61e68841842082102),(834,p 0x6cd5a8a9494111ce61a58841842082102),(833,p 0x4a521ce7162108),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step43033 : Forces 14 118 11 [3,1,0,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 9996 [(180,p 0x6cd5a8d9a941728e626414834618830c2),(90,p 0x6cd5a8d9a941524e622414834618830c2),(45,p 0x6cd5a8d9a941524e622394834618830c2),(90,p 0x6cd5a8d96941524e622394834618830c2),(856,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step82284 : Forces 14 118 12 [3,1,0,0,10,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step159541 : Forces 14 118 14 [3,1,11,0,10,8,0,9,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step159542 : Forces 14 118 14 [3,1,11,13,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173186 : Forces 14 118 15 [3,1,11,0,10,8,13,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173187 : Forces 14 118 15 [3,1,11,14,10,8,13,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a5250)] ?_
  decide +kernel

theorem step184784 : Forces 14 118 17 [3,1,11,0,10,8,13,9,14,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184785 : Forces 14 118 17 [3,1,11,16,10,8,13,9,14,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step184786 : Forces 14 118 17 [3,1,11,0,10,8,13,9,14,6,16,5,2] [] Required := by
  refine collision 7 9 10 13 23 ?_
  decide +kernel

theorem step180447 : Forces 14 118 16 [3,1,11,0,10,8,13,9,14,6,0,5,2] [] Required := by
  refine splitGap ?_ step184784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173188 : Forces 14 118 15 [3,1,11,0,10,8,13,9,14,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step180447
  decide +kernel

theorem step173189 : Forces 14 118 15 [3,1,11,0,10,8,13,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step159543 : Forces 14 118 14 [3,1,11,0,10,8,13,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173188⟩, True.intro⟩, step173189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173190 : Forces 14 118 15 [3,1,11,0,10,8,0,9,13,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step173191 : Forces 14 118 15 [3,1,11,14,10,8,0,9,13,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step173192 : Forces 14 118 15 [3,1,11,0,10,8,14,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step173193 : Forces 14 118 15 [3,1,11,0,10,8,0,9,13,6,14,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step159544 : Forces 14 118 14 [3,1,11,0,10,8,0,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step173190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173191⟩, True.intro⟩, True.intro⟩, step173192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159545 : Forces 14 118 14 [3,1,11,0,10,8,0,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step130673 : Forces 14 118 13 [3,1,11,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step159541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159542⟩, True.intro⟩, True.intro⟩, step159543⟩, True.intro⟩, step159544⟩, True.intro⟩, step159545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82285 : Forces 14 118 12 [3,1,11,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130673
  decide +kernel

theorem step82286 : Forces 14 118 12 [3,1,0,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x366ad46cb4a0a92730839439c834518828c2),(385,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step130674 : Forces 14 118 13 [3,1,0,0,10,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step173194 : Forces 14 118 15 [3,1,12,0,10,8,11,9,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173195 : Forces 14 118 15 [3,1,12,14,10,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step173196 : Forces 14 118 15 [3,1,12,0,10,8,11,9,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step173197 : Forces 14 118 15 [3,1,12,0,10,8,11,9,0,6,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step159546 : Forces 14 118 14 [3,1,12,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step173194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173196⟩, True.intro⟩, step173197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130675 : Forces 14 118 13 [3,1,12,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step159546
  decide +kernel

theorem step130676 : Forces 14 118 13 [3,1,0,12,10,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0xd9ab51b352814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step130677 : Forces 14 118 13 [3,1,0,0,10,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step130678 : Forces 14 118 13 [3,1,0,0,10,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82287 : Forces 14 118 12 [3,1,0,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step130674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130675⟩, step130676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130677⟩, True.intro⟩, step130678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82288 : Forces 14 118 12 [3,1,0,0,10,8,0,9,11,6,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step82289 : Forces 14 118 12 [3,1,0,0,10,8,0,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step43034 : Forces 14 118 11 [3,1,0,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82285⟩, step82286⟩, True.intro⟩, True.intro⟩, step82287⟩, True.intro⟩, step82288⟩, True.intro⟩, step82289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82290 : Forces 14 118 12 [3,1,0,0,0,8,10,9,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step82291 : Forces 14 118 12 [3,1,11,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e68841842082102),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step82292 : Forces 14 118 12 [3,1,0,11,0,8,10,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(84,p 0x366ad46cd4a0624e292626414834618830c2),(168,p 0x366ad46cc4a0524e292626414834618830c2),(84,p 0x366ad46cc4a0524e292626414834618828c2),(1009,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step82293 : Forces 14 118 12 [3,1,0,0,11,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82294 : Forces 14 118 12 [3,1,0,0,0,8,10,9,11,6,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step82295 : Forces 14 118 12 [3,1,0,0,0,8,10,9,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step43035 : Forces 14 118 11 [3,1,0,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step82290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82291⟩, step82292⟩, step82293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82294⟩, True.intro⟩, step82295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43036 : Forces 14 118 11 [3,1,0,0,0,8,0,9,10,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step43037 : Forces 14 118 11 [3,1,0,0,0,8,0,9,0,6,10,5,2] [] Required := by
  refine priced 10002 [(213,p 0x1b35282a49cc44f2c518828c2),(213,p 0x1729282641cc3cd24418820c2),(851,p 0x1529282641cc3cd24418820c2),(212,p 0x1529282241cc34d24418818c2),(213,p 0x1529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22668 : Forces 14 118 10 [3,1,0,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step43031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43032⟩, step43033⟩, step43034⟩, True.intro⟩, step43035⟩, True.intro⟩, step43036⟩, True.intro⟩, step43037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22669 : Forces 14 118 10 [3,1,0,0,0,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 9998 [(86,p 0xd9ab50d5a4daa51cc4cf34618830c2),(259,p 0xd9ab50d5a4baa51cc44f34618828c2),(86,p 0xd9ab50d5a4aaa49cc44d2c518828c2),(345,p 0xd9ab50d5a4aaa49cc44d2c518820c2),(86,p 0xd9ab50d5a4aaa49cc3cd2c518820c2),(172,p 0xd9ab50d5a4aaa41cc3cd2c518820c2),(173,p 0xb5ac89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step22670 : Forces 14 118 10 [3,1,0,0,0,8,0,0,0,6,9,5,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12171 : Forces 14 118 9 [3,1,0,0,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step22663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22664⟩, step22665⟩, step22666⟩, True.intro⟩, step22667⟩, step22668⟩, step22669⟩, True.intro⟩, step22670⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
