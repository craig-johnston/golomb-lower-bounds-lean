import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10977 : Forces 14 118 9 [1,0,0,0,4,0,0,6,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38276 : Forces 14 118 11 [1,8,0,0,4,0,0,6,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step72495 : Forces 14 118 12 [1,8,10,0,4,0,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72496 : Forces 14 118 12 [1,8,10,11,4,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119557 : Forces 14 118 13 [1,8,10,0,4,11,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119558 : Forces 14 118 13 [1,8,10,12,4,11,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119559 : Forces 14 118 13 [1,8,10,0,4,11,12,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step119560 : Forces 14 118 13 [1,8,10,0,4,11,0,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step119561 : Forces 14 118 13 [1,8,10,0,4,11,0,6,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step72497 : Forces 14 118 12 [1,8,10,0,4,11,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119558⟩, True.intro⟩, True.intro⟩, step119559⟩, True.intro⟩, step119560⟩, True.intro⟩, step119561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119562 : Forces 14 118 13 [1,8,10,0,4,0,11,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119563 : Forces 14 118 13 [1,8,10,12,4,0,11,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step153648 : Forces 14 118 14 [1,8,10,0,4,12,11,6,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153649 : Forces 14 118 14 [1,8,10,13,4,12,11,6,0,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153650 : Forces 14 118 14 [1,8,10,0,4,12,11,6,13,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step153651 : Forces 14 118 14 [1,8,10,0,4,12,11,6,0,7,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step119564 : Forces 14 118 13 [1,8,10,0,4,12,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step153648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153650⟩, True.intro⟩, step153651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119565 : Forces 14 118 13 [1,8,10,0,4,0,11,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step119566 : Forces 14 118 13 [1,8,10,0,4,0,11,6,0,7,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72498 : Forces 14 118 12 [1,8,10,0,4,0,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119563⟩, True.intro⟩, step119564⟩, True.intro⟩, True.intro⟩, step119565⟩, True.intro⟩, step119566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72499 : Forces 14 118 12 [1,8,10,0,4,0,0,6,11,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step72500 : Forces 14 118 12 [1,8,10,0,4,0,0,6,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step38277 : Forces 14 118 11 [1,8,10,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72496⟩, True.intro⟩, step72497⟩, step72498⟩, True.intro⟩, step72499⟩, True.intro⟩, step72500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38278 : Forces 14 118 11 [1,8,0,10,4,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step72501 : Forces 14 118 12 [1,8,0,0,4,10,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step119567 : Forces 14 118 13 [1,8,11,0,4,10,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119568 : Forces 14 118 13 [1,8,11,12,4,10,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119569 : Forces 14 118 13 [1,8,11,0,4,10,12,6,0,7,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0x1b356a366a50292714930949488c41862083102),(334,p 0x6cd5a8a94940949c68a41842082102),(333,p 0x1b356a2a525025271a2906),(333,p 0x1b356a2a525025271a2106)] ?_
  decide +kernel

theorem step119570 : Forces 14 118 13 [1,8,11,0,4,10,0,6,12,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step119571 : Forces 14 118 13 [1,8,11,0,4,10,0,6,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step72502 : Forces 14 118 12 [1,8,11,0,4,10,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119568⟩, True.intro⟩, True.intro⟩, step119569⟩, True.intro⟩, step119570⟩, True.intro⟩, step119571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72503 : Forces 14 118 12 [1,8,0,11,4,10,0,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x366ad46cb4a0a92730839439c834518828c2),(185,p 0x366ad464a4a0990730839439c834518828c2),(185,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step72504 : Forces 14 118 12 [1,8,0,0,4,10,11,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72505 : Forces 14 118 12 [1,8,0,0,4,10,0,6,11,7,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step72506 : Forces 14 118 12 [1,8,0,0,4,10,0,6,0,7,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38279 : Forces 14 118 11 [1,8,0,0,4,10,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72502⟩, step72503⟩, True.intro⟩, True.intro⟩, step72504⟩, True.intro⟩, step72505⟩, True.intro⟩, step72506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72507 : Forces 14 118 12 [1,8,0,0,4,0,10,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step119572 : Forces 14 118 13 [1,8,11,0,4,0,10,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119573 : Forces 14 118 13 [1,8,11,12,4,0,10,6,0,7,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step119574 : Forces 14 118 13 [1,8,11,0,4,12,10,6,0,7,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step119575 : Forces 14 118 13 [1,8,11,0,4,0,10,6,12,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step119576 : Forces 14 118 13 [1,8,11,0,4,0,10,6,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step72508 : Forces 14 118 12 [1,8,11,0,4,0,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119573⟩, True.intro⟩, step119574⟩, True.intro⟩, True.intro⟩, step119575⟩, True.intro⟩, step119576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72509 : Forces 14 118 12 [1,8,0,11,4,0,10,6,0,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step72510 : Forces 14 118 12 [1,8,0,0,4,11,10,6,0,7,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(139,p 0xd9ab515292812938d2c418820c2),(972,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step72511 : Forces 14 118 12 [1,8,0,0,4,0,10,6,11,7,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48c5a0992628f34518828c2)] ?_
  decide +kernel

theorem step72512 : Forces 14 118 12 [1,8,0,0,4,0,10,6,0,7,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step38280 : Forces 14 118 11 [1,8,0,0,4,0,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72508⟩, step72509⟩, True.intro⟩, step72510⟩, True.intro⟩, True.intro⟩, step72511⟩, True.intro⟩, step72512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38281 : Forces 14 118 11 [1,8,0,0,4,0,0,6,10,7,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682a992628f34518828c2),(454,p 0x6cd5a86ad22d682a992628f34518828c2)] ?_
  decide +kernel

theorem step38282 : Forces 14 118 11 [1,8,0,0,4,0,0,6,0,7,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525282268c628b1c318818c2),(1,p 0x4a5244d18c51618c6)] ?_
  decide +kernel

theorem step20633 : Forces 14 118 10 [1,8,0,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step38276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38277⟩, step38278⟩, True.intro⟩, step38279⟩, step38280⟩, True.intro⟩, step38281⟩, True.intro⟩, step38282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10978 : Forces 14 118 9 [1,8,0,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20633
  decide +kernel

theorem step20634 : Forces 14 118 10 [1,0,8,0,4,0,0,6,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72513 : Forces 14 118 12 [1,9,8,0,4,0,0,6,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72514 : Forces 14 118 12 [1,9,8,11,4,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step119577 : Forces 14 118 13 [1,9,8,0,4,11,0,6,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step119578 : Forces 14 118 13 [1,9,8,12,4,11,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step119579 : Forces 14 118 13 [1,9,8,0,4,11,12,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step119580 : Forces 14 118 13 [1,9,8,0,4,11,0,6,12,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step119581 : Forces 14 118 13 [1,9,8,0,4,11,0,6,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step72515 : Forces 14 118 12 [1,9,8,0,4,11,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119578⟩, True.intro⟩, True.intro⟩, step119579⟩, True.intro⟩, step119580⟩, True.intro⟩, step119581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72516 : Forces 14 118 12 [1,9,8,0,4,0,11,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step72517 : Forces 14 118 12 [1,9,8,0,4,0,0,6,11,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step72518 : Forces 14 118 12 [1,9,8,0,4,0,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step38283 : Forces 14 118 11 [1,9,8,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72514⟩, True.intro⟩, step72515⟩, step72516⟩, True.intro⟩, step72517⟩, True.intro⟩, step72518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20635 : Forces 14 118 10 [1,9,8,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38283
  decide +kernel

theorem step20636 : Forces 14 118 10 [1,0,8,9,4,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20637 : Forces 14 118 10 [1,0,8,0,4,9,0,6,0,7,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20638 : Forces 14 118 10 [1,0,8,0,4,0,9,6,0,7,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20639 : Forces 14 118 10 [1,0,8,0,4,0,0,6,9,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20640 : Forces 14 118 10 [1,0,8,0,4,0,0,6,0,7,9,3,2] [] Required := by
  refine priced 9999 [(784,p 0x1b2d282a990628f1883162882),(196,p 0x1325282278c628b14830e1882),(393,p 0x4c94a089e318a10840e1882),(196,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step10979 : Forces 14 118 9 [1,0,8,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20635⟩, True.intro⟩, step20636⟩, True.intro⟩, step20637⟩, step20638⟩, True.intro⟩, step20639⟩, True.intro⟩, step20640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10980 : Forces 14 118 9 [1,0,0,8,4,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d282a99062883106962882),(2,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51929282689062873106962882)] ?_
  decide +kernel

theorem step10981 : Forces 14 118 9 [1,0,0,0,4,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step10982 : Forces 14 118 9 [1,0,0,0,4,0,8,6,0,7,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step10983 : Forces 14 118 9 [1,0,0,0,4,0,0,6,8,7,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a45ad055320c51e6962882),(217,p 0x6ad644f18c51238e1882)] ?_
  decide +kernel

theorem step10984 : Forces 14 118 9 [1,0,0,0,4,0,0,6,0,7,8,3,2] [] Required := by
  refine priced 10004 [(197,p 0x366a5055320c5226962882),(618,p 0x365a5055120c51e6962882),(84,p 0x264a504511cc51a38e1882),(505,p 0x264a5044f18c51238e1882),(85,p 0x4a5244f18c51238a1082)] ?_
  decide +kernel

theorem step4671 : Forces 14 118 8 [1,0,0,0,4,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10978⟩, step10979⟩, step10980⟩, True.intro⟩, step10981⟩, step10982⟩, True.intro⟩, step10983⟩, True.intro⟩, step10984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4672 : Forces 14 118 8 [1,0,0,0,4,0,0,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(459,p 0xdb66a5055324c5226962882),(204,p 0xdaa4a504d11cc51a58e1882),(204,p 0xda64a5044f18c51658e1882),(868,p 0xba64a5044d18c51638e1882),(153,p 0xaa64a5044d18c51638e1882),(306,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

theorem step4673 : Forces 14 118 8 [1,0,0,0,4,0,0,0,6,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755320c51e6962882),(2,p 0x36d94a4954d11cc51a4922082),(2,p 0xd94a51344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
