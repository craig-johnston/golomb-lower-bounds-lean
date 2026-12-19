import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7983 : Forces 14 118 9 [1,3,0,0,6,0,0,7,0,5,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9ab51b2d282a990628f34518828c2),(2,p 0x36d9ab51529282688e628d24418820c2),(2,p 0xd9ab59325282278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7984 : Forces 14 118 9 [1,3,8,0,6,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 9999 [(242,p 0x1b6cd5a8d9694154c831468a41852082902),(338,p 0x1b6cd5a8b9694154c831468a41852082902),(96,p 0x1b6cd5a8b96941344831468a41852082902),(338,p 0x1b6cd5a8b94941344831468a41852082902),(145,p 0x1b6cd5a8b94941344831458a41842082102),(725,p 0xd96b5894a479a318a)] ?_
  decide +kernel

theorem step7985 : Forces 14 118 9 [1,3,0,8,6,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 50 [(1,p 0x1b6cd5a8d9694154c8314418834518828c2),(3,p 0x1b6cd5a8d9694154c8314398834518828c2),(1,p 0x1b6cd5a8b949413448314398834518828c2)] ?_
  decide +kernel

theorem step16452 : Forces 14 118 10 [1,3,0,0,6,8,0,7,0,5,0,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5a8d96941524e610728f34518828c2),(2,p 0x1b6cd5a8a94941320e60e728d24418820c2),(2,p 0x366ad64c94a088e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16453 : Forces 14 118 10 [1,3,9,0,6,8,0,7,0,5,0,0,2] [] Required := by
  refine priced 9999 [(127,p 0xdb66ad46cd4a0b94730939478c41862083102),(379,p 0xdb66ad46cc4a0a94730939478c41862083102),(380,p 0xdb66ad45cb4a0990730839468a41852082902),(1139,p 0x6cb5ac39ce)] ?_
  decide +kernel

theorem step16454 : Forces 14 118 10 [1,3,0,9,6,8,0,7,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0xdb66ad46cb4a0a92730839439c834518828c2),(1,p 0x6db356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step16455 : Forces 14 118 10 [1,3,0,0,6,8,9,7,0,5,0,0,2] [] Required := by
  refine priced 10006 [(261,p 0xdb66ad46cd4a05a4e2d261492913c718838c2),(814,p 0x36d9ab515292812938d24418820c2),(228,p 0x36d9ab515292812938b24318818c2),(98,p 0x6cb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step16456 : Forces 14 118 10 [1,3,0,0,6,8,0,7,9,5,0,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step16457 : Forces 14 118 10 [1,3,0,0,6,8,0,7,0,5,9,0,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step30419 : Forces 14 118 11 [1,3,0,0,6,8,0,7,0,5,0,9,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step30420 : Forces 14 118 11 [1,3,10,0,6,8,0,7,0,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step30421 : Forces 14 118 11 [1,3,0,10,6,8,0,7,0,5,0,9,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a92730939441c834618830c2),(370,p 0x366ad45ca4a0990730839439c82c518828c2),(370,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step30422 : Forces 14 118 11 [1,3,0,0,6,8,10,7,0,5,0,9,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cd4a05a4e29261492913c618830c2),(901,p 0xd9ab515292812938d24418820c2),(180,p 0xd9ab515292812938b24318818c2),(361,p 0x18c6)] ?_
  decide +kernel

theorem step30423 : Forces 14 118 11 [1,3,0,0,6,8,0,7,10,5,0,9,2] [] Required := by
  refine priced 10004 [(690,p 0x366ad4356918b41528e612728f34618830c2),(115,p 0x1b356a1ab49320e60e728d24418820c2),(344,p 0x6cb5a878e73091c318818c2)] ?_
  decide +kernel

theorem step30424 : Forces 14 118 11 [1,3,0,0,6,8,0,7,0,5,10,9,2] [] Required := by
  refine priced 9998 [(161,p 0xd9a941728e612729134618830c2),(968,p 0xb94941120e60e728d24418820c2),(323,p 0xa94941120e60e728d24318818c2),(322,p 0x54a4a0890730b1c318818c2)] ?_
  decide +kernel

theorem step16458 : Forces 14 118 10 [1,3,0,0,6,8,0,7,0,5,0,9,2] [] Required := by
  refine splitGap ?_ step30419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30420⟩, step30421⟩, True.intro⟩, True.intro⟩, step30422⟩, True.intro⟩, step30423⟩, True.intro⟩, step30424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7986 : Forces 14 118 9 [1,3,0,0,6,8,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step16452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16453⟩, step16454⟩, True.intro⟩, True.intro⟩, step16455⟩, True.intro⟩, step16456⟩, True.intro⟩, step16457⟩, step16458⟩, True.intro⟩
  decide +kernel

theorem step7987 : Forces 14 118 9 [1,3,0,0,6,0,8,7,0,5,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step7988 : Forces 14 118 9 [1,3,0,0,6,0,0,7,8,5,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x1b6cd5a86ad22d682a990628f34518828c2),(217,p 0x1b356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step7989 : Forces 14 118 9 [1,3,0,0,6,0,0,7,0,5,8,0,2] [] Required := by
  refine priced 10001 [(150,p 0x1b358b1ac51b35282ea92629134618830c2),(226,p 0x1b358b1ac51b2d282a890628d2c518828c2),(677,p 0x1b358b1ac517292826890628d2c418820c2),(75,p 0x1b358b1ac517292822890628d2c418820c2),(301,p 0x1b358b1ac51525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step16459 : Forces 14 118 10 [1,3,0,0,6,0,0,7,0,5,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step16460 : Forces 14 118 10 [1,3,9,0,6,0,0,7,0,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b96941544831468a41852082902),(1,p 0x5ad625291e318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step16461 : Forces 14 118 10 [1,3,0,9,6,0,0,7,0,5,0,8,2] [] Required := by
  refine priced 10003 [(256,p 0x6cd5a8d9694154c8314418834518828c2),(513,p 0x6cd5a8d9694154c8314398834518828c2),(257,p 0x6cd5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step56241 : Forces 14 118 12 [1,3,0,0,6,9,0,7,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step56242 : Forces 14 118 12 [1,3,11,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step56243 : Forces 14 118 12 [1,3,0,11,6,9,0,7,0,5,0,8,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46cd4a0a92730939441c834618830c2),(185,p 0x366ad45ca4a0990730839439c82c518828c2),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step96691 : Forces 14 118 13 [1,3,0,0,6,9,11,7,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96692 : Forces 14 118 13 [1,3,12,0,6,9,11,7,0,5,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step96693 : Forces 14 118 13 [1,3,0,12,6,9,11,7,0,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step96694 : Forces 14 118 13 [1,3,0,0,6,9,11,7,12,5,0,8,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step96695 : Forces 14 118 13 [1,3,0,0,6,9,11,7,0,5,12,8,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step56244 : Forces 14 118 12 [1,3,0,0,6,9,11,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96692⟩, step96693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96694⟩, True.intro⟩, step96695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56245 : Forces 14 118 12 [1,3,0,0,6,9,0,7,11,5,0,8,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step96696 : Forces 14 118 13 [1,3,0,0,6,9,0,7,0,5,11,8,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96697 : Forces 14 118 13 [1,3,12,0,6,9,0,7,0,5,11,8,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step96698 : Forces 14 118 13 [1,3,0,12,6,9,0,7,0,5,11,8,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd4a0a92730939441c834618830c2),(555,p 0x2a525044839841ca24418820c2)] ?_
  decide +kernel

theorem step96699 : Forces 14 118 13 [1,3,0,0,6,9,12,7,0,5,11,8,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step96700 : Forces 14 118 13 [1,3,0,0,6,9,0,7,12,5,11,8,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step56246 : Forces 14 118 12 [1,3,0,0,6,9,0,7,0,5,11,8,2] [] Required := by
  refine splitGap ?_ step96696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96697⟩, step96698⟩, True.intro⟩, True.intro⟩, step96699⟩, True.intro⟩, step96700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30425 : Forces 14 118 11 [1,3,0,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56242⟩, step56243⟩, True.intro⟩, True.intro⟩, step56244⟩, True.intro⟩, step56245⟩, True.intro⟩, step56246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16462 : Forces 14 118 10 [1,3,0,0,6,9,0,7,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30425
  decide +kernel

theorem step56247 : Forces 14 118 12 [1,3,0,0,6,0,9,7,0,5,0,8,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step96701 : Forces 14 118 13 [1,3,11,0,6,0,9,7,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96702 : Forces 14 118 13 [1,3,11,12,6,0,9,7,0,5,0,8,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad46cb4a0524e4c83144188),(445,p 0x366ad45ca4a0524e4c83143988),(222,p 0x366ad45ca4a0524e4483143188)] ?_
  decide +kernel

theorem step138353 : Forces 14 118 14 [1,3,11,0,6,12,9,7,0,5,0,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138354 : Forces 14 118 14 [1,3,11,13,6,12,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step138355 : Forces 14 118 14 [1,3,11,0,6,12,9,7,13,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138356 : Forces 14 118 14 [1,3,11,0,6,12,9,7,0,5,13,8,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step96703 : Forces 14 118 13 [1,3,11,0,6,12,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step138353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138355⟩, True.intro⟩, step138356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96704 : Forces 14 118 13 [1,3,11,0,6,0,9,7,12,5,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xd9ab50d5a45ad04c831468a41852082902),(741,p 0x6cd5a85ad24c831468a41852082902),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step96705 : Forces 14 118 13 [1,3,11,0,6,0,9,7,0,5,12,8,2] [] Required := by
  refine priced 10001 [(833,p 0x5cb4a0524e44831468a41852082902),(834,p 0xa9494111cc5162106)] ?_
  decide +kernel

theorem step56248 : Forces 14 118 12 [1,3,11,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96702⟩, True.intro⟩, step96703⟩, True.intro⟩, True.intro⟩, step96704⟩, True.intro⟩, step96705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56249 : Forces 14 118 12 [1,3,0,11,6,0,9,7,0,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step96706 : Forces 14 118 13 [1,3,0,0,6,11,9,7,0,5,0,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96707 : Forces 14 118 13 [1,3,12,0,6,11,9,7,0,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step96708 : Forces 14 118 13 [1,3,0,12,6,11,9,7,0,5,0,8,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96709 : Forces 14 118 13 [1,3,0,0,6,11,9,7,12,5,0,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96710 : Forces 14 118 13 [1,3,0,0,6,11,9,7,0,5,12,8,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step56250 : Forces 14 118 12 [1,3,0,0,6,11,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step96706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96707⟩, step96708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96709⟩, True.intro⟩, step96710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56251 : Forces 14 118 12 [1,3,0,0,6,0,9,7,11,5,0,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56252 : Forces 14 118 12 [1,3,0,0,6,0,9,7,0,5,11,8,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30426 : Forces 14 118 11 [1,3,0,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step56247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56248⟩, step56249⟩, True.intro⟩, step56250⟩, True.intro⟩, True.intro⟩, step56251⟩, True.intro⟩, step56252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16463 : Forces 14 118 10 [1,3,0,0,6,0,9,7,0,5,0,8,2] [] Required := by
  refine advance 11 13 ?_ step30426
  decide +kernel

theorem step16464 : Forces 14 118 10 [1,3,0,0,6,0,0,7,9,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682ea92628f34618830c2),(1,p 0x6cd5a86ad235682aa90628d34518828c2),(1,p 0x88c63091c318818c2)] ?_
  decide +kernel

theorem step16465 : Forces 14 118 10 [1,3,0,0,6,0,0,7,0,5,9,8,2] [] Required := by
  refine priced 33 [(1,p 0x1b2d282a890628f2c518828c2),(1,p 0x1b2d282a890628d2c518828c2),(2,p 0x17292822890628d24418820c2),(1,p 0x1525282288c628b1c318818c2)] ?_
  decide +kernel

theorem step7990 : Forces 14 118 9 [1,3,0,0,6,0,0,7,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step16459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16460⟩, step16461⟩, True.intro⟩, step16462⟩, step16463⟩, True.intro⟩, step16464⟩, True.intro⟩, step16465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3368 : Forces 14 118 8 [1,3,0,0,6,0,0,7,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7984⟩, step7985⟩, True.intro⟩, step7986⟩, step7987⟩, True.intro⟩, step7988⟩, True.intro⟩, step7989⟩, step7990⟩, True.intro⟩
  decide +kernel

theorem step3369 : Forces 14 118 8 [1,3,0,0,6,0,0,0,7,5,0,0,2] [] Required := by
  refine priced 10001 [(46,p 0x36d9ab50d5a4daaa94628f34618830c2),(69,p 0x36d9ab50d5a4baa992628f34518828c2),(711,p 0x36d9ab50d5a4baa990628f34518828c2),(68,p 0x36d9ab50d5a4baa990628d2c518828c2),(104,p 0x36d9ab50b5a4aa678e628b1c318818c2),(241,p 0x1b2d6b2279a318a1c318818c2),(160,p 0xc63039ce)] ?_
  decide +kernel

theorem step3370 : Forces 14 118 8 [1,3,0,0,6,0,0,0,0,5,7,0,2] [] Required := by
  refine priced 10002 [(420,p 0x366b16358a36baa990628f34518828c2),(279,p 0x366b16358a36baa890628f2c518828c2),(70,p 0x366b16358a2eba2890628d2c518828c2),(140,p 0x366b16358a2eaa2890628d2c418820c2),(490,p 0x366b16358a2a9a278e628b1c318818c2),(70,p 0x1b318b2279a318a1c318818c2)] ?_
  decide +kernel

end Pure14L118
