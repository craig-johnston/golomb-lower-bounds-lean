import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5581 : Forces 14 118 9 [1,2,0,0,6,0,0,0,0,7,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step5582 : Forces 14 118 9 [1,2,8,0,6,0,0,0,0,7,0,5,4] [] Required := by
  refine priced 10003 [(67,p 0xd9ab51b6554c831478c41852082902),(576,p 0xd9ab51b5d54c831478c41852082902),(67,p 0xd9ab51b5d544731468a41852082902),(199,p 0xd9ab51b55144731468a41852082902),(67,p 0xd9ab51b55144731458a41852082902),(110,p 0x6cb5a8aa679a318a),(1420,p 0x89e318c)] ?_
  decide +kernel

theorem step5583 : Forces 14 118 9 [1,2,0,8,6,0,0,0,0,7,0,5,4] [] Required := by
  refine priced 84 [(1,p 0xd9ab51b5d54c8314418834618828c2),(6,p 0xd9ab51b5d54c8314398834518828c2),(1,p 0xd9ab5174d3448314398834518828c2),(1,p 0xd5ac9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step22807 : Forces 14 118 11 [1,2,0,0,6,8,0,0,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step22808 : Forces 14 118 11 [1,2,10,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8baa990730839468a41852082902),(2,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step22809 : Forces 14 118 11 [1,2,0,10,6,8,0,0,0,7,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6a94730939441c834618830c2),(161,p 0x6cd5a8daea94730839441c834618830c2),(161,p 0x6cd5a8daea92730839439c834618830c2),(645,p 0x366ad45d54c839839ca24418820c2),(162,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step43236 : Forces 14 118 12 [1,2,0,0,6,8,10,0,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43237 : Forces 14 118 12 [1,2,11,0,6,8,10,0,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step43238 : Forces 14 118 12 [1,2,0,11,6,8,10,0,0,7,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step82473 : Forces 14 118 13 [1,2,0,0,6,8,10,11,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82474 : Forces 14 118 13 [1,2,12,0,6,8,10,11,0,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step82475 : Forces 14 118 13 [1,2,0,12,6,8,10,11,0,7,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step82476 : Forces 14 118 13 [1,2,0,0,6,8,10,11,12,7,0,5,4] [] Required := by
  refine priced 10004 [(179,p 0x366ad4356918b4113c718830c2),(178,p 0x366ad4356918b41134618830c2),(179,p 0x366ad4356916b41134618830c2),(1071,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step82477 : Forces 14 118 13 [1,2,0,0,6,8,10,11,0,7,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43239 : Forces 14 118 12 [1,2,0,0,6,8,10,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82474⟩, step82475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82476⟩, True.intro⟩, step82477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43240 : Forces 14 118 12 [1,2,0,0,6,8,10,0,11,7,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step43241 : Forces 14 118 12 [1,2,0,0,6,8,10,0,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step22810 : Forces 14 118 11 [1,2,0,0,6,8,10,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43237⟩, step43238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43239⟩, step43240⟩, True.intro⟩, step43241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43242 : Forces 14 118 12 [1,2,0,0,6,8,0,10,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43243 : Forces 14 118 12 [1,2,11,0,6,8,0,10,0,7,0,5,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step43244 : Forces 14 118 12 [1,2,0,11,6,8,0,10,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82478 : Forces 14 118 13 [1,2,0,0,6,8,11,10,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82479 : Forces 14 118 13 [1,2,12,0,6,8,11,10,0,7,0,5,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step82480 : Forces 14 118 13 [1,2,0,12,6,8,11,10,0,7,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step82481 : Forces 14 118 13 [1,2,0,0,6,8,11,10,12,7,0,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step82482 : Forces 14 118 13 [1,2,0,0,6,8,11,10,0,7,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43245 : Forces 14 118 12 [1,2,0,0,6,8,11,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82479⟩, step82480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82481⟩, True.intro⟩, step82482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43246 : Forces 14 118 12 [1,2,0,0,6,8,0,10,11,7,0,5,4] [] Required := by
  refine priced 10000 [(147,p 0x366ad435691ab41528e612728f34618830c2),(588,p 0x366ad4356916b41524e612728f34618828c2),(294,p 0xd96b5111ce60e728b1c318818c2),(147,p 0x6cb5a878e730b1c318818c2),(148,p 0x6cb5a878e73091c318818c2)] ?_
  decide +kernel

theorem step43247 : Forces 14 118 12 [1,2,0,0,6,8,0,10,0,7,11,5,4] [] Required := by
  refine priced 9999 [(476,p 0xd98941524e612729134618830c2),(238,p 0xa94941120e610728d24418820c2),(953,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step22811 : Forces 14 118 11 [1,2,0,0,6,8,0,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43243⟩, step43244⟩, True.intro⟩, True.intro⟩, step43245⟩, True.intro⟩, step43246⟩, True.intro⟩, step43247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22812 : Forces 14 118 11 [1,2,0,0,6,8,0,0,10,7,0,5,4] [] Required := by
  refine priced 10003 [(741,p 0x6cd5a86ad265528e612728f34618830c2),(370,p 0x1b316a2278e73091c318818c2)] ?_
  decide +kernel

theorem step22813 : Forces 14 118 11 [1,2,0,0,6,8,0,0,0,7,10,5,4] [] Required := by
  refine priced 10000 [(500,p 0x1b5d524e610728f34518828c2),(167,p 0x1b55320e610728f2c518828c2),(166,p 0x1955320e60e728d2c518828c2),(667,p 0x154d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step12408 : Forces 14 118 10 [1,2,0,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step22807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22808⟩, step22809⟩, True.intro⟩, True.intro⟩, step22810⟩, step22811⟩, step22812⟩, True.intro⟩, step22813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5584 : Forces 14 118 9 [1,2,0,0,6,8,0,0,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12408
  decide +kernel

theorem step22814 : Forces 14 118 11 [1,2,0,0,6,0,8,0,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22815 : Forces 14 118 11 [1,2,10,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8baa4a0e44831468a41852082902),(2,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step22816 : Forces 14 118 11 [1,2,0,10,6,0,8,0,0,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step43248 : Forces 14 118 12 [1,2,0,0,6,10,8,0,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43249 : Forces 14 118 12 [1,2,11,0,6,10,8,0,0,7,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x366ad46d5290710830841478a41852082902),(527,p 0x366ad45d5290710830841468a41852082902),(1579,p 0x2d6b264210)] ?_
  decide +kernel

theorem step43250 : Forces 14 118 12 [1,2,0,11,6,10,8,0,0,7,0,5,4] [] Required := by
  refine priced 9999 [(377,p 0x366ad46d5290712830841442082c518828c2),(566,p 0x1b356a36a948388418420a2c518828c2),(189,p 0x1b356a2ea928388418420a2c518820c2),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step82483 : Forces 14 118 13 [1,2,0,0,6,10,8,11,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130746 : Forces 14 118 14 [1,2,12,0,6,10,8,11,0,7,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130747 : Forces 14 118 14 [1,2,12,13,6,10,8,11,0,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step130748 : Forces 14 118 14 [1,2,12,0,6,10,8,11,13,7,0,5,4] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step130749 : Forces 14 118 14 [1,2,12,0,6,10,8,11,0,7,13,5,4] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step82484 : Forces 14 118 13 [1,2,12,0,6,10,8,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step130746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130748⟩, True.intro⟩, step130749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82485 : Forces 14 118 13 [1,2,0,12,6,10,8,11,0,7,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step82486 : Forces 14 118 13 [1,2,0,0,6,10,8,11,12,7,0,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step82487 : Forces 14 118 13 [1,2,0,0,6,10,8,11,0,7,12,5,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step43251 : Forces 14 118 12 [1,2,0,0,6,10,8,11,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82484⟩, step82485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82486⟩, True.intro⟩, step82487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43252 : Forces 14 118 12 [1,2,0,0,6,10,8,0,11,7,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step43253 : Forces 14 118 12 [1,2,0,0,6,10,8,0,0,7,11,5,4] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22817 : Forces 14 118 11 [1,2,0,0,6,10,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43249⟩, step43250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43251⟩, step43252⟩, True.intro⟩, step43253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43254 : Forces 14 118 12 [1,2,0,0,6,0,8,10,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43255 : Forces 14 118 12 [1,2,11,0,6,0,8,10,0,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x5ad625291a318a)] ?_
  decide +kernel

theorem step43256 : Forces 14 118 12 [1,2,0,11,6,0,8,10,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step82488 : Forces 14 118 13 [1,2,0,0,6,11,8,10,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130750 : Forces 14 118 14 [1,2,12,0,6,11,8,10,0,7,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130751 : Forces 14 118 14 [1,2,12,13,6,11,8,10,0,7,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step130752 : Forces 14 118 14 [1,2,12,0,6,11,8,10,13,7,0,5,4] [] Required := by
  refine priced 10000 [(1071,p 0xd9ab50c5a468a41852082902),(358,p 0x6cb5a82108)] ?_
  decide +kernel

theorem step130753 : Forces 14 118 14 [1,2,12,0,6,11,8,10,0,7,13,5,4] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step82489 : Forces 14 118 13 [1,2,12,0,6,11,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step130750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130752⟩, True.intro⟩, step130753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82490 : Forces 14 118 13 [1,2,0,12,6,11,8,10,0,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step82491 : Forces 14 118 13 [1,2,0,0,6,11,8,10,12,7,0,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step82492 : Forces 14 118 13 [1,2,0,0,6,11,8,10,0,7,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43257 : Forces 14 118 12 [1,2,0,0,6,11,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82489⟩, step82490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82491⟩, True.intro⟩, step82492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43258 : Forces 14 118 12 [1,2,0,0,6,0,8,10,11,7,0,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step43259 : Forces 14 118 12 [1,2,0,0,6,0,8,10,0,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step22818 : Forces 14 118 11 [1,2,0,0,6,0,8,10,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43255⟩, step43256⟩, True.intro⟩, step43257⟩, True.intro⟩, True.intro⟩, step43258⟩, True.intro⟩, step43259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22819 : Forces 14 118 11 [1,2,0,0,6,0,8,0,10,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step22820 : Forces 14 118 11 [1,2,0,0,6,0,8,0,0,7,10,5,4] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12409 : Forces 14 118 10 [1,2,0,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step22814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22815⟩, step22816⟩, True.intro⟩, step22817⟩, True.intro⟩, step22818⟩, step22819⟩, True.intro⟩, step22820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5585 : Forces 14 118 9 [1,2,0,0,6,0,8,0,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12409
  decide +kernel

theorem step22821 : Forces 14 118 11 [1,2,0,0,6,0,0,8,0,7,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step22822 : Forces 14 118 11 [1,2,10,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b94941344831468a41852082902),(2,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step22823 : Forces 14 118 11 [1,2,0,10,6,0,0,8,0,7,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a9415548314418834618830c2),(357,p 0x6cd5a8d9694154c831439882c518828c2),(178,p 0x6cd5a8a94941344731431882c518820c2),(536,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step43260 : Forces 14 118 12 [1,2,0,0,6,10,0,8,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43261 : Forces 14 118 12 [1,2,11,0,6,10,0,8,0,7,0,5,4] [] Required := by
  refine priced 10002 [(455,p 0x366ad46cb4a0a92730839478c41862083102),(454,p 0x366ad45ca4a0990730839468a41852082902),(2273,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step43262 : Forces 14 118 12 [1,2,0,11,6,10,0,8,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82493 : Forces 14 118 13 [1,2,0,0,6,10,11,8,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130754 : Forces 14 118 14 [1,2,12,0,6,10,11,8,0,7,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130755 : Forces 14 118 14 [1,2,12,13,6,10,11,8,0,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step130756 : Forces 14 118 14 [1,2,12,0,6,10,11,8,13,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step130757 : Forces 14 118 14 [1,2,12,0,6,10,11,8,0,7,13,5,4] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step82494 : Forces 14 118 13 [1,2,12,0,6,10,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step130754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130756⟩, True.intro⟩, step130757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82495 : Forces 14 118 13 [1,2,0,12,6,10,11,8,0,7,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step82496 : Forces 14 118 13 [1,2,0,0,6,10,11,8,12,7,0,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step82497 : Forces 14 118 13 [1,2,0,0,6,10,11,8,0,7,12,5,4] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step43263 : Forces 14 118 12 [1,2,0,0,6,10,11,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82494⟩, step82495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82496⟩, True.intro⟩, step82497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43264 : Forces 14 118 12 [1,2,0,0,6,10,0,8,11,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab49524e610728d2c518828c2)] ?_
  decide +kernel

theorem step43265 : Forces 14 118 12 [1,2,0,0,6,10,0,8,0,7,11,5,4] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step22824 : Forces 14 118 11 [1,2,0,0,6,10,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43261⟩, step43262⟩, True.intro⟩, True.intro⟩, step43263⟩, True.intro⟩, step43264⟩, True.intro⟩, step43265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43266 : Forces 14 118 12 [1,2,0,0,6,0,10,8,0,7,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43267 : Forces 14 118 12 [1,2,11,0,6,0,10,8,0,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x5ad625291a318a)] ?_
  decide +kernel

theorem step43268 : Forces 14 118 12 [1,2,0,11,6,0,10,8,0,7,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step82498 : Forces 14 118 13 [1,2,0,0,6,11,10,8,0,7,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130758 : Forces 14 118 14 [1,2,12,0,6,11,10,8,0,7,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130759 : Forces 14 118 14 [1,2,12,13,6,11,10,8,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step130760 : Forces 14 118 14 [1,2,12,0,6,11,10,8,13,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step130761 : Forces 14 118 14 [1,2,12,0,6,11,10,8,0,7,13,5,4] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step82499 : Forces 14 118 13 [1,2,12,0,6,11,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step130758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130760⟩, True.intro⟩, step130761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82500 : Forces 14 118 13 [1,2,0,12,6,11,10,8,0,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step82501 : Forces 14 118 13 [1,2,0,0,6,11,10,8,12,7,0,5,4] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step82502 : Forces 14 118 13 [1,2,0,0,6,11,10,8,0,7,12,5,4] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step43269 : Forces 14 118 12 [1,2,0,0,6,11,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step82498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82499⟩, step82500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82501⟩, True.intro⟩, step82502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43270 : Forces 14 118 12 [1,2,0,0,6,0,10,8,11,7,0,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step43271 : Forces 14 118 12 [1,2,0,0,6,0,10,8,0,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step22825 : Forces 14 118 11 [1,2,0,0,6,0,10,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step43266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43267⟩, step43268⟩, True.intro⟩, step43269⟩, True.intro⟩, True.intro⟩, step43270⟩, True.intro⟩, step43271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22826 : Forces 14 118 11 [1,2,0,0,6,0,0,8,10,7,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682aa92628f34618828c2),(454,p 0x6cd5a86ad22d682aa90628d2c518828c2)] ?_
  decide +kernel

theorem step22827 : Forces 14 118 11 [1,2,0,0,6,0,0,8,0,7,10,5,4] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12410 : Forces 14 118 10 [1,2,0,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step22821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22822⟩, step22823⟩, True.intro⟩, step22824⟩, step22825⟩, True.intro⟩, step22826⟩, True.intro⟩, step22827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5586 : Forces 14 118 9 [1,2,0,0,6,0,0,8,0,7,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12410
  decide +kernel

theorem step5587 : Forces 14 118 9 [1,2,0,0,6,0,0,0,8,7,0,5,4] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa990628f34518828c2),(217,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step5588 : Forces 14 118 9 [1,2,0,0,6,0,0,0,0,7,8,5,4] [] Required := by
  refine priced 9999 [(192,p 0x36baa990628f34518828c2),(577,p 0x36ba6890628f2c518820c2),(385,p 0x2aaa688e628d24418820c2),(384,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step2402 : Forces 14 118 8 [1,2,0,0,6,0,0,0,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step5581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5582⟩, step5583⟩, True.intro⟩, step5584⟩, step5585⟩, step5586⟩, step5587⟩, True.intro⟩, step5588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2403 : Forces 14 118 8 [1,2,0,0,6,0,0,0,0,0,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0xdb6ba6990628f2c518828c2),(834,p 0xba69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2404 : Forces 14 118 8 [1,2,0,0,0,6,0,0,0,0,0,5,4] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f34518828c2),(2,p 0x36daaaa641cc3cd24418820c2),(2,p 0x36aa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2405 : Forces 14 118 8 [1,2,7,0,0,6,0,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step5589 : Forces 14 118 9 [1,2,0,7,0,6,0,0,0,0,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step5590 : Forces 14 118 9 [1,2,8,7,0,6,0,0,0,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0xdb6daea9273111ca40c51852882942),(2,p 0x1b6d555320e61e3148),(2,p 0x6d54d3447398314a)] ?_
  decide +kernel

theorem step5591 : Forces 14 118 9 [1,2,0,7,8,6,0,0,0,0,0,5,4] [] Required := by
  refine priced 10003 [(267,p 0xdb6db6a94730939441c834618830c2),(400,p 0xdb6daea92730939439c834618830c2),(266,p 0x6db55344839839ca1c318818c2),(400,p 0x36aa689e39cc1c318818c2),(134,p 0xa5284210)] ?_
  decide +kernel

theorem step5592 : Forces 14 118 9 [1,2,0,7,0,6,8,0,0,0,0,5,4] [] Required := by
  refine priced 10002 [(476,p 0xdb6daa520e25062239482c518828c2),(476,p 0xdb6baa4a0e25061e394824418820c2),(477,p 0xdb2aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22828 : Forces 14 118 11 [1,2,0,7,0,6,0,8,0,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step22829 : Forces 14 118 11 [1,2,10,7,0,6,0,8,0,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a9273111ca40c51852882942),(2,p 0xdb6a94941320e61e3148),(2,p 0x36aa64a50447398314a)] ?_
  decide +kernel

theorem step22830 : Forces 14 118 11 [1,2,0,7,10,6,0,8,0,0,0,5,4] [] Required := by
  refine priced 40 [(2,p 0x6db6cb4a0a92730839441c834618828c2),(1,p 0x6db6cb4a0a92730839439c82c518828c2),(1,p 0x6db5ca4a0990730739439c82c518828c2),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step22831 : Forces 14 118 11 [1,2,0,7,0,6,10,8,0,0,0,5,4] [] Required := by
  refine priced 10003 [(139,p 0x6db6cd4a05a4e292626494834618830c2),(417,p 0x6db5ca4a04a4e252622394824418820c2),(694,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step22832 : Forces 14 118 11 [1,2,0,7,0,6,0,8,10,0,0,5,4] [] Required := by
  refine priced 10004 [(303,p 0x6db35491aa41528e626414834618830c2),(152,p 0x6db354918a41524e622414834618830c2),(303,p 0x6db2d4914a41324e61e314824418820c2),(454,p 0x36c94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step22833 : Forces 14 118 11 [1,2,0,7,0,6,0,8,0,10,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a941528e622414834618830c2),(357,p 0x6cd5a8d96941524e62239482c518828c2),(178,p 0x6cd5a8a94941320e61e31482c518820c2),(536,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step43272 : Forces 14 118 12 [1,2,0,7,0,6,0,8,0,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step43273 : Forces 14 118 12 [1,2,11,7,0,6,0,8,0,0,10,5,4] [] Required := by
  refine priced 40 [(1,p 0x1b6cd4a0992731118a40c51862883142),(4,p 0x36a9294111ce61a2948),(4,p 0xaa64a50447398314a),(4,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step43274 : Forces 14 118 12 [1,2,0,7,11,6,0,8,0,0,10,5,4] [] Required := by
  refine priced 9996 [(444,p 0x1b6cd4a0a92730939441c834618830c2),(667,p 0xdaa52504c839839ca24418820c2),(222,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step43275 : Forces 14 118 12 [1,2,0,7,0,6,11,8,0,0,10,5,4] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step43276 : Forces 14 118 12 [1,2,0,7,0,6,0,8,11,0,10,5,4] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step43277 : Forces 14 118 12 [1,2,0,7,0,6,0,8,0,11,10,5,4] [] Required := by
  refine priced 9996 [(180,p 0xd9a941728e626414834618830c2),(90,p 0xd9a941524e622414834618830c2),(45,p 0xd9a941524e622394834618830c2),(90,p 0xd96941524e622394834618830c2),(856,p 0xa94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step22834 : Forces 14 118 11 [1,2,0,7,0,6,0,8,0,0,10,5,4] [] Required := by
  refine splitGap ?_ step43272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43273⟩, True.intro⟩, step43274⟩, True.intro⟩, step43275⟩, True.intro⟩, step43276⟩, step43277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12411 : Forces 14 118 10 [1,2,0,7,0,6,0,8,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step22828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22829⟩, True.intro⟩, step22830⟩, True.intro⟩, step22831⟩, True.intro⟩, step22832⟩, step22833⟩, step22834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5593 : Forces 14 118 9 [1,2,0,7,0,6,0,8,0,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12411
  decide +kernel

theorem step22835 : Forces 14 118 11 [1,2,0,7,0,6,0,0,8,0,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step22836 : Forces 14 118 11 [1,2,10,7,0,6,0,0,8,0,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea9273111ca40c51852882942),(2,p 0xdb6529255320e61e3148),(2,p 0xd94a513447398314a)] ?_
  decide +kernel

theorem step22837 : Forces 14 118 11 [1,2,0,7,10,6,0,0,8,0,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step22838 : Forces 14 118 11 [1,2,0,7,0,6,10,0,8,0,0,5,4] [] Required := by
  refine priced 10002 [(278,p 0x6db35492e520e250622394834618830c2),(833,p 0x6db2d492a4a0e25061e394824418820c2),(278,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step43278 : Forces 14 118 12 [1,2,0,7,0,6,0,10,8,0,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step43279 : Forces 14 118 12 [1,2,11,7,0,6,0,10,8,0,0,5,4] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step43280 : Forces 14 118 12 [1,2,0,7,11,6,0,10,8,0,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step43281 : Forces 14 118 12 [1,2,0,7,0,6,11,10,8,0,0,5,4] [] Required := by
  refine priced 9997 [(333,p 0x36d9aa48c520528e294626414834618830c2),(556,p 0xdb65a9229481e314824418820c2),(444,p 0x6d929491e314824418820c2)] ?_
  decide +kernel

theorem step43282 : Forces 14 118 12 [1,2,0,7,0,6,0,10,8,11,0,5,4] [] Required := by
  refine priced 10002 [(62,p 0x366ad435691ab41728e626414834618828c2),(63,p 0x366ad435691ab41528e622394834518828c2),(625,p 0x366ad4356916b41524e622394834518828c2),(63,p 0x366ad4356916b41524e62239482c518828c2),(312,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step82503 : Forces 14 118 13 [1,2,0,7,0,6,0,10,8,0,11,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step82504 : Forces 14 118 13 [1,2,12,7,0,6,0,10,8,0,11,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step82505 : Forces 14 118 13 [1,2,0,7,12,6,0,10,8,0,11,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step82506 : Forces 14 118 13 [1,2,0,7,0,6,12,10,8,0,11,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step82507 : Forces 14 118 13 [1,2,0,7,0,6,0,10,8,12,11,5,4] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step43283 : Forces 14 118 12 [1,2,0,7,0,6,0,10,8,0,11,5,4] [] Required := by
  refine splitGap ?_ step82503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82504⟩, True.intro⟩, step82505⟩, True.intro⟩, step82506⟩, True.intro⟩, True.intro⟩, step82507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22839 : Forces 14 118 11 [1,2,0,7,0,6,0,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step43278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43279⟩, True.intro⟩, step43280⟩, True.intro⟩, step43281⟩, True.intro⟩, True.intro⟩, step43282⟩, step43283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22840 : Forces 14 118 11 [1,2,0,7,0,6,0,0,8,10,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a86ad26d528e626414834618830c2),(161,p 0x6cd5a86ad25d528e622414834618830c2),(161,p 0x6cd5a86ad25d524e622394834618830c2),(645,p 0x6cd5a85ad255320e61e314824418820c2),(162,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step43284 : Forces 14 118 12 [1,2,0,7,0,6,0,0,8,0,10,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43285 : Forces 14 118 12 [1,2,11,7,0,6,0,0,8,0,10,5,4] [] Required := by
  refine priced 4 [(1,p 0x2e52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step43286 : Forces 14 118 12 [1,2,0,7,11,6,0,0,8,0,10,5,4] [] Required := by
  refine priced 9 [(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step82508 : Forces 14 118 13 [1,2,0,7,0,6,11,0,8,0,10,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82509 : Forces 14 118 13 [1,2,12,7,0,6,11,0,8,0,10,5,4] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step82510 : Forces 14 118 13 [1,2,0,7,12,6,11,0,8,0,10,5,4] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step130762 : Forces 14 118 14 [1,2,0,7,0,6,11,12,8,0,10,5,4] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step130763 : Forces 14 118 14 [1,2,13,7,0,6,11,12,8,0,10,5,4] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step130764 : Forces 14 118 14 [1,2,0,7,13,6,11,12,8,0,10,5,4] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step130765 : Forces 14 118 14 [1,2,0,7,0,6,11,12,8,13,10,5,4] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step82511 : Forces 14 118 13 [1,2,0,7,0,6,11,12,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step130762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130763⟩, True.intro⟩, step130764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82512 : Forces 14 118 13 [1,2,0,7,0,6,11,0,8,12,10,5,4] [] Required := by
  refine priced 10001 [(313,p 0x2a520e290622394834618828c2),(312,p 0x2a520e25062239482c518828c2),(312,p 0x2a4a0e25061e314824418820c2),(313,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step43287 : Forces 14 118 12 [1,2,0,7,0,6,11,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step82508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82509⟩, True.intro⟩, step82510⟩, True.intro⟩, True.intro⟩, step82511⟩, True.intro⟩, step82512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43288 : Forces 14 118 12 [1,2,0,7,0,6,0,11,8,0,10,5,4] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step43289 : Forces 14 118 12 [1,2,0,7,0,6,0,0,8,11,10,5,4] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step22841 : Forces 14 118 11 [1,2,0,7,0,6,0,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step43284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43285⟩, True.intro⟩, step43286⟩, True.intro⟩, step43287⟩, step43288⟩, True.intro⟩, step43289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12412 : Forces 14 118 10 [1,2,0,7,0,6,0,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step22835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22836⟩, True.intro⟩, step22837⟩, True.intro⟩, step22838⟩, step22839⟩, True.intro⟩, step22840⟩, step22841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5594 : Forces 14 118 9 [1,2,0,7,0,6,0,0,8,0,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12412
  decide +kernel

theorem step5595 : Forces 14 118 9 [1,2,0,7,0,6,0,0,0,8,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d524e622394834518828c2),(1,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step5596 : Forces 14 118 9 [1,2,0,7,0,6,0,0,0,0,8,5,4] [] Required := by
  refine priced 10003 [(417,p 0x6db65524e622414834618830c2),(833,p 0x6d74d320e61e314824418820c2),(417,p 0x9a239ce),(416,p 0x264210)] ?_
  decide +kernel

theorem step2406 : Forces 14 118 8 [1,2,0,7,0,6,0,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5590⟩, True.intro⟩, step5591⟩, True.intro⟩, step5592⟩, step5593⟩, step5594⟩, step5595⟩, step5596⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
