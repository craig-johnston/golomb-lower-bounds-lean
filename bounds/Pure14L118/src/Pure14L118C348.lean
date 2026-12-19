import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7991 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,5,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step7992 : Forces 14 118 9 [1,3,8,0,6,0,0,0,0,5,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab51b55344831468a41852082902),(555,p 0xd9ab51755344731468a41852082902),(556,p 0xb5ac9a279a318a),(555,p 0x2d6b2689e318c),(1111,p 0x2689e318c),(556,p 0x2239ce)] ?_
  decide +kernel

theorem step7993 : Forces 14 118 9 [1,3,0,8,6,0,0,0,0,5,0,7,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ab51b5d54c8314398834518828c2),(170,p 0xd9ab5174d144731439882c518828c2),(339,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step30427 : Forces 14 118 11 [1,3,0,0,6,8,0,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step30428 : Forces 14 118 11 [1,3,10,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step30429 : Forces 14 118 11 [1,3,0,10,6,8,0,0,0,5,0,7,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db6a94730939441c834618830c2),(313,p 0x6cd5a8daea94730839441c834618830c2),(417,p 0x6cd5a8baa890730739439c824418820c2),(208,p 0x366ad45d544839839ca24418820c2)] ?_
  decide +kernel

theorem step56253 : Forces 14 118 12 [1,3,0,0,6,8,10,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step56254 : Forces 14 118 12 [1,3,11,0,6,8,10,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step56255 : Forces 14 118 12 [1,3,0,11,6,8,10,0,0,5,0,7,2] [] Required := by
  refine priced 101 [(4,p 0x366ad46d72907128308414420834618830c2),(5,p 0x1b356a36b948389418420a34518828c2),(1,p 0x6cd5a8aa2420e1c318818c2),(5,p 0xb5ac4210)] ?_
  decide +kernel

theorem step96711 : Forces 14 118 13 [1,3,0,0,6,8,10,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138357 : Forces 14 118 14 [1,3,12,0,6,8,10,11,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138358 : Forces 14 118 14 [1,3,12,13,6,8,10,11,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step138359 : Forces 14 118 14 [1,3,12,0,6,8,10,11,13,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138360 : Forces 14 118 14 [1,3,12,0,6,8,10,11,0,5,13,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step96712 : Forces 14 118 13 [1,3,12,0,6,8,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138359⟩, True.intro⟩, step138360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96713 : Forces 14 118 13 [1,3,0,12,6,8,10,11,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step96714 : Forces 14 118 13 [1,3,0,0,6,8,10,11,12,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96715 : Forces 14 118 13 [1,3,0,0,6,8,10,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step56256 : Forces 14 118 12 [1,3,0,0,6,8,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96712⟩, step96713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96714⟩, True.intro⟩, step96715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96716 : Forces 14 118 13 [1,3,0,0,6,8,10,0,11,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96717 : Forces 14 118 13 [1,3,12,0,6,8,10,0,11,5,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step96718 : Forces 14 118 13 [1,3,0,12,6,8,10,0,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step96719 : Forces 14 118 13 [1,3,0,0,6,8,10,12,11,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96720 : Forces 14 118 13 [1,3,0,0,6,8,10,0,11,5,12,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step56257 : Forces 14 118 12 [1,3,0,0,6,8,10,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step96716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96717⟩, step96718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96719⟩, True.intro⟩, True.intro⟩, step96720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56258 : Forces 14 118 12 [1,3,0,0,6,8,10,0,0,5,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step30430 : Forces 14 118 11 [1,3,0,0,6,8,10,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56254⟩, step56255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56256⟩, step56257⟩, True.intro⟩, step56258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56259 : Forces 14 118 12 [1,3,0,0,6,8,0,10,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step56260 : Forces 14 118 12 [1,3,11,0,6,8,0,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step56261 : Forces 14 118 12 [1,3,0,11,6,8,0,10,0,5,0,7,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46cd4a0a92730939441c834618830c2),(185,p 0x366ad45ca4a0990730839439c82c518828c2),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step96721 : Forces 14 118 13 [1,3,0,0,6,8,11,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138361 : Forces 14 118 14 [1,3,12,0,6,8,11,10,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138362 : Forces 14 118 14 [1,3,12,13,6,8,11,10,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step138363 : Forces 14 118 14 [1,3,12,0,6,8,11,10,13,5,0,7,2] [] Required := by
  refine priced 42 [(3,p 0x1b356a1ab48d5a078c41862083102),(1,p 0x1b356a162106)] ?_
  decide +kernel

theorem step138364 : Forces 14 118 14 [1,3,12,0,6,8,11,10,0,5,13,7,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step96722 : Forces 14 118 13 [1,3,12,0,6,8,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138363⟩, True.intro⟩, step138364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96723 : Forces 14 118 13 [1,3,0,12,6,8,11,10,0,5,0,7,2] [] Required := by
  refine priced 9998 [(278,p 0x6cd5a8d96940a49c4a4c34618830c2),(555,p 0x6cd5a8d96940a49c4a4c34518828c2),(278,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step96724 : Forces 14 118 13 [1,3,0,0,6,8,11,10,12,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96725 : Forces 14 118 13 [1,3,0,0,6,8,11,10,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step56262 : Forces 14 118 12 [1,3,0,0,6,8,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96722⟩, step96723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96724⟩, True.intro⟩, step96725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56263 : Forces 14 118 12 [1,3,0,0,6,8,0,10,11,5,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56264 : Forces 14 118 12 [1,3,0,0,6,8,0,10,0,5,11,7,2] [] Required := by
  refine priced 10000 [(256,p 0xd96941320e610728d2c518828c2),(513,p 0xb94941120e610728d2c418820c2),(1026,p 0xb94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step30431 : Forces 14 118 11 [1,3,0,0,6,8,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56260⟩, step56261⟩, True.intro⟩, True.intro⟩, step56262⟩, True.intro⟩, step56263⟩, True.intro⟩, step56264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56265 : Forces 14 118 12 [1,3,0,0,6,8,0,0,10,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step56266 : Forces 14 118 12 [1,3,11,0,6,8,0,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56267 : Forces 14 118 12 [1,3,0,11,6,8,0,0,10,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step96726 : Forces 14 118 13 [1,3,0,0,6,8,11,0,10,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96727 : Forces 14 118 13 [1,3,12,0,6,8,11,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96728 : Forces 14 118 13 [1,3,0,12,6,8,11,0,10,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96729 : Forces 14 118 13 [1,3,0,0,6,8,11,12,10,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96730 : Forces 14 118 13 [1,3,0,0,6,8,11,0,10,5,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step56268 : Forces 14 118 12 [1,3,0,0,6,8,11,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step96726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96727⟩, step96728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96729⟩, True.intro⟩, True.intro⟩, step96730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56269 : Forces 14 118 12 [1,3,0,0,6,8,0,11,10,5,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56270 : Forces 14 118 12 [1,3,0,0,6,8,0,0,10,5,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step30432 : Forces 14 118 11 [1,3,0,0,6,8,0,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step56265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56266⟩, step56267⟩, True.intro⟩, True.intro⟩, step56268⟩, step56269⟩, True.intro⟩, True.intro⟩, step56270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30433 : Forces 14 118 11 [1,3,0,0,6,8,0,0,0,5,10,7,2] [] Required := by
  refine priced 10000 [(833,p 0x195511ce60e728d24418820c2),(1667,p 0x154d11ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step16466 : Forces 14 118 10 [1,3,0,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30428⟩, step30429⟩, True.intro⟩, True.intro⟩, step30430⟩, step30431⟩, step30432⟩, True.intro⟩, step30433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7994 : Forces 14 118 9 [1,3,0,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16466
  decide +kernel

theorem step30434 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56271 : Forces 14 118 12 [1,3,10,0,6,0,8,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step56272 : Forces 14 118 12 [1,3,10,11,6,0,8,0,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step96731 : Forces 14 118 13 [1,3,10,0,6,11,8,0,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step96732 : Forces 14 118 13 [1,3,10,12,6,11,8,0,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step175045 : Forces 14 118 16 [1,3,10,0,6,11,8,12,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175046 : Forces 14 118 16 [1,3,10,15,6,11,8,12,0,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step175047 : Forces 14 118 16 [1,3,10,0,6,11,8,12,15,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175048 : Forces 14 118 16 [1,3,10,0,6,11,8,12,0,5,15,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step164362 : Forces 14 118 15 [1,3,10,0,6,11,8,12,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175047⟩, True.intro⟩, step175048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138365 : Forces 14 118 14 [1,3,10,0,6,11,8,12,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164362
  decide +kernel

theorem step96733 : Forces 14 118 13 [1,3,10,0,6,11,8,12,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138365
  decide +kernel

theorem step96734 : Forces 14 118 13 [1,3,10,0,6,11,8,0,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96735 : Forces 14 118 13 [1,3,10,0,6,11,8,0,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step56273 : Forces 14 118 12 [1,3,10,0,6,11,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96733⟩, step96734⟩, True.intro⟩, step96735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96736 : Forces 14 118 13 [1,3,10,0,6,0,8,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96737 : Forces 14 118 13 [1,3,10,12,6,0,8,11,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step175049 : Forces 14 118 16 [1,3,10,0,6,12,8,11,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175050 : Forces 14 118 16 [1,3,10,15,6,12,8,11,0,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step175051 : Forces 14 118 16 [1,3,10,0,6,12,8,11,15,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step175052 : Forces 14 118 16 [1,3,10,0,6,12,8,11,0,5,15,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step164363 : Forces 14 118 15 [1,3,10,0,6,12,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175051⟩, True.intro⟩, step175052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138366 : Forces 14 118 14 [1,3,10,0,6,12,8,11,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164363
  decide +kernel

theorem step96738 : Forces 14 118 13 [1,3,10,0,6,12,8,11,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138366
  decide +kernel

theorem step96739 : Forces 14 118 13 [1,3,10,0,6,0,8,11,12,5,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831468a41852082902),(370,p 0x6cd5a85ad244831468a41852082902),(1482,p 0x318c)] ?_
  decide +kernel

theorem step96740 : Forces 14 118 13 [1,3,10,0,6,0,8,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56274 : Forces 14 118 12 [1,3,10,0,6,0,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96737⟩, True.intro⟩, step96738⟩, True.intro⟩, True.intro⟩, step96739⟩, True.intro⟩, step96740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56275 : Forces 14 118 12 [1,3,10,0,6,0,8,0,11,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step56276 : Forces 14 118 12 [1,3,10,0,6,0,8,0,0,5,11,7,2] [] Required := by
  refine priced 10000 [(714,p 0xdae520e44831458a41852082902),(1429,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step30435 : Forces 14 118 11 [1,3,10,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56272⟩, True.intro⟩, step56273⟩, True.intro⟩, step56274⟩, step56275⟩, True.intro⟩, step56276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30436 : Forces 14 118 11 [1,3,0,10,6,0,8,0,0,5,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56277 : Forces 14 118 12 [1,3,0,0,6,10,8,0,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step96741 : Forces 14 118 13 [1,3,11,0,6,10,8,0,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step96742 : Forces 14 118 13 [1,3,11,12,6,10,8,0,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step138367 : Forces 14 118 14 [1,3,11,0,6,10,8,12,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138368 : Forces 14 118 14 [1,3,11,13,6,10,8,12,0,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step138369 : Forces 14 118 14 [1,3,11,0,6,10,8,12,13,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138370 : Forces 14 118 14 [1,3,11,0,6,10,8,12,0,5,13,7,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step96743 : Forces 14 118 13 [1,3,11,0,6,10,8,12,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138369⟩, True.intro⟩, step138370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138371 : Forces 14 118 14 [1,3,11,0,6,10,8,0,12,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138372 : Forces 14 118 14 [1,3,11,13,6,10,8,0,12,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step138373 : Forces 14 118 14 [1,3,11,0,6,10,8,13,12,5,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48b5a078c41862083102),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step138374 : Forces 14 118 14 [1,3,11,0,6,10,8,0,12,5,13,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step96744 : Forces 14 118 13 [1,3,11,0,6,10,8,0,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step138371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138373⟩, True.intro⟩, True.intro⟩, step138374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96745 : Forces 14 118 13 [1,3,11,0,6,10,8,0,0,5,12,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step56278 : Forces 14 118 12 [1,3,11,0,6,10,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96743⟩, step96744⟩, True.intro⟩, step96745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56279 : Forces 14 118 12 [1,3,0,11,6,10,8,0,0,5,0,7,2] [] Required := by
  refine priced 101 [(4,p 0x366ad46d72907128308414420834618830c2),(5,p 0x1b356a36b948389418420a34518828c2),(1,p 0x6cd5a8aa2420e1c318818c2),(5,p 0xb5ac4210)] ?_
  decide +kernel

theorem step96746 : Forces 14 118 13 [1,3,0,0,6,10,8,11,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96747 : Forces 14 118 13 [1,3,12,0,6,10,8,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step96748 : Forces 14 118 13 [1,3,0,12,6,10,8,11,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step96749 : Forces 14 118 13 [1,3,0,0,6,10,8,11,12,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96750 : Forces 14 118 13 [1,3,0,0,6,10,8,11,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56280 : Forces 14 118 12 [1,3,0,0,6,10,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96747⟩, step96748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96749⟩, True.intro⟩, step96750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56281 : Forces 14 118 12 [1,3,0,0,6,10,8,0,11,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56282 : Forces 14 118 12 [1,3,0,0,6,10,8,0,0,5,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step30437 : Forces 14 118 11 [1,3,0,0,6,10,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56278⟩, step56279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56280⟩, step56281⟩, True.intro⟩, step56282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56283 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step96751 : Forces 14 118 13 [1,3,11,0,6,0,8,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96752 : Forces 14 118 13 [1,3,11,12,6,0,8,10,0,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step96753 : Forces 14 118 13 [1,3,11,0,6,12,8,10,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step138375 : Forces 14 118 14 [1,3,11,0,6,0,8,10,12,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step138376 : Forces 14 118 14 [1,3,11,13,6,0,8,10,12,5,0,7,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step138377 : Forces 14 118 14 [1,3,11,0,6,13,8,10,12,5,0,7,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step138378 : Forces 14 118 14 [1,3,11,0,6,0,8,10,12,5,13,7,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step96754 : Forces 14 118 13 [1,3,11,0,6,0,8,10,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step138375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138376⟩, True.intro⟩, step138377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96755 : Forces 14 118 13 [1,3,11,0,6,0,8,10,0,5,12,7,2] [] Required := by
  refine priced 10001 [(833,p 0x6ca4a0524e44831468a41852082902),(834,p 0xa9294111cc5162106)] ?_
  decide +kernel

theorem step56284 : Forces 14 118 12 [1,3,11,0,6,0,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96752⟩, True.intro⟩, step96753⟩, True.intro⟩, True.intro⟩, step96754⟩, True.intro⟩, step96755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56285 : Forces 14 118 12 [1,3,0,11,6,0,8,10,0,5,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step96756 : Forces 14 118 13 [1,3,0,0,6,11,8,10,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138379 : Forces 14 118 14 [1,3,12,0,6,11,8,10,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138380 : Forces 14 118 14 [1,3,12,13,6,11,8,10,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step138381 : Forces 14 118 14 [1,3,12,0,6,11,8,10,13,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138382 : Forces 14 118 14 [1,3,12,0,6,11,8,10,0,5,13,7,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step96757 : Forces 14 118 13 [1,3,12,0,6,11,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138381⟩, True.intro⟩, step138382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96758 : Forces 14 118 13 [1,3,0,12,6,11,8,10,0,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step96759 : Forces 14 118 13 [1,3,0,0,6,11,8,10,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96760 : Forces 14 118 13 [1,3,0,0,6,11,8,10,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step56286 : Forces 14 118 12 [1,3,0,0,6,11,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96757⟩, step96758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96759⟩, True.intro⟩, step96760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56287 : Forces 14 118 12 [1,3,0,0,6,0,8,10,11,5,0,7,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step56288 : Forces 14 118 12 [1,3,0,0,6,0,8,10,0,5,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step30438 : Forces 14 118 11 [1,3,0,0,6,0,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56284⟩, step56285⟩, True.intro⟩, step56286⟩, True.intro⟩, True.intro⟩, step56287⟩, True.intro⟩, step56288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30439 : Forces 14 118 11 [1,3,0,0,6,0,8,0,10,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25ca41c990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step30440 : Forces 14 118 11 [1,3,0,0,6,0,8,0,0,5,10,7,2] [] Required := by
  refine priced 9999 [(526,p 0x1b5ca41c990628f2c518828c2),(351,p 0x1754941c890628d2c518828c2),(702,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16467 : Forces 14 118 10 [1,3,0,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30435⟩, step30436⟩, True.intro⟩, step30437⟩, True.intro⟩, step30438⟩, step30439⟩, True.intro⟩, step30440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7995 : Forces 14 118 9 [1,3,0,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16467
  decide +kernel

theorem step30441 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step56289 : Forces 14 118 12 [1,3,10,0,6,0,0,8,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step56290 : Forces 14 118 12 [1,3,10,11,6,0,0,8,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step96761 : Forces 14 118 13 [1,3,10,0,6,11,0,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96762 : Forces 14 118 13 [1,3,10,12,6,11,0,8,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175053 : Forces 14 118 16 [1,3,10,0,6,11,12,8,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175054 : Forces 14 118 16 [1,3,10,15,6,11,12,8,0,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step175055 : Forces 14 118 16 [1,3,10,0,6,11,12,8,15,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175056 : Forces 14 118 16 [1,3,10,0,6,11,12,8,0,5,15,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164364 : Forces 14 118 15 [1,3,10,0,6,11,12,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175055⟩, True.intro⟩, step175056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138383 : Forces 14 118 14 [1,3,10,0,6,11,12,8,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164364
  decide +kernel

theorem step96763 : Forces 14 118 13 [1,3,10,0,6,11,12,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138383
  decide +kernel

theorem step96764 : Forces 14 118 13 [1,3,10,0,6,11,0,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96765 : Forces 14 118 13 [1,3,10,0,6,11,0,8,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56291 : Forces 14 118 12 [1,3,10,0,6,11,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96762⟩, True.intro⟩, True.intro⟩, step96763⟩, True.intro⟩, step96764⟩, True.intro⟩, step96765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96766 : Forces 14 118 13 [1,3,10,0,6,0,11,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96767 : Forces 14 118 13 [1,3,10,12,6,0,11,8,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step175057 : Forces 14 118 16 [1,3,10,0,6,12,11,8,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175058 : Forces 14 118 16 [1,3,10,15,6,12,11,8,0,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step175059 : Forces 14 118 16 [1,3,10,0,6,12,11,8,15,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step175060 : Forces 14 118 16 [1,3,10,0,6,12,11,8,0,5,15,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step164365 : Forces 14 118 15 [1,3,10,0,6,12,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175059⟩, True.intro⟩, step175060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138384 : Forces 14 118 14 [1,3,10,0,6,12,11,8,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164365
  decide +kernel

theorem step96768 : Forces 14 118 13 [1,3,10,0,6,12,11,8,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138384
  decide +kernel

theorem step96769 : Forces 14 118 13 [1,3,10,0,6,0,11,8,12,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c831478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step96770 : Forces 14 118 13 [1,3,10,0,6,0,11,8,0,5,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step56292 : Forces 14 118 12 [1,3,10,0,6,0,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96767⟩, True.intro⟩, step96768⟩, True.intro⟩, True.intro⟩, step96769⟩, True.intro⟩, step96770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56293 : Forces 14 118 12 [1,3,10,0,6,0,0,8,11,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step56294 : Forces 14 118 12 [1,3,10,0,6,0,0,8,0,5,11,7,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step30442 : Forces 14 118 11 [1,3,10,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56290⟩, True.intro⟩, step56291⟩, step56292⟩, True.intro⟩, step56293⟩, True.intro⟩, step56294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30443 : Forces 14 118 11 [1,3,0,10,6,0,0,8,0,5,0,7,2] [] Required := by
  refine priced 80 [(1,p 0x6cd5a8d9a9415548314418834618830c2),(2,p 0x6cd5a8d9694154c8314418834518828c2),(4,p 0x6cd5a8c96941544831439882c518828c2),(2,p 0x6cd5a8a949411447314318824418820c2)] ?_
  decide +kernel

theorem step56295 : Forces 14 118 12 [1,3,0,0,6,10,0,8,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96771 : Forces 14 118 13 [1,3,11,0,6,10,0,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96772 : Forces 14 118 13 [1,3,11,12,6,10,0,8,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138385 : Forces 14 118 14 [1,3,11,0,6,10,12,8,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138386 : Forces 14 118 14 [1,3,11,13,6,10,12,8,0,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step138387 : Forces 14 118 14 [1,3,11,0,6,10,12,8,13,5,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab40b59c78c41862083102)] ?_
  decide +kernel

theorem step138388 : Forces 14 118 14 [1,3,11,0,6,10,12,8,0,5,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step96773 : Forces 14 118 13 [1,3,11,0,6,10,12,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138387⟩, True.intro⟩, step138388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96774 : Forces 14 118 13 [1,3,11,0,6,10,0,8,12,5,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step96775 : Forces 14 118 13 [1,3,11,0,6,10,0,8,0,5,12,7,2] [] Required := by
  refine priced 9999 [(588,p 0x5ca4a0890730739468a41852082902),(2353,p 0x2a4a504473982908)] ?_
  decide +kernel

theorem step56296 : Forces 14 118 12 [1,3,11,0,6,10,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96772⟩, True.intro⟩, True.intro⟩, step96773⟩, True.intro⟩, step96774⟩, True.intro⟩, step96775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56297 : Forces 14 118 12 [1,3,0,11,6,10,0,8,0,5,0,7,2] [] Required := by
  refine priced 5002 [(278,p 0x366ad46cd4a0a92730939441c834618830c2),(185,p 0x366ad45ca4a0990730839439c82c518828c2),(185,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step96776 : Forces 14 118 13 [1,3,0,0,6,10,11,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step96777 : Forces 14 118 13 [1,3,12,0,6,10,11,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step96778 : Forces 14 118 13 [1,3,0,12,6,10,11,8,0,5,0,7,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a8d96940a49c4a4c34518828c2),(257,p 0x366ad45ca4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step96779 : Forces 14 118 13 [1,3,0,0,6,10,11,8,12,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96780 : Forces 14 118 13 [1,3,0,0,6,10,11,8,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step56298 : Forces 14 118 12 [1,3,0,0,6,10,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96777⟩, step96778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96779⟩, True.intro⟩, step96780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56299 : Forces 14 118 12 [1,3,0,0,6,10,0,8,11,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56300 : Forces 14 118 12 [1,3,0,0,6,10,0,8,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30444 : Forces 14 118 11 [1,3,0,0,6,10,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56296⟩, step56297⟩, True.intro⟩, True.intro⟩, step56298⟩, True.intro⟩, step56299⟩, True.intro⟩, step56300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56301 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step96781 : Forces 14 118 13 [1,3,11,0,6,0,10,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96782 : Forces 14 118 13 [1,3,11,12,6,0,10,8,0,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step96783 : Forces 14 118 13 [1,3,11,0,6,12,10,8,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step96784 : Forces 14 118 13 [1,3,11,0,6,0,10,8,12,5,0,7,2] [] Required := by
  refine priced 10000 [(303,p 0x1b356a1ab48d5a05ace54a31488c41862083102),(152,p 0xd9ab50d5a45ad04c831478c41852082902),(454,p 0xd9ab50d5a45ad04c831468a41852082902)] ?_
  decide +kernel

theorem step96785 : Forces 14 118 13 [1,3,11,0,6,0,10,8,0,5,12,7,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56302 : Forces 14 118 12 [1,3,11,0,6,0,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96782⟩, True.intro⟩, step96783⟩, True.intro⟩, True.intro⟩, step96784⟩, True.intro⟩, step96785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56303 : Forces 14 118 12 [1,3,0,11,6,0,10,8,0,5,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step96786 : Forces 14 118 13 [1,3,0,0,6,11,10,8,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138389 : Forces 14 118 14 [1,3,12,0,6,11,10,8,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138390 : Forces 14 118 14 [1,3,12,13,6,11,10,8,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step138391 : Forces 14 118 14 [1,3,12,0,6,11,10,8,13,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138392 : Forces 14 118 14 [1,3,12,0,6,11,10,8,0,5,13,7,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step96787 : Forces 14 118 13 [1,3,12,0,6,11,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138391⟩, True.intro⟩, step138392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96788 : Forces 14 118 13 [1,3,0,12,6,11,10,8,0,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step96789 : Forces 14 118 13 [1,3,0,0,6,11,10,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96790 : Forces 14 118 13 [1,3,0,0,6,11,10,8,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step56304 : Forces 14 118 12 [1,3,0,0,6,11,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96787⟩, step96788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96789⟩, True.intro⟩, step96790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56305 : Forces 14 118 12 [1,3,0,0,6,0,10,8,11,5,0,7,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step56306 : Forces 14 118 12 [1,3,0,0,6,0,10,8,0,5,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step30445 : Forces 14 118 11 [1,3,0,0,6,0,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56302⟩, step56303⟩, True.intro⟩, step56304⟩, True.intro⟩, True.intro⟩, step56305⟩, True.intro⟩, step56306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30446 : Forces 14 118 11 [1,3,0,0,6,0,0,8,10,5,0,7,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30447 : Forces 14 118 11 [1,3,0,0,6,0,0,8,0,5,10,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1b2d282a890628f2c518828c2),(834,p 0x29292278c628b1c318818c2)] ?_
  decide +kernel

theorem step16468 : Forces 14 118 10 [1,3,0,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30442⟩, step30443⟩, True.intro⟩, step30444⟩, step30445⟩, True.intro⟩, step30446⟩, True.intro⟩, step30447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7996 : Forces 14 118 9 [1,3,0,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16468
  decide +kernel

theorem step7997 : Forces 14 118 9 [1,3,0,0,6,0,0,0,8,5,0,7,2] [] Required := by
  refine priced 5001 [(38,p 0xd9ab50d5a4daea94628f34618830c2),(332,p 0xd9ab50d5a4baa990628f34518828c2),(95,p 0xd9ab50d5a4baa990628d2c518828c2),(57,p 0x192d6a2279e318a1c318818c2),(66,p 0xb5ac89e318c1c318818c2),(114,p 0x1e318c)] ?_
  decide +kernel

theorem step7998 : Forces 14 118 9 [1,3,0,0,6,0,0,0,0,5,8,7,2] [] Required := by
  refine priced 33 [(3,p 0x36baa890628f2c518828c2),(1,p 0x269a278c628b1c318818c2),(1,p 0x268a278c62891c318818c2)] ?_
  decide +kernel

theorem step3371 : Forces 14 118 8 [1,3,0,0,6,0,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step7991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7992⟩, step7993⟩, True.intro⟩, step7994⟩, step7995⟩, step7996⟩, step7997⟩, True.intro⟩, step7998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3372 : Forces 14 118 8 [1,3,0,0,0,6,0,0,0,5,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa49cc44f34518828c2),(2,p 0x6db356a2aaa641cc3cd24418820c2),(2,p 0x1b356b269a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

end Pure14L118
