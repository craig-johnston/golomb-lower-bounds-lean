import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6170 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14292 : Forces 15 137 12 [1,3,10,0,8,0,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c9694154c831478c41852082902),(2,p 0x1d74b5a8b94941344731468841842082102),(2,p 0x74b5aca9294113c63142108)] ?_
  decide +kernel

theorem step14293 : Forces 15 137 12 [1,3,10,11,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a99062873103186),(2,p 0x1d74b5a8b9494134473143188),(2,p 0x3a5ad65494a089e318a)] ?_
  decide +kernel

theorem step14294 : Forces 15 137 12 [1,3,10,0,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xeba72d464b4a0a92730839478c41862083102),(1,p 0xeba72d45cb4a0a92730839468c41852082902),(2,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step25474 : Forces 15 137 13 [1,3,10,0,8,0,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step25475 : Forces 15 137 13 [1,3,10,12,8,0,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25476 : Forces 15 137 13 [1,3,10,0,8,12,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25477 : Forces 15 137 13 [1,3,10,0,8,0,11,9,12,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb50b5a45ad04c831468a41852082902),(834,p 0x3ab96b50f18c5162106),(833,p 0x318c)] ?_
  decide +kernel

theorem step25478 : Forces 15 137 13 [1,3,10,0,8,0,11,9,0,6,12,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e62c731464b4a0524e4c831478c41852082902),(434,p 0x398c2a4a503c63142108)] ?_
  decide +kernel

theorem step25479 : Forces 15 137 13 [1,3,10,0,8,0,11,9,0,6,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d45ca4a0524e44831468a41852082902),(1,p 0x2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step14295 : Forces 15 137 12 [1,3,10,0,8,0,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25475⟩, True.intro⟩, step25476⟩, True.intro⟩, True.intro⟩, step25477⟩, True.intro⟩, step25478⟩, step25479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14296 : Forces 15 137 12 [1,3,10,0,8,0,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0xeba72d4396918b41754931478c41862083102),(322,p 0xeba72d42d6916b4154c831468a41852082902),(968,p 0xeae5ad444f18c5162106)] ?_
  decide +kernel

theorem step14297 : Forces 15 137 12 [1,3,10,0,8,0,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c9694154c831478c41852082902),(434,p 0xe630a9294113c63142108)] ?_
  decide +kernel

theorem step14298 : Forces 15 137 12 [1,3,10,0,8,0,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(455,p 0x74e5a8c96941544831468a41852082902),(454,p 0x74e5a8b94941544831468a41852082902),(909,p 0x2d6b1494913463142108),(909,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step6171 : Forces 15 137 11 [1,3,10,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14293⟩, True.intro⟩, step14294⟩, step14295⟩, True.intro⟩, step14296⟩, True.intro⟩, step14297⟩, step14298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6172 : Forces 15 137 11 [1,3,0,10,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8b9694154c8314398834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step14299 : Forces 15 137 12 [1,3,0,0,8,10,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25480 : Forces 15 137 13 [1,3,11,0,8,10,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step25481 : Forces 15 137 13 [1,3,11,12,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step25482 : Forces 15 137 13 [1,3,11,0,8,10,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step25483 : Forces 15 137 13 [1,3,11,0,8,10,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25484 : Forces 15 137 13 [1,3,11,0,8,10,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step25485 : Forces 15 137 13 [1,3,11,0,8,10,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step14300 : Forces 15 137 12 [1,3,11,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25481⟩, True.intro⟩, True.intro⟩, step25482⟩, True.intro⟩, step25483⟩, True.intro⟩, step25484⟩, step25485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14301 : Forces 15 137 12 [1,3,0,11,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(341,p 0xeba72d464b4a0a94730939441c834618830c2),(114,p 0xeba72d464b4a0a92730839439c834618830c2),(340,p 0xeba72d464b4a0a92730839439c834518828c2),(114,p 0x75d396a325a5054939841ca34518828c2)] ?_
  decide +kernel

theorem step25486 : Forces 15 137 13 [1,3,0,0,8,10,11,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a325a50292712930f34518828c2),(2,p 0x3ae96b517292812938d24418820c2),(2,p 0x74b5aca9294091c318818c2)] ?_
  decide +kernel

theorem step25487 : Forces 15 137 13 [1,3,12,0,8,10,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step25488 : Forces 15 137 13 [1,3,0,12,8,10,11,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25489 : Forces 15 137 13 [1,3,0,0,8,10,11,9,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step25490 : Forces 15 137 13 [1,3,0,0,8,10,11,9,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step33305 : Forces 15 137 14 [1,3,0,0,8,10,11,9,0,6,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33306 : Forces 15 137 14 [1,3,13,0,8,10,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step33307 : Forces 15 137 14 [1,3,0,13,8,10,11,9,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step33308 : Forces 15 137 14 [1,3,0,0,8,10,11,9,13,6,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step33309 : Forces 15 137 14 [1,3,0,0,8,10,11,9,0,6,13,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step25491 : Forces 15 137 13 [1,3,0,0,8,10,11,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step33305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33306⟩, step33307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33308⟩, True.intro⟩, step33309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14302 : Forces 15 137 12 [1,3,0,0,8,10,11,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25487⟩, step25488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25489⟩, True.intro⟩, step25490⟩, step25491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14303 : Forces 15 137 12 [1,3,0,0,8,10,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d4396918b41528e612729134618830c2),(172,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step14304 : Forces 15 137 12 [1,3,0,0,8,10,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96941524e610728f34518828c2),(434,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14305 : Forces 15 137 12 [1,3,0,0,8,10,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step6173 : Forces 15 137 11 [1,3,0,0,8,10,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14300⟩, step14301⟩, True.intro⟩, True.intro⟩, step14302⟩, True.intro⟩, step14303⟩, True.intro⟩, step14304⟩, step14305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14306 : Forces 15 137 12 [1,3,0,0,8,0,10,9,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c990628f34518828c2),(2,p 0x1d74b5a8b94940949c88e628d24418820c2),(2,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25492 : Forces 15 137 13 [1,3,11,0,8,0,10,9,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e4c831478c41852082902),(2,p 0xeba5ad45ca4a04a4e44731468841842082102),(2,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step25493 : Forces 15 137 13 [1,3,11,12,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c99062873103186),(2,p 0xeba5ad45ca4a04a4e4473143188),(2,p 0xe96b59525281e318a)] ?_
  decide +kernel

theorem step25494 : Forces 15 137 13 [1,3,11,0,8,12,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step25495 : Forces 15 137 13 [1,3,11,0,8,0,10,9,12,6,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3ae9cb50b5a45ad04c831468a41852082902),(454,p 0x3ae98b50b5a45ad04c831468a41852082902),(909,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step25496 : Forces 15 137 13 [1,3,11,0,8,0,10,9,0,6,12,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e62c731464b4a0524e4c831478c41852082902),(434,p 0x398c2a4a503c63142108)] ?_
  decide +kernel

theorem step25497 : Forces 15 137 13 [1,3,11,0,8,0,10,9,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step14307 : Forces 15 137 12 [1,3,11,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step25492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25493⟩, True.intro⟩, step25494⟩, True.intro⟩, True.intro⟩, step25495⟩, True.intro⟩, step25496⟩, step25497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14308 : Forces 15 137 12 [1,3,0,11,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step14309 : Forces 15 137 12 [1,3,0,0,8,11,10,9,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step14310 : Forces 15 137 12 [1,3,0,0,8,0,10,9,11,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x75d396a16b48b5a0990628f2c518828c2),(834,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14311 : Forces 15 137 12 [1,3,0,0,8,0,10,9,0,6,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0xe9cc58e628c96940a49c990628f34518828c2),(434,p 0x73185494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25498 : Forces 15 137 13 [1,3,0,0,8,0,10,9,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25499 : Forces 15 137 13 [1,3,12,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25500 : Forces 15 137 13 [1,3,0,12,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0524e4c831439882c518828c2),(477,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step33310 : Forces 15 137 14 [1,3,0,0,8,12,10,9,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33311 : Forces 15 137 14 [1,3,13,0,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step33312 : Forces 15 137 14 [1,3,0,13,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step33313 : Forces 15 137 14 [1,3,0,0,8,12,10,9,13,6,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step33314 : Forces 15 137 14 [1,3,0,0,8,12,10,9,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step25501 : Forces 15 137 13 [1,3,0,0,8,12,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step33310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33311⟩, step33312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33313⟩, True.intro⟩, step33314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25502 : Forces 15 137 13 [1,3,0,0,8,0,10,9,12,6,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step25503 : Forces 15 137 13 [1,3,0,0,8,0,10,9,0,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14312 : Forces 15 137 12 [1,3,0,0,8,0,10,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25499⟩, step25500⟩, True.intro⟩, step25501⟩, True.intro⟩, True.intro⟩, step25502⟩, True.intro⟩, step25503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6174 : Forces 15 137 11 [1,3,0,0,8,0,10,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14307⟩, step14308⟩, True.intro⟩, step14309⟩, True.intro⟩, True.intro⟩, step14310⟩, True.intro⟩, step14311⟩, step14312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6175 : Forces 15 137 11 [1,3,0,0,8,0,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x1d74e5a872d231682ea94629134618830c2),(445,p 0x1d74e5a862d22d682a990628f34518828c2),(222,p 0x7572d6a2278c628b24318818c2),(667,p 0x7572d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6176 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5192d282a990628f34518828c2),(434,p 0x1cc61525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14313 : Forces 15 137 12 [1,3,0,0,8,0,0,9,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step14314 : Forces 15 137 12 [1,3,11,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step14315 : Forces 15 137 12 [1,3,0,11,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x74e5a8d969415549314418834618830c2),(6,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74e5a8b9494154c831439882c518828c2),(3,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step25504 : Forces 15 137 13 [1,3,0,0,8,11,0,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step25505 : Forces 15 137 13 [1,3,12,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25506 : Forces 15 137 13 [1,3,0,12,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3a72d474c4a0a94730939441c834618830c2),(555,p 0x3a72d464b4a0a92730839441c834618830c2),(278,p 0x94a439ce)] ?_
  decide +kernel

theorem step33315 : Forces 15 137 14 [1,3,0,0,8,11,12,9,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step33316 : Forces 15 137 14 [1,3,13,0,8,11,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step33317 : Forces 15 137 14 [1,3,0,13,8,11,12,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step33318 : Forces 15 137 14 [1,3,0,0,8,11,12,9,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step33319 : Forces 15 137 14 [1,3,0,0,8,11,12,9,0,6,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step25507 : Forces 15 137 13 [1,3,0,0,8,11,12,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step33315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33316⟩, step33317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33318⟩, True.intro⟩, step33319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25508 : Forces 15 137 13 [1,3,0,0,8,11,0,9,12,6,0,10,5,2] [] Required := by
  refine priced 9996 [(286,p 0x3a72d439691cb41728e614729134618830c2),(95,p 0x3a72d439691ab41528e612729134618830c2),(95,p 0x3a72d4396918b41528e612729134618830c2),(95,p 0x3a72d4396918b41528e612728f34618830c2),(1048,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step25509 : Forces 15 137 13 [1,3,0,0,8,11,0,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step14316 : Forces 15 137 12 [1,3,0,0,8,11,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25505⟩, step25506⟩, True.intro⟩, True.intro⟩, step25507⟩, True.intro⟩, step25508⟩, True.intro⟩, step25509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25510 : Forces 15 137 13 [1,3,0,0,8,0,11,9,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step25511 : Forces 15 137 13 [1,3,12,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step25512 : Forces 15 137 13 [1,3,0,12,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step25513 : Forces 15 137 13 [1,3,0,0,8,12,11,9,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step25514 : Forces 15 137 13 [1,3,0,0,8,0,11,9,12,6,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step25515 : Forces 15 137 13 [1,3,0,0,8,0,11,9,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c990628f34518828c2),(2,p 0xb94940949c88e628d24418820c2),(2,p 0x5494a078c62891c318818c2)] ?_
  decide +kernel

theorem step14317 : Forces 15 137 12 [1,3,0,0,8,0,11,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step25510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25511⟩, step25512⟩, True.intro⟩, step25513⟩, True.intro⟩, True.intro⟩, step25514⟩, True.intro⟩, step25515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14318 : Forces 15 137 12 [1,3,0,0,8,0,0,9,11,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step14319 : Forces 15 137 12 [1,3,0,0,8,0,0,9,0,6,11,10,5,2] [] Required := by
  refine collision 9 11 11 14 17 ?_
  decide +kernel

theorem step6177 : Forces 15 137 11 [1,3,0,0,8,0,0,9,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step14313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14314⟩, step14315⟩, True.intro⟩, step14316⟩, step14317⟩, True.intro⟩, step14318⟩, True.intro⟩, step14319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2585 : Forces 15 137 10 [1,3,0,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6171⟩, step6172⟩, True.intro⟩, step6173⟩, step6174⟩, True.intro⟩, step6175⟩, True.intro⟩, step6176⟩, step6177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6178 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa990628f34518828c2),(2,p 0x3ae96b50b5a4aa688e628d24418820c2),(2,p 0x74b5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6179 : Forces 15 137 11 [1,3,10,0,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x1d74e5a872d25d754931478c41862083102),(179,p 0x1d74e5a872d25d554931478c41862083102),(178,p 0x1d74c5a85ad255544731468a41852082902),(536,p 0xd96b5933c63182108),(357,p 0xd96b5913c63182108),(536,p 0xc96b5913c63182108)] ?_
  decide +kernel

theorem step6180 : Forces 15 137 11 [1,3,0,10,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0x1d74e5a872d25d5549314398834618830c2),(85,p 0x1d74e5a862d25d54c831439882c518828c2),(342,p 0x1d74c5a85ad255544731431882c518828c2),(598,p 0x318c2239ce)] ?_
  decide +kernel

theorem step6181 : Forces 15 137 11 [1,3,0,0,8,10,0,0,9,6,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step14320 : Forces 15 137 12 [1,3,0,0,8,0,10,0,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step14321 : Forces 15 137 12 [1,3,11,0,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step14322 : Forces 15 137 12 [1,3,0,11,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xeba72d439692e520e549314398834618830c2),(85,p 0xeba72d431692e520e4c831439882c518828c2),(342,p 0xeba62d42d692a520e44731431882c518828c2),(598,p 0xc6304210)] ?_
  decide +kernel

theorem step14323 : Forces 15 137 12 [1,3,0,0,8,11,10,0,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step14324 : Forces 15 137 12 [1,3,0,0,8,0,10,11,9,6,0,0,5,2] [] Required := by
  refine priced 10002 [(172,p 0xeba72d4396918b40b59ca94629134618830c2),(518,p 0x75d396a18b48b5a0990628f2c518828c2),(689,p 0x1d5cb5a878c628b24318818c2),(173,p 0x1d5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14325 : Forces 15 137 12 [1,3,0,0,8,0,10,0,9,6,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step25516 : Forces 15 137 13 [1,3,0,0,8,0,10,0,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step25517 : Forces 15 137 13 [1,3,12,0,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step25518 : Forces 15 137 13 [1,3,0,12,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step25519 : Forces 15 137 13 [1,3,0,0,8,12,10,0,9,6,0,11,5,2] [] Required := by
  refine priced 5002 [(325,p 0x3a72d439692e520e290612828f34618830c2),(41,p 0x3a72d439692e520e290612828f2c518828c2),(122,p 0xb5ac990838b1c318818c2),(122,p 0x2d6b1284091c318818c2)] ?_
  decide +kernel

theorem step25520 : Forces 15 137 13 [1,3,0,0,8,0,10,12,9,6,0,11,5,2] [] Required := by
  refine priced 10002 [(185,p 0x3a72d4396918b40b59ca94629134618830c2),(556,p 0x1d396a18b48b5a0990628f2c518828c2),(185,p 0x5cb5a878c628b1c318818c2),(741,p 0xb5ac68c628b1c318818c2)] ?_
  decide +kernel

theorem step25521 : Forces 15 137 13 [1,3,0,0,8,0,10,0,9,6,12,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step14326 : Forces 15 137 12 [1,3,0,0,8,0,10,0,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step25516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25517⟩, step25518⟩, True.intro⟩, step25519⟩, True.intro⟩, step25520⟩, True.intro⟩, True.intro⟩, step25521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6182 : Forces 15 137 11 [1,3,0,0,8,0,10,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step14320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14321⟩, step14322⟩, True.intro⟩, step14323⟩, True.intro⟩, step14324⟩, True.intro⟩, True.intro⟩, step14325⟩, step14326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6183 : Forces 15 137 11 [1,3,0,0,8,0,0,10,9,6,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x1d74e5a872d231682ea94629134618830c2),(445,p 0x1d74e5a862d22d682a990628f34518828c2),(222,p 0x7572d6a2278c628b24318818c2),(667,p 0x7572d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6184 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,6,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step6185 : Forces 15 137 11 [1,3,0,0,8,0,0,0,9,6,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2586 : Forces 15 137 10 [1,3,0,0,8,0,0,0,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step6178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6179⟩, step6180⟩, True.intro⟩, step6181⟩, step6182⟩, step6183⟩, True.intro⟩, True.intro⟩, step6184⟩, step6185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2587 : Forces 15 137 10 [1,3,0,0,8,0,0,0,0,6,9,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a32baa990628f34518828c2),(434,p 0x398c2a9a278c62891c318818c2)] ?_
  decide +kernel

end Pure15L137
