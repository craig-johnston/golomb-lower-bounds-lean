import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53351 : Forces 17 181 13 [1,3,0,0,10,0,0,9,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282ea92628f34618830c2),(4,p 0x10c309ab5192d282ea90628f34618830c2),(12,p 0x10c2e9ab5192d282a990628f34518828c2),(8,p 0x10b6c98b51729282688e628b24418820c2),(4,p 0x36cb25ad429292278c62891c318818c2),(2,p 0x36c96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step53352 : Forces 17 181 13 [1,3,12,0,10,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a523c63182108)] ?_
  decide +kernel

theorem step53353 : Forces 17 181 13 [1,3,0,12,10,0,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 50 [(1,p 0x86184e5a8c989417549314418834618830c2),(2,p 0x86174d5a8c9694154c8314398834518828c2),(1,p 0x8616cc5a8c9694154c831439882c518828c2),(1,p 0x85b64c5a8b94941344731431882c518828c2)] ?_
  decide +kernel

theorem step89778 : Forces 17 181 15 [1,3,0,0,10,12,0,9,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89779 : Forces 17 181 15 [1,3,14,0,10,12,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step89780 : Forces 17 181 15 [1,3,0,14,10,12,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x430c272d464c4a0b94730939441c834618830c2),(256,p 0x430ba62d464b4a0a92730839439c834618830c2),(128,p 0x21759316a2e52504c839839ca24418820c2),(257,p 0x216d9316a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step112447 : Forces 17 181 16 [1,3,0,0,10,12,14,9,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step112448 : Forces 17 181 16 [1,3,15,0,10,12,14,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step112449 : Forces 17 181 16 [1,3,0,15,10,12,14,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10c309ab519312816938a4984a4a34618830c2),(1,p 0x430b262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step112450 : Forces 17 181 16 [1,3,0,0,10,12,14,9,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112451 : Forces 17 181 16 [1,3,0,0,10,12,14,9,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step142241 : Forces 17 181 17 [1,3,0,0,10,12,14,9,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142242 : Forces 17 181 17 [1,3,16,0,10,12,14,9,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step142243 : Forces 17 181 17 [1,3,0,16,10,12,14,9,0,8,0,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step142244 : Forces 17 181 17 [1,3,0,0,10,12,14,9,16,8,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42835884e5a862d2316816b39134618830c2),(392,p 0x2141ac3662d4316916b40f2c518828c2),(392,p 0xe6b4b96b5091c318818c2),(197,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165424 : Forces 17 181 18 [1,3,0,0,10,12,14,9,0,8,16,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step174997 : Forces 17 181 19 [1,3,17,0,10,12,14,9,0,8,16,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step174998 : Forces 17 181 19 [1,3,17,18,10,12,14,9,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step174999 : Forces 17 181 19 [1,3,17,0,10,12,14,9,18,8,16,15,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175000 : Forces 17 181 19 [1,3,17,0,10,12,14,9,0,8,16,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 16 31 ?_
  decide +kernel

theorem step165425 : Forces 17 181 18 [1,3,17,0,10,12,14,9,0,8,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165426 : Forces 17 181 18 [1,3,0,17,10,12,14,9,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step165427 : Forces 17 181 18 [1,3,0,0,10,12,14,9,17,8,16,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165428 : Forces 17 181 18 [1,3,0,0,10,12,14,9,0,8,16,15,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142245 : Forces 17 181 17 [1,3,0,0,10,12,14,9,0,8,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step165424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165425⟩, step165426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142246 : Forces 17 181 17 [1,3,0,0,10,12,14,9,0,8,0,15,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step112452 : Forces 17 181 16 [1,3,0,0,10,12,14,9,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step142241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142242⟩, step142243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142244⟩, True.intro⟩, step142245⟩, True.intro⟩, step142246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112453 : Forces 17 181 16 [1,3,0,0,10,12,14,9,0,8,0,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89781 : Forces 17 181 15 [1,3,0,0,10,12,14,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112448⟩, step112449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112450⟩, True.intro⟩, step112451⟩, step112452⟩, step112453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89782 : Forces 17 181 15 [1,3,0,0,10,12,0,9,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step89783 : Forces 17 181 15 [1,3,0,0,10,12,0,9,0,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step112454 : Forces 17 181 16 [1,3,0,0,10,12,0,9,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step112455 : Forces 17 181 16 [1,3,15,0,10,12,0,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step112456 : Forces 17 181 16 [1,3,0,15,10,12,0,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(1,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(1,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step142247 : Forces 17 181 17 [1,3,0,0,10,12,15,9,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165429 : Forces 17 181 18 [1,3,16,0,10,12,15,9,0,8,0,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165430 : Forces 17 181 18 [1,3,16,17,10,12,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step165431 : Forces 17 181 18 [1,3,16,0,10,12,15,9,17,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a16b48b5a068a41852082902)] ?_
  decide +kernel

theorem step175001 : Forces 17 181 19 [1,3,16,0,10,12,15,9,0,8,17,14,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step175002 : Forces 17 181 19 [1,3,16,18,10,12,15,9,0,8,17,14,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 37 ?_
  decide +kernel

theorem step175003 : Forces 17 181 19 [1,3,16,0,10,12,15,9,18,8,17,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step175004 : Forces 17 181 19 [1,3,16,0,10,12,15,9,0,8,17,14,18,6,5,2] [] Required := by
  refine collision 10 12 12 16 31 ?_
  decide +kernel

theorem step165432 : Forces 17 181 18 [1,3,16,0,10,12,15,9,0,8,17,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step175001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165433 : Forces 17 181 18 [1,3,16,0,10,12,15,9,0,8,0,14,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 37 ?_
  decide +kernel

theorem step142248 : Forces 17 181 17 [1,3,16,0,10,12,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step165429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165431⟩, True.intro⟩, step165432⟩, True.intro⟩, step165433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142249 : Forces 17 181 17 [1,3,0,16,10,12,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8506b109cb519312816938a4984a4a34618830c2),(625,p 0x2141ac3662d464b4a0524e34518828c2)] ?_
  decide +kernel

theorem step142250 : Forces 17 181 17 [1,3,0,0,10,12,15,9,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142251 : Forces 17 181 17 [1,3,0,0,10,12,15,9,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step142252 : Forces 17 181 17 [1,3,0,0,10,12,15,9,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step112457 : Forces 17 181 16 [1,3,0,0,10,12,15,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142248⟩, step142249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142250⟩, True.intro⟩, step142251⟩, True.intro⟩, step142252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112458 : Forces 17 181 16 [1,3,0,0,10,12,0,9,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac4272d4316918b41728e612729134618830c2),(2,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(1,p 0x1ad6972d6a0e73891c318818c2)] ?_
  decide +kernel

theorem step142253 : Forces 17 181 17 [1,3,0,0,10,12,0,9,0,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e612728f34618830c2),(4,p 0x2141ac20d58d6a8c96941728e610728f34618830c2),(12,p 0x2141ac1cd58d6a8c96941524e610728f34518828c2),(8,p 0x84d6b0b94941320e60e728b24418820c2),(4,p 0x1ad68a4a488e73091c318818c2),(2,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step142254 : Forces 17 181 17 [1,3,16,0,10,12,0,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step142255 : Forces 17 181 17 [1,3,0,16,10,12,0,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x10a0d6106ac735464c4a0b94730939441c834618830c2),(416,p 0x8506b0735664b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142256 : Forces 17 181 17 [1,3,0,0,10,12,16,9,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step142257 : Forces 17 181 17 [1,3,0,0,10,12,0,9,16,8,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step142258 : Forces 17 181 17 [1,3,0,0,10,12,0,9,0,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112459 : Forces 17 181 16 [1,3,0,0,10,12,0,9,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142254⟩, step142255⟩, True.intro⟩, True.intro⟩, step142256⟩, True.intro⟩, step142257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112460 : Forces 17 181 16 [1,3,0,0,10,12,0,9,0,8,0,14,15,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x8505a8c98941728e612728f34618830c2),(51,p 0x84d5a8c96941728e610728f34618830c2),(100,p 0x7cc5a8c96941724e610728f34518828c2),(244,p 0x74c5a8c96941524e610728f34518828c2),(99,p 0x74c5a8c96941524e610728f2c518828c2),(300,p 0x64c5a8b94941320e60e728d24418820c2),(191,p 0x325ad45494a088e730b24318818c2),(4,p 0x325ad45494a088e730b1c318818c2),(4,p 0xc96b50a4a488e730b1c318818c2),(144,p 0xc96b50a4a488e73091c318818c2),(78,p 0x5ad625290e73891c318818c2),(27,p 0xb5ac4a521ce71218c6)] ?_
  decide +kernel

theorem step89784 : Forces 17 181 15 [1,3,0,0,10,12,0,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112455⟩, step112456⟩, True.intro⟩, True.intro⟩, step112457⟩, True.intro⟩, step112458⟩, True.intro⟩, step112459⟩, True.intro⟩, step112460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89785 : Forces 17 181 15 [1,3,0,0,10,12,0,9,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2184e5a8c96941528e612728f34618830c2),(666,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71601 : Forces 17 181 14 [1,3,0,0,10,12,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89779⟩, step89780⟩, True.intro⟩, True.intro⟩, step89781⟩, True.intro⟩, step89782⟩, True.intro⟩, step89783⟩, step89784⟩, step89785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53354 : Forces 17 181 13 [1,3,0,0,10,12,0,9,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71601
  decide +kernel

theorem step89786 : Forces 17 181 15 [1,3,0,0,10,0,12,9,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49ca92628f34618830c2),(4,p 0x86184d5a8c96940b49ca90628f34618830c2),(12,p 0x86174d5a8c96940a49c990628f34518828c2),(8,p 0x85b64c5a8b94940949c88e628b24418820c2),(4,p 0xdb2c96b50a4a478c62891c318818c2),(2,p 0xdb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step89787 : Forces 17 181 15 [1,3,14,0,10,0,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1294863182108)] ?_
  decide +kernel

theorem step89788 : Forces 17 181 15 [1,3,0,14,10,0,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x430b662d464b4a0524e4c831439882c518828c2),(370,p 0x430b662d45ca4a0524e44831439882c518828c2),(370,p 0x64b5ac318c)] ?_
  decide +kernel

theorem step112461 : Forces 17 181 16 [1,3,0,0,10,14,12,9,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step112462 : Forces 17 181 16 [1,3,15,0,10,14,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step112463 : Forces 17 181 16 [1,3,0,15,10,14,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x10c309ab519312816938a4984a4a34618830c2),(1,p 0x430b262d45ca4a0524e2c518828c2)] ?_
  decide +kernel

theorem step112464 : Forces 17 181 16 [1,3,0,0,10,14,12,9,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step142259 : Forces 17 181 17 [1,3,0,0,10,14,12,9,0,8,15,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142260 : Forces 17 181 17 [1,3,16,0,10,14,12,9,0,8,15,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step142261 : Forces 17 181 17 [1,3,0,16,10,14,12,9,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step142262 : Forces 17 181 17 [1,3,0,0,10,14,12,9,16,8,15,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step165434 : Forces 17 181 18 [1,3,0,0,10,14,12,9,0,8,15,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165435 : Forces 17 181 18 [1,3,17,0,10,14,12,9,0,8,15,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165436 : Forces 17 181 18 [1,3,0,17,10,14,12,9,0,8,15,16,0,6,5,2] [] Required := by
  refine priced 10002 [(208,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(417,p 0x10a0d60d6acb96940a49c4a4c2c518828c2),(417,p 0x4283585cb4a0524e2c518828c2)] ?_
  decide +kernel

theorem step165437 : Forces 17 181 18 [1,3,0,0,10,14,12,9,17,8,15,16,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165438 : Forces 17 181 18 [1,3,0,0,10,14,12,9,0,8,15,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step142263 : Forces 17 181 17 [1,3,0,0,10,14,12,9,0,8,15,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165435⟩, step165436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142264 : Forces 17 181 17 [1,3,0,0,10,14,12,9,0,8,15,0,16,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x85062c731464b4a05a4e292612929134618830c2),(2,p 0xc630a92940b1c318818c2),(1,p 0x318c1294891c318818c2)] ?_
  decide +kernel

theorem step112465 : Forces 17 181 16 [1,3,0,0,10,14,12,9,0,8,15,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142260⟩, step142261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142262⟩, True.intro⟩, True.intro⟩, step142263⟩, step142264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142265 : Forces 17 181 17 [1,3,0,0,10,14,12,9,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142266 : Forces 17 181 17 [1,3,16,0,10,14,12,9,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step142267 : Forces 17 181 17 [1,3,0,16,10,14,12,9,0,8,0,15,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step142268 : Forces 17 181 17 [1,3,0,0,10,14,12,9,16,8,0,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step142269 : Forces 17 181 17 [1,3,0,0,10,14,12,9,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step142270 : Forces 17 181 17 [1,3,0,0,10,14,12,9,0,8,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d464c4a05a4e292612928f34618830c2),(51,p 0x21356a325a502d2714930f34618830c2),(100,p 0x1f316a325a502d2712930f34518828c2),(244,p 0x1d316a325a50292712930f34518828c2),(99,p 0x1d316a325a50292712930f2c518828c2),(300,p 0xc98b517292812938d24418820c2),(191,p 0x64b5a8a92940b24318818c2),(4,p 0x64b5a8a92940b1c318818c2),(4,p 0x192d6a14948b1c318818c2),(144,p 0x192d6a1494891c318818c2),(78,p 0x2d6b1294891c318818c2),(27,p 0x5ad625291218c6)] ?_
  decide +kernel

theorem step112466 : Forces 17 181 16 [1,3,0,0,10,14,12,9,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step142265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142266⟩, step142267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142268⟩, True.intro⟩, step142269⟩, True.intro⟩, step142270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112467 : Forces 17 181 16 [1,3,0,0,10,14,12,9,0,8,0,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89789 : Forces 17 181 15 [1,3,0,0,10,14,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112462⟩, step112463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112464⟩, True.intro⟩, step112465⟩, step112466⟩, step112467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89790 : Forces 17 181 15 [1,3,0,0,10,0,12,9,14,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(870,p 0x2185b316a18b48b5a0990628f2c518828c2),(144,p 0x10bac98b50b5a488e628b24418820c2),(145,p 0x10b6c96b50b5a478e628b1c318818c2),(290,p 0x7595cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step112468 : Forces 17 181 16 [1,3,0,0,10,0,12,9,0,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step112469 : Forces 17 181 16 [1,3,15,0,10,0,12,9,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1294863182108)] ?_
  decide +kernel

theorem step112470 : Forces 17 181 16 [1,3,0,15,10,0,12,9,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c63145cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step142271 : Forces 17 181 17 [1,3,0,0,10,15,12,9,0,8,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step142272 : Forces 17 181 17 [1,3,16,0,10,15,12,9,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step142273 : Forces 17 181 17 [1,3,0,16,10,15,12,9,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x4309ac58c628c96940a49c4a4c2c518828c2),(555,p 0x2184d62c63145cb4a0524e2c518828c2)] ?_
  decide +kernel

theorem step142274 : Forces 17 181 17 [1,3,0,0,10,15,12,9,16,8,14,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step165439 : Forces 17 181 18 [1,3,0,0,10,15,12,9,0,8,14,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165440 : Forces 17 181 18 [1,3,17,0,10,15,12,9,0,8,14,16,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165441 : Forces 17 181 18 [1,3,0,17,10,15,12,9,0,8,14,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step165442 : Forces 17 181 18 [1,3,0,0,10,15,12,9,17,8,14,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step165443 : Forces 17 181 18 [1,3,0,0,10,15,12,9,0,8,14,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step142275 : Forces 17 181 17 [1,3,0,0,10,15,12,9,0,8,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step165439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165440⟩, step165441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142276 : Forces 17 181 17 [1,3,0,0,10,15,12,9,0,8,14,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step112471 : Forces 17 181 16 [1,3,0,0,10,15,12,9,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step142271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142272⟩, step142273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142274⟩, True.intro⟩, True.intro⟩, step142275⟩, step142276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112472 : Forces 17 181 16 [1,3,0,0,10,0,12,9,15,8,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x861398b1ac50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step142277 : Forces 17 181 17 [1,3,0,0,10,0,12,9,0,8,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step142278 : Forces 17 181 17 [1,3,16,0,10,0,12,9,0,8,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step142279 : Forces 17 181 17 [1,3,0,16,10,0,12,9,0,8,14,15,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(555,p 0x8506b06b565cb4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step142280 : Forces 17 181 17 [1,3,0,0,10,16,12,9,0,8,14,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step142281 : Forces 17 181 17 [1,3,0,0,10,0,12,9,16,8,14,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step142282 : Forces 17 181 17 [1,3,0,0,10,0,12,9,0,8,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112473 : Forces 17 181 16 [1,3,0,0,10,0,12,9,0,8,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step142277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142278⟩, step142279⟩, True.intro⟩, step142280⟩, True.intro⟩, True.intro⟩, step142281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112474 : Forces 17 181 16 [1,3,0,0,10,0,12,9,0,8,14,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89791 : Forces 17 181 15 [1,3,0,0,10,0,12,9,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step112468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112469⟩, step112470⟩, True.intro⟩, step112471⟩, True.intro⟩, True.intro⟩, step112472⟩, True.intro⟩, True.intro⟩, step112473⟩, step112474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112475 : Forces 17 181 16 [1,3,0,0,10,0,12,9,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112476 : Forces 17 181 16 [1,3,15,0,10,0,12,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112477 : Forces 17 181 16 [1,3,0,15,10,0,12,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(555,p 0x2141ac3662d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step142283 : Forces 17 181 17 [1,3,0,0,10,15,12,9,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142284 : Forces 17 181 17 [1,3,16,0,10,15,12,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step142285 : Forces 17 181 17 [1,3,0,16,10,15,12,9,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x42835874d5a8c96940a49c4a4c34518828c2),(527,p 0x42835864c5a8b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step142286 : Forces 17 181 17 [1,3,0,0,10,15,12,9,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step165444 : Forces 17 181 18 [1,3,0,0,10,15,12,9,0,8,16,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165445 : Forces 17 181 18 [1,3,17,0,10,15,12,9,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165446 : Forces 17 181 18 [1,3,0,17,10,15,12,9,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 27 ?_
  decide +kernel

theorem step165447 : Forces 17 181 18 [1,3,0,0,10,15,12,9,17,8,16,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step165448 : Forces 17 181 18 [1,3,0,0,10,15,12,9,0,8,16,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step142287 : Forces 17 181 17 [1,3,0,0,10,15,12,9,0,8,16,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step165444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165445⟩, step165446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142288 : Forces 17 181 17 [1,3,0,0,10,15,12,9,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step112478 : Forces 17 181 16 [1,3,0,0,10,15,12,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142284⟩, step142285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142286⟩, True.intro⟩, step142287⟩, True.intro⟩, step142288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112479 : Forces 17 181 16 [1,3,0,0,10,0,12,9,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step142289 : Forces 17 181 17 [1,3,0,0,10,0,12,9,0,8,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49ca92628f34618830c2),(4,p 0x2141ac20d58d6a8c96940b49ca90628f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c990628f34518828c2),(8,p 0x84d6b0b94940949c88e628b24418820c2),(4,p 0x1ad68a4a478c62891c318818c2),(2,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step142290 : Forces 17 181 17 [1,3,16,0,10,0,12,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step142291 : Forces 17 181 17 [1,3,0,16,10,0,12,9,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b06b5664b4a0524e4c831439882c518828c2),(555,p 0x8506b06b565cb4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step142292 : Forces 17 181 17 [1,3,0,0,10,16,12,9,0,8,15,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step142293 : Forces 17 181 17 [1,3,0,0,10,0,12,9,16,8,15,14,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step142294 : Forces 17 181 17 [1,3,0,0,10,0,12,9,0,8,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step112480 : Forces 17 181 16 [1,3,0,0,10,0,12,9,0,8,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step142289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142290⟩, step142291⟩, True.intro⟩, step142292⟩, True.intro⟩, True.intro⟩, step142293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112481 : Forces 17 181 16 [1,3,0,0,10,0,12,9,0,8,0,14,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89792 : Forces 17 181 15 [1,3,0,0,10,0,12,9,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step112475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112476⟩, step112477⟩, True.intro⟩, step112478⟩, True.intro⟩, True.intro⟩, step112479⟩, True.intro⟩, step112480⟩, True.intro⟩, step112481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89793 : Forces 17 181 15 [1,3,0,0,10,0,12,9,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x2174d5a8b96940a49c990628f2c518828c2),(1,p 0xcb25ad454a4a078c628b1c318818c2),(1,p 0x32b96b50a4a478c62891c318818c2)] ?_
  decide +kernel

theorem step71602 : Forces 17 181 14 [1,3,0,0,10,0,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89787⟩, step89788⟩, True.intro⟩, step89789⟩, True.intro⟩, True.intro⟩, step89790⟩, True.intro⟩, step89791⟩, step89792⟩, step89793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53355 : Forces 17 181 13 [1,3,0,0,10,0,12,9,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71602
  decide +kernel

theorem step53356 : Forces 17 181 13 [1,3,0,0,10,0,0,9,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x86184d5a862d231682ea92628f34618830c2),(2,p 0x8616cc5a862d22d682a990628d2c518828c2),(1,p 0x1d6572d6a1e68c628b1c318818c2),(1,p 0xb5ac39ce)] ?_
  decide +kernel

end Pure17L181
