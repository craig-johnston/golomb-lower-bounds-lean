import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39819 : Forces 14 118 11 [1,6,0,0,9,0,0,4,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step76269 : Forces 14 118 12 [1,6,10,0,9,0,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step76270 : Forces 14 118 12 [1,6,10,11,9,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step156355 : Forces 14 118 14 [1,6,10,0,9,11,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171672 : Forces 14 118 15 [1,6,10,13,9,11,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171673 : Forces 14 118 15 [1,6,10,13,9,11,14,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step171674 : Forces 14 118 15 [1,6,10,13,9,11,0,4,8,14,0,3,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step171675 : Forces 14 118 15 [1,6,10,13,9,11,0,4,8,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156356 : Forces 14 118 14 [1,6,10,13,9,11,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171673⟩, True.intro⟩, True.intro⟩, step171674⟩, step171675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156357 : Forces 14 118 14 [1,6,10,0,9,11,13,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step156358 : Forces 14 118 14 [1,6,10,0,9,11,0,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939478c41852082902),(104,p 0x1b356a1ab48d5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step156359 : Forces 14 118 14 [1,6,10,0,9,11,0,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124109 : Forces 14 118 13 [1,6,10,0,9,11,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156356⟩, True.intro⟩, True.intro⟩, step156357⟩, True.intro⟩, True.intro⟩, step156358⟩, step156359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76271 : Forces 14 118 12 [1,6,10,0,9,11,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124109
  decide +kernel

theorem step76272 : Forces 14 118 12 [1,6,10,0,9,0,11,4,8,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step76273 : Forces 14 118 12 [1,6,10,0,9,0,0,4,8,11,0,3,2] [] Required := by
  refine priced 10005 [(435,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468c41852082902),(869,p 0x3c63182108)] ?_
  decide +kernel

theorem step76274 : Forces 14 118 12 [1,6,10,0,9,0,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39820 : Forces 14 118 11 [1,6,10,0,9,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76270⟩, True.intro⟩, step76271⟩, step76272⟩, True.intro⟩, True.intro⟩, step76273⟩, step76274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76275 : Forces 14 118 12 [1,6,0,10,9,0,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step76276 : Forces 14 118 12 [1,6,11,10,9,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x36d9aa48d520aa6498a1cc40c61863083182),(953,p 0x36a94a48a52099e318a),(476,p 0x1b54a52489a318a)] ?_
  decide +kernel

theorem step76277 : Forces 14 118 12 [1,6,0,10,9,11,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step156360 : Forces 14 118 14 [1,6,0,10,9,0,11,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156361 : Forces 14 118 14 [1,6,13,10,9,0,11,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step156362 : Forces 14 118 14 [1,6,0,10,9,13,11,4,8,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x6db35491aa40a51c528c34618830c2),(2,p 0x36d9aa48c520528e34518828c2),(2,p 0x36529424318818c2)] ?_
  decide +kernel

theorem step156363 : Forces 14 118 14 [1,6,0,10,9,0,11,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156364 : Forces 14 118 14 [1,6,0,10,9,0,11,4,8,0,13,3,2] [] Required := by
  refine priced 10004 [(732,p 0xd9aa48d520528e4c9314418834518828c2),(488,p 0xa528318c24318818c2),(731,p 0x631818c6)] ?_
  decide +kernel

theorem step124110 : Forces 14 118 13 [1,6,0,10,9,0,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156361⟩, True.intro⟩, True.intro⟩, step156362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156363⟩, step156364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76278 : Forces 14 118 12 [1,6,0,10,9,0,11,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124110
  decide +kernel

theorem step76279 : Forces 14 118 12 [1,6,0,10,9,0,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step76280 : Forces 14 118 12 [1,6,0,10,9,0,0,4,8,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35491aa4154c8314398834518828c2),(2308,p 0x3c631818c6)] ?_
  decide +kernel

theorem step39821 : Forces 14 118 11 [1,6,0,10,9,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76276⟩, True.intro⟩, True.intro⟩, step76277⟩, step76278⟩, True.intro⟩, True.intro⟩, step76279⟩, step76280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76281 : Forces 14 118 12 [1,6,0,0,9,10,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step156365 : Forces 14 118 14 [1,6,11,0,9,10,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step156366 : Forces 14 118 14 [1,6,11,13,9,10,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c8),(370,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step156367 : Forces 14 118 14 [1,6,11,0,9,10,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step156368 : Forces 14 118 14 [1,6,11,0,9,10,0,4,8,13,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b356a1ab48d5a0a94730939488c41862083102),(1,p 0x1b356a1ab48d5a0a94730939478c41852082902)] ?_
  decide +kernel

theorem step156369 : Forces 14 118 14 [1,6,11,0,9,10,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124111 : Forces 14 118 13 [1,6,11,0,9,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156366⟩, True.intro⟩, True.intro⟩, step156367⟩, True.intro⟩, True.intro⟩, step156368⟩, step156369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76282 : Forces 14 118 12 [1,6,11,0,9,10,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124111
  decide +kernel

theorem step76283 : Forces 14 118 12 [1,6,0,11,9,10,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step76284 : Forces 14 118 12 [1,6,0,0,9,10,11,4,8,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76285 : Forces 14 118 12 [1,6,0,0,9,10,0,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step76286 : Forces 14 118 12 [1,6,0,0,9,10,0,4,8,0,11,3,2] [] Required := by
  refine priced 10004 [(517,p 0x1b35491aa41524e612729134518828c2),(173,p 0x1b35491aa41524e612728d34518828c2),(1034,p 0x294a10738b1c318818c2)] ?_
  decide +kernel

theorem step39822 : Forces 14 118 11 [1,6,0,0,9,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76282⟩, step76283⟩, True.intro⟩, True.intro⟩, step76284⟩, True.intro⟩, True.intro⟩, step76285⟩, step76286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76287 : Forces 14 118 12 [1,6,0,0,9,0,10,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step76288 : Forces 14 118 12 [1,6,11,0,9,0,10,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a40f18c5162106)] ?_
  decide +kernel

theorem step156370 : Forces 14 118 14 [1,6,0,11,9,0,10,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step156371 : Forces 14 118 14 [1,6,13,11,9,0,10,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step156372 : Forces 14 118 14 [1,6,0,11,9,13,10,4,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step156373 : Forces 14 118 14 [1,6,0,11,9,0,10,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a05ace549314418834518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step156374 : Forces 14 118 14 [1,6,0,11,9,0,10,4,8,0,13,3,2] [] Required := by
  refine priced 10004 [(732,p 0xd9aa48d520528e4c9314418834518828c2),(488,p 0xa528318c24318818c2),(731,p 0x631818c6)] ?_
  decide +kernel

theorem step124112 : Forces 14 118 13 [1,6,0,11,9,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156371⟩, True.intro⟩, True.intro⟩, step156372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156373⟩, step156374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76289 : Forces 14 118 12 [1,6,0,11,9,0,10,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124112
  decide +kernel

theorem step76290 : Forces 14 118 12 [1,6,0,0,9,11,10,4,8,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76291 : Forces 14 118 12 [1,6,0,0,9,0,10,4,8,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76292 : Forces 14 118 12 [1,6,0,0,9,0,10,4,8,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39823 : Forces 14 118 11 [1,6,0,0,9,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76288⟩, step76289⟩, True.intro⟩, step76290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76291⟩, step76292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39824 : Forces 14 118 11 [1,6,0,0,9,0,0,4,8,10,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step39825 : Forces 14 118 11 [1,6,0,0,9,0,0,4,8,0,10,3,2] [] Required := by
  refine priced 9998 [(769,p 0x366a9235482a990628d2c518828c2),(3077,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step21337 : Forces 14 118 10 [1,6,0,0,9,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39820⟩, step39821⟩, True.intro⟩, step39822⟩, step39823⟩, True.intro⟩, True.intro⟩, step39824⟩, step39825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39826 : Forces 14 118 11 [1,6,0,0,0,9,0,4,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step76293 : Forces 14 118 12 [1,6,10,0,0,9,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step156375 : Forces 14 118 14 [1,6,10,11,0,9,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step171676 : Forces 14 118 15 [1,6,10,11,13,9,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171677 : Forces 14 118 15 [1,6,10,11,13,9,14,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step171678 : Forces 14 118 15 [1,6,10,11,13,9,0,4,8,14,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step171679 : Forces 14 118 15 [1,6,10,11,13,9,0,4,8,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156376 : Forces 14 118 14 [1,6,10,11,13,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171677⟩, True.intro⟩, True.intro⟩, step171678⟩, step171679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156377 : Forces 14 118 14 [1,6,10,11,0,9,13,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step156378 : Forces 14 118 14 [1,6,10,11,0,9,0,4,8,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step156379 : Forces 14 118 14 [1,6,10,11,0,9,0,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124113 : Forces 14 118 13 [1,6,10,11,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156376⟩, True.intro⟩, step156377⟩, True.intro⟩, True.intro⟩, step156378⟩, step156379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76294 : Forces 14 118 12 [1,6,10,11,0,9,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124113
  decide +kernel

theorem step156380 : Forces 14 118 14 [1,6,10,0,11,9,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171680 : Forces 14 118 15 [1,6,10,13,11,9,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171681 : Forces 14 118 15 [1,6,10,13,11,9,14,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step171682 : Forces 14 118 15 [1,6,10,13,11,9,0,4,8,14,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939441c8)] ?_
  decide +kernel

theorem step171683 : Forces 14 118 15 [1,6,10,13,11,9,0,4,8,0,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step156381 : Forces 14 118 14 [1,6,10,13,11,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171681⟩, True.intro⟩, True.intro⟩, step171682⟩, step171683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156382 : Forces 14 118 14 [1,6,10,0,11,9,13,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step156383 : Forces 14 118 14 [1,6,10,0,11,9,0,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939468c41852082902)] ?_
  decide +kernel

theorem step156384 : Forces 14 118 14 [1,6,10,0,11,9,0,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step124114 : Forces 14 118 13 [1,6,10,0,11,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156381⟩, True.intro⟩, True.intro⟩, step156382⟩, True.intro⟩, True.intro⟩, step156383⟩, step156384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76295 : Forces 14 118 12 [1,6,10,0,11,9,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124114
  decide +kernel

theorem step76296 : Forces 14 118 12 [1,6,10,0,0,9,11,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0x36d9aa48d520528e29462678e41862083102),(435,p 0xdb2529229481e58841842082102),(869,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step76297 : Forces 14 118 12 [1,6,10,0,0,9,0,4,8,11,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x366ad435691ab41528e62678c41852082902)] ?_
  decide +kernel

theorem step76298 : Forces 14 118 12 [1,6,10,0,0,9,0,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39827 : Forces 14 118 11 [1,6,10,0,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76294⟩, step76295⟩, True.intro⟩, step76296⟩, True.intro⟩, True.intro⟩, step76297⟩, step76298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76299 : Forces 14 118 12 [1,6,0,10,0,9,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step156385 : Forces 14 118 14 [1,6,11,10,0,9,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step171684 : Forces 14 118 15 [1,6,11,10,13,9,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171685 : Forces 14 118 15 [1,6,11,10,13,9,14,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171686 : Forces 14 118 15 [1,6,11,10,13,9,0,4,8,14,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step171687 : Forces 14 118 15 [1,6,11,10,13,9,0,4,8,0,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step156386 : Forces 14 118 14 [1,6,11,10,13,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171685⟩, True.intro⟩, True.intro⟩, step171686⟩, step171687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156387 : Forces 14 118 14 [1,6,11,10,0,9,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step156388 : Forces 14 118 14 [1,6,11,10,0,9,0,4,8,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step156389 : Forces 14 118 14 [1,6,11,10,0,9,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124115 : Forces 14 118 13 [1,6,11,10,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156386⟩, True.intro⟩, step156387⟩, True.intro⟩, True.intro⟩, step156388⟩, step156389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76300 : Forces 14 118 12 [1,6,11,10,0,9,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124115
  decide +kernel

theorem step76301 : Forces 14 118 12 [1,6,0,10,11,9,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step76302 : Forces 14 118 12 [1,6,0,10,0,9,11,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(96,p 0x36d9aa48d520628e294626494834618830c2),(385,p 0x36d9aa48d5205a8e294626414834518828c2),(192,p 0xdae529229481a294824418820c2),(962,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step76303 : Forces 14 118 12 [1,6,0,10,0,9,0,4,8,11,0,3,2] [] Required := by
  refine priced 10000 [(429,p 0x366ad435691ab41528e626414834618830c2),(142,p 0x366ad435691ab41528e622394834518828c2),(286,p 0xd9ab51320e61a314824418820c2),(286,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step156390 : Forces 14 118 14 [1,6,0,10,0,9,0,4,8,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179783 : Forces 14 118 16 [1,6,13,10,0,9,0,4,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step186180 : Forces 14 118 18 [1,6,13,10,15,9,0,4,8,0,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step186181 : Forces 14 118 18 [1,6,13,10,15,9,17,4,8,0,11,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step186182 : Forces 14 118 18 [1,6,13,10,15,9,0,4,8,17,11,3,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step184317 : Forces 14 118 17 [1,6,13,10,15,9,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step186180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186181⟩, True.intro⟩, True.intro⟩, step186182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179784 : Forces 14 118 16 [1,6,13,10,15,9,0,4,8,0,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184317
  decide +kernel

theorem step179785 : Forces 14 118 16 [1,6,13,10,0,9,15,4,8,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step179786 : Forces 14 118 16 [1,6,13,10,0,9,0,4,8,15,11,3,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step171688 : Forces 14 118 15 [1,6,13,10,0,9,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179784⟩, True.intro⟩, step179785⟩, True.intro⟩, True.intro⟩, step179786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156391 : Forces 14 118 14 [1,6,13,10,0,9,0,4,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171688
  decide +kernel

theorem step179787 : Forces 14 118 16 [1,6,0,10,13,9,0,4,8,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179788 : Forces 14 118 16 [1,6,15,10,13,9,0,4,8,0,11,3,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step179789 : Forces 14 118 16 [1,6,0,10,13,9,15,4,8,0,11,3,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa48d520528e34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step179790 : Forces 14 118 16 [1,6,0,10,13,9,0,4,8,15,11,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step171689 : Forces 14 118 15 [1,6,0,10,13,9,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step179787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179789⟩, True.intro⟩, True.intro⟩, step179790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156392 : Forces 14 118 14 [1,6,0,10,13,9,0,4,8,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171689
  decide +kernel

theorem step156393 : Forces 14 118 14 [1,6,0,10,0,9,13,4,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step156394 : Forces 14 118 14 [1,6,0,10,0,9,0,4,8,13,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step124116 : Forces 14 118 13 [1,6,0,10,0,9,0,4,8,0,11,3,2] [] Required := by
  refine splitGap ?_ step156390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156391⟩, True.intro⟩, step156392⟩, True.intro⟩, step156393⟩, True.intro⟩, True.intro⟩, step156394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76304 : Forces 14 118 12 [1,6,0,10,0,9,0,4,8,0,11,3,2] [] Required := by
  refine advance 7 9 ?_ step124116
  decide +kernel

theorem step39828 : Forces 14 118 11 [1,6,0,10,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76300⟩, True.intro⟩, step76301⟩, True.intro⟩, step76302⟩, True.intro⟩, True.intro⟩, step76303⟩, step76304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76305 : Forces 14 118 12 [1,6,0,0,10,9,0,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step156395 : Forces 14 118 14 [1,6,11,0,10,9,0,4,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step171690 : Forces 14 118 15 [1,6,11,13,10,9,0,4,8,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step171691 : Forces 14 118 15 [1,6,11,13,10,9,14,4,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step171692 : Forces 14 118 15 [1,6,11,13,10,9,0,4,8,14,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939441c8)] ?_
  decide +kernel

theorem step171693 : Forces 14 118 15 [1,6,11,13,10,9,0,4,8,0,14,3,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step156396 : Forces 14 118 14 [1,6,11,13,10,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step171690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171691⟩, True.intro⟩, True.intro⟩, step171692⟩, step171693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156397 : Forces 14 118 14 [1,6,11,0,10,9,13,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step156398 : Forces 14 118 14 [1,6,11,0,10,9,0,4,8,13,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x1b356a1ab48d5a0a94730939488c41862083102),(416,p 0x1b356a1ab48d5a0a94730939468c41852082902)] ?_
  decide +kernel

theorem step156399 : Forces 14 118 14 [1,6,11,0,10,9,0,4,8,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step124117 : Forces 14 118 13 [1,6,11,0,10,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step156395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156396⟩, True.intro⟩, True.intro⟩, step156397⟩, True.intro⟩, True.intro⟩, step156398⟩, step156399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76306 : Forces 14 118 12 [1,6,11,0,10,9,0,4,8,0,0,3,2] [] Required := by
  refine advance 7 9 ?_ step124117
  decide +kernel

theorem step76307 : Forces 14 118 12 [1,6,0,11,10,9,0,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(370,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step76308 : Forces 14 118 12 [1,6,0,0,10,9,11,4,8,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134518828c2),(1111,p 0x36a94a48b24318818c2)] ?_
  decide +kernel

theorem step76309 : Forces 14 118 12 [1,6,0,0,10,9,0,4,8,11,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step76310 : Forces 14 118 12 [1,6,0,0,10,9,0,4,8,0,11,3,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34518828c2),(370,p 0x294a1073891c318818c2),(1111,p 0x1ce71218c6),(371,p 0x1218c6)] ?_
  decide +kernel

theorem step39829 : Forces 14 118 11 [1,6,0,0,10,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76306⟩, step76307⟩, True.intro⟩, True.intro⟩, step76308⟩, True.intro⟩, True.intro⟩, step76309⟩, step76310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39830 : Forces 14 118 11 [1,6,0,0,0,9,10,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step39831 : Forces 14 118 11 [1,6,0,0,0,9,0,4,8,10,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad235682a51cc4cf34518828c2),(1,p 0x6cd5a86ad235682a51cc44f34518828c2),(1,p 0x1b316a2641cc34b24418820c2)] ?_
  decide +kernel

theorem step39832 : Forces 14 118 11 [1,6,0,0,0,9,0,4,8,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0x366a9235482a49cc44d2c418820c2),(2353,p 0x14a50839c59218c6),(3530,p 0x59218c6)] ?_
  decide +kernel

theorem step21338 : Forces 14 118 10 [1,6,0,0,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39827⟩, step39828⟩, step39829⟩, True.intro⟩, step39830⟩, True.intro⟩, True.intro⟩, step39831⟩, step39832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39833 : Forces 14 118 11 [1,6,0,0,0,0,9,4,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step39834 : Forces 14 118 11 [1,6,10,0,0,0,9,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6d529491e5922106),(3334,p 0xa5286962108)] ?_
  decide +kernel

theorem step76311 : Forces 14 118 12 [1,6,0,10,0,0,9,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step76312 : Forces 14 118 12 [1,6,11,10,0,0,9,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step76313 : Forces 14 118 12 [1,6,0,10,11,0,9,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step76314 : Forces 14 118 12 [1,6,0,10,0,11,9,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(96,p 0x36d9aa48d520628e294626494834618830c2),(385,p 0x36d9aa48d5205a8e294626414834518828c2),(192,p 0xdae529229481a294824418820c2),(962,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step76315 : Forces 14 118 12 [1,6,0,10,0,0,9,4,8,11,0,3,2] [] Required := by
  refine priced 9997 [(508,p 0x1b356a1ab48d5a0aa6414834518828c2),(170,p 0xd9ab50b5a49a231482c518828c2),(339,p 0x6cd5a889a29482c418820c2),(169,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step76316 : Forces 14 118 12 [1,6,0,10,0,0,9,4,8,0,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x1b35491aa40d51c9a6414834518828c2),(2,p 0xa528796294824318818c2),(2,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step39835 : Forces 14 118 11 [1,6,0,10,0,0,9,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76312⟩, True.intro⟩, step76313⟩, step76314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76315⟩, step76316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76317 : Forces 14 118 12 [1,6,0,0,10,0,9,4,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step76318 : Forces 14 118 12 [1,6,11,0,10,0,9,4,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6d5294914a40f18c5162106)] ?_
  decide +kernel

theorem step76319 : Forces 14 118 12 [1,6,0,11,10,0,9,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step76320 : Forces 14 118 12 [1,6,0,0,10,11,9,4,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step76321 : Forces 14 118 12 [1,6,0,0,10,0,9,4,8,11,0,3,2] [] Required := by
  refine priced 9999 [(638,p 0x1b356a1ab48d5a0a92629134518828c2),(213,p 0x1b356a1ab48c5a0990628d2c518828c2),(426,p 0x1218c6)] ?_
  decide +kernel

theorem step76322 : Forces 14 118 12 [1,6,0,0,10,0,9,4,8,0,11,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51ca92629134518828c2),(1667,p 0x294a0e630b1c318818c2),(238,p 0x52941cc61218c6),(714,p 0x2108)] ?_
  decide +kernel

theorem step39836 : Forces 14 118 11 [1,6,0,0,10,0,9,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step76317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76318⟩, step76319⟩, True.intro⟩, step76320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76321⟩, step76322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39837 : Forces 14 118 11 [1,6,0,0,0,10,9,4,8,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35491aa40a51c528c4d134518828c2),(416,p 0x1b6ca52452903cd24418820c2),(834,p 0xdaa529234b24318818c2)] ?_
  decide +kernel

theorem step39838 : Forces 14 118 11 [1,6,0,0,0,0,9,4,8,10,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x6cd5a86ad235681ab3954d134518828c2),(232,p 0x1b356a1ab4954cf2c518828c2),(233,p 0x1b356a16b49344b2c418820c2),(465,p 0xd9ab5133cb24418820c2),(1163,p 0x59218c6)] ?_
  decide +kernel

theorem step39839 : Forces 14 118 11 [1,6,0,0,0,0,9,4,8,0,10,3,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step21339 : Forces 14 118 10 [1,6,0,0,0,0,9,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step39833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39834⟩, step39835⟩, step39836⟩, step39837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39838⟩, step39839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21340 : Forces 14 118 10 [1,6,0,0,0,0,0,4,8,9,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step21341 : Forces 14 118 10 [1,6,0,0,0,0,0,4,8,0,9,3,2] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step21342 : Forces 14 118 10 [1,6,0,0,0,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
