import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4882 : Forces 15 137 11 [1,3,0,8,0,6,0,0,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595d524e622394834518828c2),(2,p 0x1d5d755320e61e314824418820c2),(2,p 0x5d5553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4883 : Forces 15 137 11 [1,3,10,8,0,6,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step4884 : Forces 15 137 11 [1,3,0,8,10,6,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step4885 : Forces 15 137 11 [1,3,0,8,0,6,10,0,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step10890 : Forces 15 137 12 [1,3,0,8,0,6,0,10,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10891 : Forces 15 137 12 [1,3,11,8,0,6,0,10,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10892 : Forces 15 137 12 [1,3,0,8,11,6,0,10,0,0,0,9,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d64b4a0a92730939441c834618830c2),(2,p 0x75d64b4a0a92730839439c834518828c2),(1,p 0x75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10893 : Forces 15 137 12 [1,3,0,8,0,6,11,10,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3acaa525025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step20446 : Forces 15 137 13 [1,3,0,8,0,6,0,10,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step20447 : Forces 15 137 13 [1,3,12,8,0,6,0,10,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20448 : Forces 15 137 13 [1,3,0,8,12,6,0,10,11,0,0,9,5,2] [] Required := by
  refine priced 10001 [(645,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2),(322,p 0xa52839ce)] ?_
  decide +kernel

theorem step20449 : Forces 15 137 13 [1,3,0,8,0,6,12,10,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step30361 : Forces 15 137 14 [1,3,0,8,0,6,0,10,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30362 : Forces 15 137 14 [1,3,13,8,0,6,0,10,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30363 : Forces 15 137 14 [1,3,0,8,13,6,0,10,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step30364 : Forces 15 137 14 [1,3,0,8,0,6,13,10,11,12,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step30365 : Forces 15 137 14 [1,3,0,8,0,6,0,10,11,12,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step20450 : Forces 15 137 13 [1,3,0,8,0,6,0,10,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30362⟩, True.intro⟩, step30363⟩, True.intro⟩, step30364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20451 : Forces 15 137 13 [1,3,0,8,0,6,0,10,11,0,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step10894 : Forces 15 137 12 [1,3,0,8,0,6,0,10,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step20446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20447⟩, True.intro⟩, step20448⟩, True.intro⟩, step20449⟩, True.intro⟩, True.intro⟩, step20450⟩, step20451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20452 : Forces 15 137 13 [1,3,0,8,0,6,0,10,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20453 : Forces 15 137 13 [1,3,12,8,0,6,0,10,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20454 : Forces 15 137 13 [1,3,0,8,12,6,0,10,0,11,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step20455 : Forces 15 137 13 [1,3,0,8,0,6,12,10,0,11,0,9,5,2] [] Required := by
  refine priced 10003 [(208,p 0x3a72d474b4a0524e292622414834618830c2),(209,p 0x3a72d464b4a0524e292622414834618830c2),(833,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30366 : Forces 15 137 14 [1,3,0,8,0,6,0,10,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30367 : Forces 15 137 14 [1,3,13,8,0,6,0,10,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30368 : Forces 15 137 14 [1,3,0,8,13,6,0,10,12,11,0,9,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(238,p 0x192d6a2239cc24418820c2),(715,p 0x39ce)] ?_
  decide +kernel

theorem step30369 : Forces 15 137 14 [1,3,0,8,0,6,13,10,12,11,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step30370 : Forces 15 137 14 [1,3,0,8,0,6,0,10,12,11,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step20456 : Forces 15 137 13 [1,3,0,8,0,6,0,10,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30367⟩, True.intro⟩, step30368⟩, True.intro⟩, step30369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20457 : Forces 15 137 13 [1,3,0,8,0,6,0,10,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10895 : Forces 15 137 12 [1,3,0,8,0,6,0,10,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step20452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20453⟩, True.intro⟩, step20454⟩, True.intro⟩, step20455⟩, True.intro⟩, step20456⟩, True.intro⟩, step20457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10896 : Forces 15 137 12 [1,3,0,8,0,6,0,10,0,0,11,9,5,2] [] Required := by
  refine priced 9997 [(376,p 0x3ae98941528e626414834618830c2),(54,p 0x3ab94941324e61e314824418820c2),(269,p 0x32b94941320e61e314824418820c2),(215,p 0x32a94941320e61e314824418820c2),(108,p 0x32a92941320e61e314824418820c2),(53,p 0x2ea92941320e61e314824418820c2),(215,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step4886 : Forces 15 137 11 [1,3,0,8,0,6,0,10,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step10890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10891⟩, True.intro⟩, step10892⟩, True.intro⟩, step10893⟩, True.intro⟩, step10894⟩, step10895⟩, step10896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10897 : Forces 15 137 12 [1,3,0,8,0,6,0,0,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step10898 : Forces 15 137 12 [1,3,11,8,0,6,0,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10899 : Forces 15 137 12 [1,3,0,8,11,6,0,0,10,0,0,9,5,2] [] Required := by
  refine priced 9995 [(312,p 0x75d31492ea92730939441c834618830c2),(313,p 0x75d31492ea92730839439c834518828c2),(312,p 0x75d31492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step20458 : Forces 15 137 13 [1,3,0,8,0,6,11,0,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20459 : Forces 15 137 13 [1,3,12,8,0,6,11,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20460 : Forces 15 137 13 [1,3,0,8,12,6,11,0,10,0,0,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x3ae9aa497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step20461 : Forces 15 137 13 [1,3,0,8,0,6,11,12,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step30371 : Forces 15 137 14 [1,3,0,8,0,6,11,0,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30372 : Forces 15 137 14 [1,3,13,8,0,6,11,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30373 : Forces 15 137 14 [1,3,0,8,13,6,11,0,10,12,0,9,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step30374 : Forces 15 137 14 [1,3,0,8,0,6,11,13,10,12,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e5a872d22d6826414834618830c2),(476,p 0x3a62d42d691e394824418820c2),(715,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30375 : Forces 15 137 14 [1,3,0,8,0,6,11,0,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step20462 : Forces 15 137 13 [1,3,0,8,0,6,11,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30372⟩, True.intro⟩, step30373⟩, True.intro⟩, True.intro⟩, step30374⟩, True.intro⟩, True.intro⟩, step30375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20463 : Forces 15 137 13 [1,3,0,8,0,6,11,0,10,0,12,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e21061e394824418820c2),(1111,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10900 : Forces 15 137 12 [1,3,0,8,0,6,11,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step20458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20459⟩, True.intro⟩, step20460⟩, True.intro⟩, True.intro⟩, step20461⟩, True.intro⟩, step20462⟩, step20463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20464 : Forces 15 137 13 [1,3,0,8,0,6,0,11,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step20465 : Forces 15 137 13 [1,3,12,8,0,6,0,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20466 : Forces 15 137 13 [1,3,0,8,12,6,0,11,10,0,0,9,5,2] [] Required := by
  refine priced 10001 [(645,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2),(322,p 0xa52839ce)] ?_
  decide +kernel

theorem step20467 : Forces 15 137 13 [1,3,0,8,0,6,12,11,10,0,0,9,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3ae9ca48b520528e294626414834618830c2),(476,p 0xeb25a9229481e394824418820c2),(715,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step30376 : Forces 15 137 14 [1,3,0,8,0,6,0,11,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30377 : Forces 15 137 14 [1,3,13,8,0,6,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30378 : Forces 15 137 14 [1,3,0,8,13,6,0,11,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step30379 : Forces 15 137 14 [1,3,0,8,0,6,13,11,10,12,0,9,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(167,p 0x3a62d42d691e314824418820c2),(833,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30380 : Forces 15 137 14 [1,3,0,8,0,6,0,11,10,12,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step20468 : Forces 15 137 13 [1,3,0,8,0,6,0,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step30376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30377⟩, True.intro⟩, step30378⟩, True.intro⟩, step30379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20469 : Forces 15 137 13 [1,3,0,8,0,6,0,11,10,0,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step10901 : Forces 15 137 12 [1,3,0,8,0,6,0,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step20464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20465⟩, True.intro⟩, step20466⟩, True.intro⟩, step20467⟩, True.intro⟩, True.intro⟩, step20468⟩, step20469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20470 : Forces 15 137 13 [1,3,0,8,0,6,0,0,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step20471 : Forces 15 137 13 [1,3,12,8,0,6,0,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20472 : Forces 15 137 13 [1,3,0,8,12,6,0,0,10,11,0,9,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3a72d439692ea94730939441c83c618830c2),(106,p 0x3a72d431692ea92730839439c834618830c2),(213,p 0x3a72d431692ea92730839439c834518828c2),(106,p 0x3a72d42d692a992730739439c834518828c2)] ?_
  decide +kernel

theorem step30381 : Forces 15 137 14 [1,3,0,8,0,6,12,0,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30382 : Forces 15 137 14 [1,3,13,8,0,6,12,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30383 : Forces 15 137 14 [1,3,0,8,13,6,12,0,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38862 : Forces 15 137 16 [1,3,0,8,0,6,12,13,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38863 : Forces 15 137 16 [1,3,15,8,0,6,12,13,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step38864 : Forces 15 137 16 [1,3,0,8,15,6,12,13,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38865 : Forces 15 137 16 [1,3,0,8,0,6,12,13,10,11,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36131 : Forces 15 137 15 [1,3,0,8,0,6,12,13,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38863⟩, True.intro⟩, step38864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30384 : Forces 15 137 14 [1,3,0,8,0,6,12,13,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36131
  decide +kernel

theorem step30385 : Forces 15 137 14 [1,3,0,8,0,6,12,0,10,11,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20473 : Forces 15 137 13 [1,3,0,8,0,6,12,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30382⟩, True.intro⟩, step30383⟩, True.intro⟩, True.intro⟩, step30384⟩, True.intro⟩, True.intro⟩, step30385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30386 : Forces 15 137 14 [1,3,0,8,0,6,0,12,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30387 : Forces 15 137 14 [1,3,13,8,0,6,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30388 : Forces 15 137 14 [1,3,0,8,13,6,0,12,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38866 : Forces 15 137 16 [1,3,0,8,0,6,13,12,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38867 : Forces 15 137 16 [1,3,15,8,0,6,13,12,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step38868 : Forces 15 137 16 [1,3,0,8,15,6,13,12,10,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38869 : Forces 15 137 16 [1,3,0,8,0,6,13,12,10,11,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36132 : Forces 15 137 15 [1,3,0,8,0,6,13,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step38866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38867⟩, True.intro⟩, step38868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30389 : Forces 15 137 14 [1,3,0,8,0,6,13,12,10,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36132
  decide +kernel

theorem step30390 : Forces 15 137 14 [1,3,0,8,0,6,0,12,10,11,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step20474 : Forces 15 137 13 [1,3,0,8,0,6,0,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step30386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30387⟩, True.intro⟩, step30388⟩, True.intro⟩, step30389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20475 : Forces 15 137 13 [1,3,0,8,0,6,0,0,10,11,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step10902 : Forces 15 137 12 [1,3,0,8,0,6,0,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step20470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20471⟩, True.intro⟩, step20472⟩, True.intro⟩, step20473⟩, step20474⟩, True.intro⟩, True.intro⟩, step20475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10903 : Forces 15 137 12 [1,3,0,8,0,6,0,0,10,0,11,9,5,2] [] Required := by
  refine priced 9998 [(93,p 0x3a729265528e626414834618830c2),(277,p 0x3a72925d524e622414834618830c2),(93,p 0x3a629255324e61e394824418820c2),(833,p 0x2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step4887 : Forces 15 137 11 [1,3,0,8,0,6,0,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step10897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10898⟩, True.intro⟩, step10899⟩, True.intro⟩, step10900⟩, step10901⟩, True.intro⟩, step10902⟩, step10903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10904 : Forces 15 137 12 [1,3,0,8,0,6,0,0,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step10905 : Forces 15 137 12 [1,3,11,8,0,6,0,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10906 : Forces 15 137 12 [1,3,0,8,11,6,0,0,0,10,0,9,5,2] [] Required := by
  refine priced 9995 [(312,p 0x74e5a8caea92730839441c834618830c2),(313,p 0x74e5a8caea92730839439c834518828c2),(312,p 0x74e5a8caaa92730839439c834518828c2),(313,p 0x94a439ce)] ?_
  decide +kernel

theorem step20476 : Forces 15 137 13 [1,3,0,8,0,6,11,0,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20477 : Forces 15 137 13 [1,3,12,8,0,6,11,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20478 : Forces 15 137 13 [1,3,0,8,12,6,11,0,0,10,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d396a32a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step20479 : Forces 15 137 13 [1,3,0,8,0,6,11,12,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(208,p 0x3a72d474b4a0524e292622414834618830c2),(209,p 0x3a72d464b4a0524e292622414834618830c2),(833,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30391 : Forces 15 137 14 [1,3,0,8,0,6,11,0,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30392 : Forces 15 137 14 [1,3,13,8,0,6,11,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30393 : Forces 15 137 14 [1,3,0,8,13,6,11,0,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step38870 : Forces 15 137 16 [1,3,0,8,0,6,11,13,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38871 : Forces 15 137 16 [1,3,15,8,0,6,11,13,12,10,0,9,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e3148),(667,p 0xb5ac314a),(2000,p 0x294a)] ?_
  decide +kernel

theorem step38872 : Forces 15 137 16 [1,3,0,8,15,6,11,13,12,10,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb50e5a45ad034618830c2),(1,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step38873 : Forces 15 137 16 [1,3,0,8,0,6,11,13,12,10,15,9,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step36133 : Forces 15 137 15 [1,3,0,8,0,6,11,13,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38871⟩, True.intro⟩, step38872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30394 : Forces 15 137 14 [1,3,0,8,0,6,11,13,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36133
  decide +kernel

theorem step30395 : Forces 15 137 14 [1,3,0,8,0,6,11,0,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step20480 : Forces 15 137 13 [1,3,0,8,0,6,11,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30392⟩, True.intro⟩, step30393⟩, True.intro⟩, True.intro⟩, step30394⟩, True.intro⟩, True.intro⟩, step30395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20481 : Forces 15 137 13 [1,3,0,8,0,6,11,0,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10907 : Forces 15 137 12 [1,3,0,8,0,6,11,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step20476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20477⟩, True.intro⟩, step20478⟩, True.intro⟩, True.intro⟩, step20479⟩, step20480⟩, True.intro⟩, step20481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20482 : Forces 15 137 13 [1,3,0,8,0,6,0,11,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step20483 : Forces 15 137 13 [1,3,12,8,0,6,0,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20484 : Forces 15 137 13 [1,3,0,8,12,6,0,11,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step20485 : Forces 15 137 13 [1,3,0,8,0,6,12,11,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(208,p 0x3a72d474b4a0524e292622414834618830c2),(209,p 0x3a72d464b4a0524e292622414834618830c2),(833,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step30396 : Forces 15 137 14 [1,3,0,8,0,6,0,11,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30397 : Forces 15 137 14 [1,3,13,8,0,6,0,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30398 : Forces 15 137 14 [1,3,0,8,13,6,0,11,12,10,0,9,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(238,p 0x192d6a2239cc24418820c2),(715,p 0x39ce)] ?_
  decide +kernel

theorem step38874 : Forces 15 137 16 [1,3,0,8,0,6,13,11,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38875 : Forces 15 137 16 [1,3,15,8,0,6,13,11,12,10,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step38876 : Forces 15 137 16 [1,3,0,8,15,6,13,11,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step38877 : Forces 15 137 16 [1,3,0,8,0,6,13,11,12,10,15,9,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step36134 : Forces 15 137 15 [1,3,0,8,0,6,13,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38875⟩, True.intro⟩, step38876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30399 : Forces 15 137 14 [1,3,0,8,0,6,13,11,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36134
  decide +kernel

theorem step30400 : Forces 15 137 14 [1,3,0,8,0,6,0,11,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step20486 : Forces 15 137 13 [1,3,0,8,0,6,0,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30397⟩, True.intro⟩, step30398⟩, True.intro⟩, step30399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20487 : Forces 15 137 13 [1,3,0,8,0,6,0,11,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10908 : Forces 15 137 12 [1,3,0,8,0,6,0,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step20482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20483⟩, True.intro⟩, step20484⟩, True.intro⟩, step20485⟩, True.intro⟩, step20486⟩, True.intro⟩, step20487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20488 : Forces 15 137 13 [1,3,0,8,0,6,0,0,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step20489 : Forces 15 137 13 [1,3,12,8,0,6,0,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20490 : Forces 15 137 13 [1,3,0,8,12,6,0,0,11,10,0,9,5,2] [] Required := by
  refine priced 10002 [(426,p 0x3a72d439692ea94730939441c83c618830c2),(106,p 0x3a72d431692ea92730839439c834618830c2),(213,p 0x3a72d431692ea92730839439c834518828c2),(106,p 0x3a72d42d692a992730739439c834518828c2)] ?_
  decide +kernel

theorem step30401 : Forces 15 137 14 [1,3,0,8,0,6,12,0,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30402 : Forces 15 137 14 [1,3,13,8,0,6,12,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30403 : Forces 15 137 14 [1,3,0,8,13,6,12,0,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38878 : Forces 15 137 16 [1,3,0,8,0,6,12,13,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38879 : Forces 15 137 16 [1,3,15,8,0,6,12,13,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step38880 : Forces 15 137 16 [1,3,0,8,15,6,12,13,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38881 : Forces 15 137 16 [1,3,0,8,0,6,12,13,11,10,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36135 : Forces 15 137 15 [1,3,0,8,0,6,12,13,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38879⟩, True.intro⟩, step38880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30404 : Forces 15 137 14 [1,3,0,8,0,6,12,13,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36135
  decide +kernel

theorem step30405 : Forces 15 137 14 [1,3,0,8,0,6,12,0,11,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20491 : Forces 15 137 13 [1,3,0,8,0,6,12,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30402⟩, True.intro⟩, step30403⟩, True.intro⟩, True.intro⟩, step30404⟩, True.intro⟩, True.intro⟩, step30405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30406 : Forces 15 137 14 [1,3,0,8,0,6,0,12,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30407 : Forces 15 137 14 [1,3,13,8,0,6,0,12,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30408 : Forces 15 137 14 [1,3,0,8,13,6,0,12,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38882 : Forces 15 137 16 [1,3,0,8,0,6,13,12,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38883 : Forces 15 137 16 [1,3,15,8,0,6,13,12,11,10,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step38884 : Forces 15 137 16 [1,3,0,8,15,6,13,12,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step38885 : Forces 15 137 16 [1,3,0,8,0,6,13,12,11,10,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step36136 : Forces 15 137 15 [1,3,0,8,0,6,13,12,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step38882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38883⟩, True.intro⟩, step38884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30409 : Forces 15 137 14 [1,3,0,8,0,6,13,12,11,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36136
  decide +kernel

theorem step30410 : Forces 15 137 14 [1,3,0,8,0,6,0,12,11,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step20492 : Forces 15 137 13 [1,3,0,8,0,6,0,12,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step30406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30407⟩, True.intro⟩, step30408⟩, True.intro⟩, step30409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20493 : Forces 15 137 13 [1,3,0,8,0,6,0,0,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step10909 : Forces 15 137 12 [1,3,0,8,0,6,0,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step20488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20489⟩, True.intro⟩, step20490⟩, True.intro⟩, step20491⟩, step20492⟩, True.intro⟩, True.intro⟩, step20493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10910 : Forces 15 137 12 [1,3,0,8,0,6,0,0,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4888 : Forces 15 137 11 [1,3,0,8,0,6,0,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step10904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10905⟩, True.intro⟩, step10906⟩, True.intro⟩, step10907⟩, step10908⟩, step10909⟩, True.intro⟩, step10910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4889 : Forces 15 137 11 [1,3,0,8,0,6,0,0,0,0,10,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x7595d524e622394834518828c2),(1,p 0x5d755320e61e314824418820c2)] ?_
  decide +kernel

theorem step2309 : Forces 15 137 10 [1,3,0,8,0,6,0,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step4882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4883⟩, True.intro⟩, step4884⟩, True.intro⟩, step4885⟩, step4886⟩, step4887⟩, step4888⟩, step4889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
