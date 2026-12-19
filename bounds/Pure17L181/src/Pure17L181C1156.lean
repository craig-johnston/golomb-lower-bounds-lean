import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step71927 : Forces 17 181 14 [1,6,4,0,0,8,0,0,0,9,0,12,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b109ab51965728e62678c41862083102),(4,p 0x218506b109ab5195d728e62278c41862083102),(12,p 0x218506b0e9ab5195d524e62278c41852082902),(8,p 0x2184d6b0c98b51755320e61e58841842082102),(4,p 0x84d6b4c96b5154511ce61a2108),(2,p 0x84d6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step71928 : Forces 17 181 14 [1,6,4,13,0,8,0,0,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8caea9273111ca40c51852882942),(769,p 0x85b35ac325ad4553447398314a)] ?_
  decide +kernel

theorem step71929 : Forces 17 181 14 [1,6,4,0,13,8,0,0,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x10c283586cd5a8caea92730839468c41862083102),(417,p 0x426b5a2d6b2689e39cc),(1250,p 0xe9ad68b5ac9a239ce)] ?_
  decide +kernel

theorem step91338 : Forces 17 181 15 [1,6,4,0,0,8,13,0,0,9,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step91339 : Forces 17 181 15 [1,6,4,14,0,8,13,0,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step91340 : Forces 17 181 15 [1,6,4,0,14,8,13,0,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x86141ac366ad4657290714830841478e41862083102),(666,p 0x84d6b45ad64c84202108),(2000,p 0x3a6b5a2d6b264210)] ?_
  decide +kernel

theorem step115457 : Forces 17 181 16 [1,6,4,0,0,8,13,14,0,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step115458 : Forces 17 181 16 [1,6,4,15,0,8,13,14,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step115459 : Forces 17 181 16 [1,6,4,0,15,8,13,14,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x218506b0d9ab5192d2814938a49878e41862083102),(666,p 0x2135ad16b5894a42108),(2000,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step115460 : Forces 17 181 16 [1,6,4,0,0,8,13,14,15,9,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x10c283586cd5a862d22d682278c41862083102),(1905,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step115461 : Forces 17 181 16 [1,6,4,0,0,8,13,14,0,9,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step115462 : Forces 17 181 16 [1,6,4,0,0,8,13,14,0,9,0,12,15,0,3,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step115463 : Forces 17 181 16 [1,6,4,0,0,8,13,14,0,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step91341 : Forces 17 181 15 [1,6,4,0,0,8,13,14,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115458⟩, step115459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115460⟩, True.intro⟩, step115461⟩, True.intro⟩, step115462⟩, step115463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115464 : Forces 17 181 16 [1,6,4,0,0,8,13,0,14,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step115465 : Forces 17 181 16 [1,6,4,15,0,8,13,0,14,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step115466 : Forces 17 181 16 [1,6,4,0,15,8,13,0,14,9,0,12,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step115467 : Forces 17 181 16 [1,6,4,0,0,8,13,15,14,9,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x10c283586cd5a862d22d682278c41862083102),(1905,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step146465 : Forces 17 181 17 [1,6,4,0,0,8,13,0,14,9,15,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e29062678c41862083102),(4,p 0x218506b0835635aa2e5a0e29062278c41862083102),(12,p 0x218506b0735635aa2e520e25062278c41852082902),(8,p 0x86135ac2a4a0e21061e58841842082102),(4,p 0x109ad69121071a2108),(2,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step146466 : Forces 17 181 17 [1,6,4,16,0,8,13,0,14,9,15,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step146467 : Forces 17 181 17 [1,6,4,0,16,8,13,0,14,9,15,12,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step146468 : Forces 17 181 17 [1,6,4,0,0,8,13,16,14,9,15,12,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x218506b06b5635aa2278c41862083102),(1905,p 0x216cd6b06922106)] ?_
  decide +kernel

theorem step168545 : Forces 17 181 18 [1,6,4,0,0,8,13,0,14,9,15,12,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168546 : Forces 17 181 18 [1,6,4,17,0,8,13,0,14,9,15,12,16,0,3,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step168547 : Forces 17 181 18 [1,6,4,0,17,8,13,0,14,9,15,12,16,0,3,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step168548 : Forces 17 181 18 [1,6,4,0,0,8,13,17,14,9,15,12,16,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168549 : Forces 17 181 18 [1,6,4,0,0,8,13,0,14,9,15,12,16,17,3,2] [] Required := by
  refine collision 8 11 12 16 38 ?_
  decide +kernel

theorem step146469 : Forces 17 181 17 [1,6,4,0,0,8,13,0,14,9,15,12,16,0,3,2] [] Required := by
  refine splitGap ?_ step168545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168546⟩, step168547⟩, True.intro⟩, True.intro⟩, step168548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146470 : Forces 17 181 17 [1,6,4,0,0,8,13,0,14,9,15,12,0,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115468 : Forces 17 181 16 [1,6,4,0,0,8,13,0,14,9,15,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146466⟩, step146467⟩, True.intro⟩, True.intro⟩, step146468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146469⟩, step146470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146471 : Forces 17 181 17 [1,6,4,0,0,8,13,0,14,9,0,12,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146472 : Forces 17 181 17 [1,6,4,16,0,8,13,0,14,9,0,12,15,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146473 : Forces 17 181 17 [1,6,4,0,16,8,13,0,14,9,0,12,15,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x2141cd20e61d356a18b497290714830841478c41862083102),(370,p 0x41ce16b5884202108),(1482,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step168550 : Forces 17 181 18 [1,6,4,0,0,8,13,16,14,9,0,12,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step168551 : Forces 17 181 18 [1,6,4,17,0,8,13,16,14,9,0,12,15,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168552 : Forces 17 181 18 [1,6,4,0,17,8,13,16,14,9,0,12,15,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd20e61b356a18b48b5a078c41862083102),(3077,p 0xe7385ad6)] ?_
  decide +kernel

theorem step168553 : Forces 17 181 18 [1,6,4,0,0,8,13,16,14,9,17,12,15,0,3,2] [] Required := by
  refine collision 6 8 10 12 29 ?_
  decide +kernel

theorem step168554 : Forces 17 181 18 [1,6,4,0,0,8,13,16,14,9,0,12,15,17,3,2] [] Required := by
  refine collision 5 8 12 16 37 ?_
  decide +kernel

theorem step146474 : Forces 17 181 17 [1,6,4,0,0,8,13,16,14,9,0,12,15,0,3,2] [] Required := by
  refine splitGap ?_ step168550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168551⟩, step168552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168553⟩, True.intro⟩, True.intro⟩, step168554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168555 : Forces 17 181 18 [1,6,4,0,0,8,13,0,14,9,16,12,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168556 : Forces 17 181 18 [1,6,4,17,0,8,13,0,14,9,16,12,15,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168557 : Forces 17 181 18 [1,6,4,0,17,8,13,0,14,9,16,12,15,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168558 : Forces 17 181 18 [1,6,4,0,0,8,13,17,14,9,16,12,15,0,3,2] [] Required := by
  refine collision 5 9 9 13 52 ?_
  decide +kernel

theorem step168559 : Forces 17 181 18 [1,6,4,0,0,8,13,0,14,9,16,12,15,17,3,2] [] Required := by
  refine collision 9 12 12 16 37 ?_
  decide +kernel

theorem step146475 : Forces 17 181 17 [1,6,4,0,0,8,13,0,14,9,16,12,15,0,3,2] [] Required := by
  refine splitGap ?_ step168555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168556⟩, step168557⟩, True.intro⟩, True.intro⟩, step168558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146476 : Forces 17 181 17 [1,6,4,0,0,8,13,0,14,9,0,12,15,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115469 : Forces 17 181 16 [1,6,4,0,0,8,13,0,14,9,0,12,15,0,3,2] [] Required := by
  refine splitGap ?_ step146471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146472⟩, step146473⟩, True.intro⟩, True.intro⟩, step146474⟩, True.intro⟩, True.intro⟩, step146475⟩, True.intro⟩, True.intro⟩, step146476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115470 : Forces 17 181 16 [1,6,4,0,0,8,13,0,14,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step91342 : Forces 17 181 15 [1,6,4,0,0,8,13,0,14,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115465⟩, step115466⟩, True.intro⟩, True.intro⟩, step115467⟩, True.intro⟩, True.intro⟩, step115468⟩, True.intro⟩, step115469⟩, step115470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91343 : Forces 17 181 15 [1,6,4,0,0,8,13,0,0,9,14,12,0,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x86141ac20d5906a8db25a0e2d062688e41872083902),(208,p 0x10b66b5855321071a48841842082102),(833,p 0x42d9ad61544841c6922106),(209,p 0x109ad69544841c6922106),(625,p 0x35ad264210)] ?_
  decide +kernel

theorem step115471 : Forces 17 181 16 [1,6,4,0,0,8,13,0,0,9,0,12,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step115472 : Forces 17 181 16 [1,6,4,15,0,8,13,0,0,9,0,12,14,0,3,2] [] Required := by
  refine collision 0 4 11 13 26 ?_
  decide +kernel

theorem step115473 : Forces 17 181 16 [1,6,4,0,15,8,13,0,0,9,0,12,14,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x42839a41cc3e6ad4657290714830841478e41862083102),(2143,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step146477 : Forces 17 181 17 [1,6,4,0,0,8,13,15,0,9,0,12,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step146478 : Forces 17 181 17 [1,6,4,16,0,8,13,15,0,9,0,12,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step146479 : Forces 17 181 17 [1,6,4,0,16,8,13,15,0,9,0,12,14,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(1539,p 0x1ee70b5ac4a52)] ?_
  decide +kernel

theorem step168560 : Forces 17 181 18 [1,6,4,0,0,8,13,15,16,9,0,12,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step168561 : Forces 17 181 18 [1,6,4,17,0,8,13,15,16,9,0,12,14,0,3,2] [] Required := by
  refine collision 0 4 6 8 28 ?_
  decide +kernel

theorem step168562 : Forces 17 181 18 [1,6,4,0,17,8,13,15,16,9,0,12,14,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step168563 : Forces 17 181 18 [1,6,4,0,0,8,13,15,16,9,17,12,14,0,3,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step168564 : Forces 17 181 18 [1,6,4,0,0,8,13,15,16,9,0,12,14,17,3,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step146480 : Forces 17 181 17 [1,6,4,0,0,8,13,15,16,9,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step168560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168561⟩, step168562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168563⟩, True.intro⟩, True.intro⟩, step168564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146481 : Forces 17 181 17 [1,6,4,0,0,8,13,15,0,9,16,12,14,0,3,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step146482 : Forces 17 181 17 [1,6,4,0,0,8,13,15,0,9,0,12,14,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115474 : Forces 17 181 16 [1,6,4,0,0,8,13,15,0,9,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step146477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146478⟩, step146479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146480⟩, True.intro⟩, step146481⟩, True.intro⟩, True.intro⟩, step146482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146483 : Forces 17 181 17 [1,6,4,0,0,8,13,0,15,9,0,12,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad43169325a0e29062678c41862083102),(4,p 0x42839a41cc426ad431692e5a0e29062278c41862083102),(12,p 0x42839a41cc3a6ad431692e520e25062278c41852082902),(8,p 0x2141cd3262d42d692a4a0e21061e58841842082102),(4,p 0x10738c96b51121071a2108),(2,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step146484 : Forces 17 181 17 [1,6,4,16,0,8,13,0,15,9,0,12,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step146485 : Forces 17 181 17 [1,6,4,0,16,8,13,0,15,9,0,12,14,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step168565 : Forces 17 181 18 [1,6,4,0,0,8,13,16,15,9,0,12,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e69073109ab50c5a462d02d672678c41862083102),(4,p 0x10a0e69073109ab50c5a45ad02d672278c41862083102),(12,p 0x850734839874d5a862d22d682278c41852082902),(8,p 0x2141cd3262d42d691e58841842082102),(4,p 0x20e7192d6a1a2108),(2,p 0x839c2d6b162108)] ?_
  decide +kernel

theorem step168566 : Forces 17 181 18 [1,6,4,17,0,8,13,16,15,9,0,12,14,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step168567 : Forces 17 181 18 [1,6,4,0,17,8,13,16,15,9,0,12,14,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x2141cd20e61b356a18b48b5a078c41862083102),(3077,p 0xe7385ad6)] ?_
  decide +kernel

theorem step168568 : Forces 17 181 18 [1,6,4,0,0,8,13,16,15,9,17,12,14,0,3,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step168569 : Forces 17 181 18 [1,6,4,0,0,8,13,16,15,9,0,12,14,17,3,2] [] Required := by
  refine collision 7 9 12 14 31 ?_
  decide +kernel

theorem step146486 : Forces 17 181 17 [1,6,4,0,0,8,13,16,15,9,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step168565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168566⟩, step168567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168568⟩, True.intro⟩, True.intro⟩, step168569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168570 : Forces 17 181 18 [1,6,4,0,0,8,13,0,15,9,16,12,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e29062678c41862083102),(4,p 0x850734839841cb2e5a0e29062278c41862083102),(12,p 0x850734839839cb2e520e25062278c41852082902),(8,p 0x2141cd2a4a0e21061e58841842082102),(4,p 0x20e71121071a2108),(2,p 0x839c2108162108)] ?_
  decide +kernel

theorem step168571 : Forces 17 181 18 [1,6,4,17,0,8,13,0,15,9,16,12,14,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step168572 : Forces 17 181 18 [1,6,4,0,17,8,13,0,15,9,16,12,14,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step176227 : Forces 17 181 19 [1,6,4,0,0,8,13,17,15,9,16,12,14,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb2678c41862083102),(4,p 0x850734839841cb2278c41862083102),(12,p 0x850734839839cb2278c41852082902),(8,p 0x2141cd1e58841842082102),(4,p 0x41ce1a2108),(2,p 0x41ce162108)] ?_
  decide +kernel

theorem step176228 : Forces 17 181 19 [1,6,4,18,0,8,13,17,15,9,16,12,14,0,3,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step176229 : Forces 17 181 19 [1,6,4,0,18,8,13,17,15,9,16,12,14,0,3,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step176230 : Forces 17 181 19 [1,6,4,0,0,8,13,17,15,9,16,12,14,18,3,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step168573 : Forces 17 181 18 [1,6,4,0,0,8,13,17,15,9,16,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step176227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176228⟩, step176229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168574 : Forces 17 181 18 [1,6,4,0,0,8,13,0,15,9,16,12,14,17,3,2] [] Required := by
  refine priced 2 [(1,p 0x84206922106)] ?_
  decide +kernel

theorem step146487 : Forces 17 181 17 [1,6,4,0,0,8,13,0,15,9,16,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step168570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168571⟩, step168572⟩, True.intro⟩, True.intro⟩, step168573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146488 : Forces 17 181 17 [1,6,4,0,0,8,13,0,15,9,0,12,14,16,3,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step115475 : Forces 17 181 16 [1,6,4,0,0,8,13,0,15,9,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step146483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146484⟩, step146485⟩, True.intro⟩, True.intro⟩, step146486⟩, True.intro⟩, True.intro⟩, step146487⟩, True.intro⟩, True.intro⟩, step146488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115476 : Forces 17 181 16 [1,6,4,0,0,8,13,0,0,9,15,12,14,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x2141cd20e61072ccae520e29062278c41862083102),(666,p 0x20e71544841c6922106),(1334,p 0x264210)] ?_
  decide +kernel

theorem step115477 : Forces 17 181 16 [1,6,4,0,0,8,13,0,0,9,0,12,14,15,3,2] [] Required := by
  refine priced 10000 [(18,p 0x84e5a8db25a0e29062689041872083902),(114,p 0x84d5a8db25a0e29062678e41872083902),(18,p 0x84d5a8cb25a0e29062678e41872083902),(246,p 0x74d5a8cae520e29062268c41862083102),(13,p 0x74d5a8cae520e25062268c41852082902),(42,p 0x6cc5a8bae4a0e21061e68a41852082902),(505,p 0x6cc5a8baa4a0e21061e58a41842082102),(41,p 0x3262d455321071a58a41842082102),(44,p 0x325ad455321071a58a41842082102),(4,p 0x325ad455321071a48841842082102),(41,p 0x325ad455321071648841842082102),(91,p 0x325ad44d121071648841842082102),(5,p 0x62d64d121071648841842082102),(986,p 0x5ad64c8420294a),(135,p 0x2d6b264210)] ?_
  decide +kernel

theorem step91344 : Forces 17 181 15 [1,6,4,0,0,8,13,0,0,9,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step115471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115472⟩, step115473⟩, True.intro⟩, True.intro⟩, step115474⟩, step115475⟩, True.intro⟩, step115476⟩, True.intro⟩, True.intro⟩, step115477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91345 : Forces 17 181 15 [1,6,4,0,0,8,13,0,0,9,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step71930 : Forces 17 181 14 [1,6,4,0,0,8,13,0,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step91338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91339⟩, step91340⟩, True.intro⟩, True.intro⟩, step91341⟩, step91342⟩, True.intro⟩, step91343⟩, True.intro⟩, step91344⟩, step91345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91346 : Forces 17 181 15 [1,6,4,0,0,8,0,13,0,9,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step91347 : Forces 17 181 15 [1,6,4,14,0,8,0,13,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step91348 : Forces 17 181 15 [1,6,4,0,14,8,0,13,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 10000 [(385,p 0x86141ac426ad464c4a0b94730939478c41862083102),(384,p 0x86141ac366ad464b4a0a92730839478c41862083102),(769,p 0x1f35ad16b5894a439ce),(385,p 0xe9ad68b5ac39ce)] ?_
  decide +kernel

theorem step115478 : Forces 17 181 16 [1,6,4,0,0,8,14,13,0,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step115479 : Forces 17 181 16 [1,6,4,15,0,8,14,13,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step115480 : Forces 17 181 16 [1,6,4,0,15,8,14,13,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x218506b0d9ab5192d2814938a49878e41862083102),(666,p 0x2135ad16b5894a42108),(2000,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step115481 : Forces 17 181 16 [1,6,4,0,0,8,14,13,15,9,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x10c283586cd5a862d22d682278c41862083102),(1905,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step115482 : Forces 17 181 16 [1,6,4,0,0,8,14,13,0,9,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step115483 : Forces 17 181 16 [1,6,4,0,0,8,14,13,0,9,0,12,15,0,3,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step115484 : Forces 17 181 16 [1,6,4,0,0,8,14,13,0,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step91349 : Forces 17 181 15 [1,6,4,0,0,8,14,13,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115479⟩, step115480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115481⟩, True.intro⟩, step115482⟩, True.intro⟩, step115483⟩, step115484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91350 : Forces 17 181 15 [1,6,4,0,0,8,0,13,14,9,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x86141ac366ad4316916b41524e62268c41852082902),(834,p 0x85b35ac325ad44473986922106)] ?_
  decide +kernel

theorem step115485 : Forces 17 181 16 [1,6,4,0,0,8,0,13,0,9,14,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step115486 : Forces 17 181 16 [1,6,4,15,0,8,0,13,0,9,14,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step115487 : Forces 17 181 16 [1,6,4,0,15,8,0,13,0,9,14,12,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step115488 : Forces 17 181 16 [1,6,4,0,0,8,15,13,0,9,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step115489 : Forces 17 181 16 [1,6,4,0,0,8,0,13,15,9,14,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2835835ab1ad51524e62268c41852082902),(834,p 0x10b66b584473986922106)] ?_
  decide +kernel

theorem step146489 : Forces 17 181 17 [1,6,4,0,0,8,0,13,0,9,14,12,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step146490 : Forces 17 181 17 [1,6,4,16,0,8,0,13,0,9,14,12,15,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step146491 : Forces 17 181 17 [1,6,4,0,16,8,0,13,0,9,14,12,15,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a92730839468c41862083102),(1667,p 0x1ce7094a439ce)] ?_
  decide +kernel

theorem step168575 : Forces 17 181 18 [1,6,4,0,0,8,16,13,0,9,14,12,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168576 : Forces 17 181 18 [1,6,4,17,0,8,16,13,0,9,14,12,15,0,3,2] [] Required := by
  refine collision 1 4 11 13 27 ?_
  decide +kernel

theorem step168577 : Forces 17 181 18 [1,6,4,0,17,8,16,13,0,9,14,12,15,0,3,2] [] Required := by
  refine collision 4 7 10 13 41 ?_
  decide +kernel

theorem step168578 : Forces 17 181 18 [1,6,4,0,0,8,16,13,17,9,14,12,15,0,3,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step168579 : Forces 17 181 18 [1,6,4,0,0,8,16,13,0,9,14,12,15,17,3,2] [] Required := by
  refine collision 5 8 12 16 37 ?_
  decide +kernel

theorem step146492 : Forces 17 181 17 [1,6,4,0,0,8,16,13,0,9,14,12,15,0,3,2] [] Required := by
  refine splitGap ?_ step168575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168576⟩, step168577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146493 : Forces 17 181 17 [1,6,4,0,0,8,0,13,16,9,14,12,15,0,3,2] [] Required := by
  refine priced 9999 [(909,p 0x2141cd20e61524e62268c41852082902),(227,p 0x10a0e69120e61a48841842082102),(455,p 0x1ce70739c294a)] ?_
  decide +kernel

theorem step146494 : Forces 17 181 17 [1,6,4,0,0,8,0,13,0,9,14,12,15,16,3,2] [] Required := by
  refine priced 16 [(1,p 0xc96941524e62268c41862083102),(2,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step115490 : Forces 17 181 16 [1,6,4,0,0,8,0,13,0,9,14,12,15,0,3,2] [] Required := by
  refine splitGap ?_ step146489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146490⟩, step146491⟩, True.intro⟩, step146492⟩, True.intro⟩, step146493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115491 : Forces 17 181 16 [1,6,4,0,0,8,0,13,0,9,14,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step91351 : Forces 17 181 15 [1,6,4,0,0,8,0,13,0,9,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115486⟩, step115487⟩, True.intro⟩, step115488⟩, True.intro⟩, step115489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115490⟩, step115491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91352 : Forces 17 181 15 [1,6,4,0,0,8,0,13,0,9,0,12,14,0,3,2] [] Required := by
  refine priced 10002 [(83,p 0x850734839874d5a8c96941524e62268c41862083102),(834,p 0x85073483986cd5a8c96941524e62268c41852082902),(166,p 0x42839a64c5a8a92941120e61a48841842082102),(334,p 0x7b9c2d6b12948739c294a),(666,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step91353 : Forces 17 181 15 [1,6,4,0,0,8,0,13,0,9,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step71931 : Forces 17 181 14 [1,6,4,0,0,8,0,13,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step91346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91347⟩, step91348⟩, True.intro⟩, step91349⟩, True.intro⟩, step91350⟩, True.intro⟩, step91351⟩, True.intro⟩, step91352⟩, step91353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91354 : Forces 17 181 15 [1,6,4,0,0,8,0,0,13,9,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step91355 : Forces 17 181 15 [1,6,4,14,0,8,0,0,13,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step91356 : Forces 17 181 15 [1,6,4,0,14,8,0,0,13,9,0,12,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step91357 : Forces 17 181 15 [1,6,4,0,0,8,14,0,13,9,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step91358 : Forces 17 181 15 [1,6,4,0,0,8,0,14,13,9,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x86141ac366ad4316916b41524e62268c41852082902),(834,p 0x85b35ac325ad44473986922106)] ?_
  decide +kernel

theorem step91359 : Forces 17 181 15 [1,6,4,0,0,8,0,0,13,9,14,12,0,0,3,2] [] Required := by
  refine priced 10002 [(492,p 0x86141ac20d58d6a86b5265728e62678e41862083102),(164,p 0x2184d6b06b5655320e61e58841842082102),(164,p 0x10ba6b584d11ce61a48841842082102),(819,p 0x42d9ad6133c73986922106)] ?_
  decide +kernel

theorem step91360 : Forces 17 181 15 [1,6,4,0,0,8,0,0,13,9,0,12,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x85073483986cd5a862d25d524e61e68c41852082902),(1,p 0xe7385ad644739c294a)] ?_
  decide +kernel

theorem step91361 : Forces 17 181 15 [1,6,4,0,0,8,0,0,13,9,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step71932 : Forces 17 181 14 [1,6,4,0,0,8,0,0,13,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step91354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91355⟩, step91356⟩, True.intro⟩, step91357⟩, step91358⟩, True.intro⟩, True.intro⟩, step91359⟩, True.intro⟩, step91360⟩, step91361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71933 : Forces 17 181 14 [1,6,4,0,0,8,0,0,0,9,13,12,0,0,3,2] [] Required := by
  refine priced 9999 [(294,p 0x10c2835841ab1cd51b65728e62278e41862083102),(294,p 0x10c2835841ab1ad51b65728e62278e41862083102),(588,p 0x10b66b585514473986922106),(295,p 0x426b5a5513c73986922106)] ?_
  decide +kernel

theorem step71934 : Forces 17 181 14 [1,6,4,0,0,8,0,0,0,9,0,12,13,0,3,2] [] Required := by
  refine priced 10000 [(390,p 0x10a0e69073109ab5195d528e62278c41862083102),(389,p 0x10a0e690730d9ab5195d524e62268c41852082902),(260,p 0x84f734c96b5154d11ce61a48841842082102),(519,p 0x39ce16b59344739c294a),(520,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step71935 : Forces 17 181 14 [1,6,4,0,0,8,0,0,0,9,0,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d11ce7162108)] ?_
  decide +kernel

theorem step53982 : Forces 17 181 13 [1,6,4,0,0,8,0,0,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step71927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71928⟩, step71929⟩, True.intro⟩, step71930⟩, step71931⟩, step71932⟩, True.intro⟩, step71933⟩, True.intro⟩, step71934⟩, step71935⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
