import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11541 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11542 : Forces 15 137 12 [1,3,11,0,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d464b4a0a92730839478c41862083102),(517,p 0x7572d6a2a4a504473982108)] ?_
  decide +kernel

theorem step11543 : Forces 15 137 12 [1,3,0,11,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step11544 : Forces 15 137 12 [1,3,0,0,10,6,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11545 : Forces 15 137 12 [1,3,0,0,10,6,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0xeba72d4396918b41728e612728f34618830c2),(371,p 0xeba72d4316916b41524e612728f34618830c2),(370,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step21392 : Forces 15 137 13 [1,3,0,0,10,6,0,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21393 : Forces 15 137 13 [1,3,12,0,10,6,0,9,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step21394 : Forces 15 137 13 [1,3,0,12,10,6,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30836 : Forces 15 137 14 [1,3,0,0,10,6,12,9,0,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a7316398a325a50292712930f34518828c2),(2,p 0xe9cc597292812938d24418820c2),(2,p 0xe630a9294091c318818c2)] ?_
  decide +kernel

theorem step30837 : Forces 15 137 14 [1,3,13,0,10,6,12,9,0,8,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step30838 : Forces 15 137 14 [1,3,0,13,10,6,12,9,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(75,p 0x1d398b1cc51d2d2814938a4984a4a3c618830c2),(18,p 0x1d398b1cc5192d2814938a4984a4a34618830c2),(75,p 0x1d398b1cc5192d281493894984a4a34618830c2),(38,p 0x1d398b1cc5192d281493894984a4a34518828c2),(542,p 0xe9cc58e628c96940a49c4a4c34518828c2),(74,p 0xe9cc58e628c96940949c4a4c34518828c2),(38,p 0x74e62cb92940949c4a4c24318818c2),(37,p 0x1d318b2a4a501c318818c2),(262,p 0x398c2a4a501c318818c2),(37,p 0x398c264a501c318818c2),(150,p 0x1ac6094a418c6),(56,p 0x18c6094a418c6)] ?_
  decide +kernel

theorem step30839 : Forces 15 137 14 [1,3,0,0,10,6,12,9,13,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30840 : Forces 15 137 14 [1,3,0,0,10,6,12,9,0,8,11,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step21395 : Forces 15 137 13 [1,3,0,0,10,6,12,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step30836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30837⟩, step30838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30839⟩, True.intro⟩, True.intro⟩, step30840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21396 : Forces 15 137 13 [1,3,0,0,10,6,0,9,12,8,11,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21397 : Forces 15 137 13 [1,3,0,0,10,6,0,9,0,8,11,12,5,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step11546 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step21392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21393⟩, step21394⟩, True.intro⟩, True.intro⟩, step21395⟩, True.intro⟩, step21396⟩, True.intro⟩, True.intro⟩, step21397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11547 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step5117 : Forces 15 137 11 [1,3,0,0,10,6,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11542⟩, step11543⟩, True.intro⟩, True.intro⟩, step11544⟩, True.intro⟩, step11545⟩, True.intro⟩, step11546⟩, step11547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11548 : Forces 15 137 12 [1,3,0,0,0,6,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c44f34518828c2),(2,p 0xeba5ad45ca4a04a4e3cd24418820c2),(2,p 0x1d2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21398 : Forces 15 137 13 [1,3,11,0,0,6,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e25262278c41852082902),(2,p 0x75d2d6a2e525025271e68841842082102),(2,p 0xe96b59525281a2108)] ?_
  decide +kernel

theorem step21399 : Forces 15 137 13 [1,3,11,12,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x75d396a2e5a5029271493111ca40c51862883142),(4,p 0x3ac96b51525281a2948),(3,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step21400 : Forces 15 137 13 [1,3,11,0,12,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ae9cb5172d2814938949878c41852082902),(834,p 0xeae5ad45494a02108)] ?_
  decide +kernel

theorem step21401 : Forces 15 137 13 [1,3,11,0,0,6,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xeb25ad42d691e58841842082102),(833,p 0x7572d6a1a2108),(833,p 0x192d6b1a2108)] ?_
  decide +kernel

theorem step30841 : Forces 15 137 14 [1,3,11,0,0,6,10,9,0,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30842 : Forces 15 137 14 [1,3,11,13,0,6,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 10003 [(444,p 0x3a7316398a325a502d271493111ca40c51862883142),(223,p 0x3a7316398a2e5a5029271293111ca40c51852882942),(889,p 0x3a63165494a0314a)] ?_
  decide +kernel

theorem step30843 : Forces 15 137 14 [1,3,11,0,13,6,10,9,0,8,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step30844 : Forces 15 137 14 [1,3,11,0,0,6,10,9,13,8,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step30845 : Forces 15 137 14 [1,3,11,0,0,6,10,9,0,8,12,13,5,2] [] Required := by
  refine collision 9 11 11 14 20 ?_
  decide +kernel

theorem step21402 : Forces 15 137 13 [1,3,11,0,0,6,10,9,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step30841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30842⟩, step30843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30844⟩, True.intro⟩, True.intro⟩, step30845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21403 : Forces 15 137 13 [1,3,11,0,0,6,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11549 : Forces 15 137 12 [1,3,11,0,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21399⟩, step21400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21401⟩, True.intro⟩, step21402⟩, step21403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21404 : Forces 15 137 13 [1,3,0,11,0,6,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step21405 : Forces 15 137 13 [1,3,12,11,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21406 : Forces 15 137 13 [1,3,0,11,12,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(81,p 0x3ae9cb51d312814938a4984a4a34618830c2),(244,p 0x3ae9cb51b312814938a4984a4a34618830c2),(163,p 0x3ae9cb5192d2814938a4984a4a34618830c2),(122,p 0x1d74e5a8b96940949c4a4c34418820c2),(122,p 0x1d74c5a8a94940949c4a4c24418820c2),(244,p 0x75d2d6a2a525024418820c2),(244,p 0x7592d6a2a4a5024318818c2)] ?_
  decide +kernel

theorem step21407 : Forces 15 137 13 [1,3,0,11,0,6,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step21408 : Forces 15 137 13 [1,3,0,11,0,6,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21409 : Forces 15 137 13 [1,3,0,11,0,6,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step11550 : Forces 15 137 12 [1,3,0,11,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21405⟩, True.intro⟩, step21406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21407⟩, True.intro⟩, step21408⟩, step21409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11551 : Forces 15 137 12 [1,3,0,0,11,6,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step11552 : Forces 15 137 12 [1,3,0,0,0,6,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step11553 : Forces 15 137 12 [1,3,0,0,0,6,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step11554 : Forces 15 137 12 [1,3,0,0,0,6,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5118 : Forces 15 137 11 [1,3,0,0,0,6,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11549⟩, step11550⟩, step11551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11552⟩, True.intro⟩, step11553⟩, step11554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11555 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11556 : Forces 15 137 12 [1,3,11,0,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0xeba72d4396918b41728e62678c41862083102),(357,p 0xeba72d4356916b41528e62278c41862083102),(119,p 0x7592d6a16b49120e61a58841842082102),(834,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step21410 : Forces 15 137 13 [1,3,0,11,0,6,0,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21411 : Forces 15 137 13 [1,3,12,11,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step21412 : Forces 15 137 13 [1,3,0,11,12,6,0,9,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step21413 : Forces 15 137 13 [1,3,0,11,0,6,12,9,10,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step21414 : Forces 15 137 13 [1,3,0,11,0,6,0,9,10,8,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21415 : Forces 15 137 13 [1,3,0,11,0,6,0,9,10,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11557 : Forces 15 137 12 [1,3,0,11,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21411⟩, True.intro⟩, step21412⟩, True.intro⟩, step21413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21414⟩, step21415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11558 : Forces 15 137 12 [1,3,0,0,11,6,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0xeba72d4396918b41728e612728f34618830c2),(371,p 0xeba72d4316916b41524e612728f34618830c2),(370,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step11559 : Forces 15 137 12 [1,3,0,0,0,6,11,9,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step11560 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,8,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step11561 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,8,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5119 : Forces 15 137 11 [1,3,0,0,0,6,0,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11556⟩, step11557⟩, step11558⟩, True.intro⟩, step11559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11560⟩, step11561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11562 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d282a49cc44f34518828c2),(2,p 0xe9cc59729282641cc3cd24418820c2),(2,p 0x1cc61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step21416 : Forces 15 137 13 [1,3,11,0,0,6,0,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step21417 : Forces 15 137 13 [1,3,11,12,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x74e62c73145cb4a0a9473111ca40c51862883142),(435,p 0x74e62cb94941120e61a3148),(869,p 0x74c62ca94941120e61a2948)] ?_
  decide +kernel

theorem step21418 : Forces 15 137 13 [1,3,11,0,12,6,0,9,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step21419 : Forces 15 137 13 [1,3,11,0,0,6,12,9,0,8,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step21420 : Forces 15 137 13 [1,3,11,0,0,6,0,9,12,8,10,0,5,2] [] Required := by
  refine priced 10005 [(636,p 0x74e62c7314398918c41728e62678c41862083102),(84,p 0x1d398b18c51320e61a58841842082102),(170,p 0xe98c59320e61a58841842082102),(85,p 0xe98c59120e61a58841842082102),(42,p 0x1cc6111ce61a2108)] ?_
  decide +kernel

theorem step21421 : Forces 15 137 13 [1,3,11,0,0,6,0,9,0,8,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step11563 : Forces 15 137 12 [1,3,11,0,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step21416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21417⟩, step21418⟩, True.intro⟩, step21419⟩, True.intro⟩, step21420⟩, True.intro⟩, True.intro⟩, step21421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11564 : Forces 15 137 12 [1,3,0,11,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc58e628c96941528e622394834618828c2),(1,p 0xe9cc58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step21422 : Forces 15 137 13 [1,3,0,0,11,6,0,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step30846 : Forces 15 137 14 [1,3,12,0,11,6,0,9,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839478c41852082902),(2,p 0x3a73165ca4a0990730739468841842082102),(2,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step30847 : Forces 15 137 14 [1,3,12,13,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0a92730839439c8),(2,p 0x1d398b2e52504c839839ca),(2,p 0x1cc61525282239cc)] ?_
  decide +kernel

theorem step36264 : Forces 15 137 15 [1,3,12,0,11,6,13,9,0,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1d398b1cc5192d2814938949878c41852082902),(2,p 0x74e62cb94940949c68841842082102),(2,p 0x73185494a02108)] ?_
  decide +kernel

theorem step36265 : Forces 15 137 15 [1,3,12,14,11,6,13,9,0,8,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step36266 : Forces 15 137 15 [1,3,12,0,11,6,13,9,14,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step36267 : Forces 15 137 15 [1,3,12,0,11,6,13,9,0,8,10,14,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step30848 : Forces 15 137 14 [1,3,12,0,11,6,13,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step36264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36266⟩, True.intro⟩, True.intro⟩, step36267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30849 : Forces 15 137 14 [1,3,12,0,11,6,0,9,13,8,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step30850 : Forces 15 137 14 [1,3,12,0,11,6,0,9,0,8,10,13,5,2] [] Required := by
  refine collision 9 11 11 13 18 ?_
  decide +kernel

theorem step21423 : Forces 15 137 13 [1,3,12,0,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step30846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30847⟩, True.intro⟩, True.intro⟩, step30848⟩, True.intro⟩, step30849⟩, True.intro⟩, True.intro⟩, step30850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21424 : Forces 15 137 13 [1,3,0,12,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step21425 : Forces 15 137 13 [1,3,0,0,11,6,12,9,0,8,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step21426 : Forces 15 137 13 [1,3,0,0,11,6,0,9,12,8,10,0,5,2] [] Required := by
  refine priced 10001 [(325,p 0x74e62c731439891cc4172ce614729134618830c2),(82,p 0x74e62c7314398918c41524e610728f34618830c2),(325,p 0x3a7316398a18c49524e610728f34518828c2),(81,p 0x3a7316398a18c49524e610728d34518828c2)] ?_
  decide +kernel

theorem step21427 : Forces 15 137 13 [1,3,0,0,11,6,0,9,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step11565 : Forces 15 137 12 [1,3,0,0,11,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step21422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21423⟩, step21424⟩, True.intro⟩, True.intro⟩, step21425⟩, True.intro⟩, step21426⟩, True.intro⟩, True.intro⟩, step21427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21428 : Forces 15 137 13 [1,3,0,0,0,6,11,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96940a49c4a4c44f34518828c2),(2,p 0x3a73165ca4a04a4e3cd24418820c2),(2,p 0x398c2a4a503491c318818c2)] ?_
  decide +kernel

theorem step30851 : Forces 15 137 14 [1,3,12,0,0,6,11,9,0,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step30852 : Forces 15 137 14 [1,3,12,13,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x3a7316398a325a502d271493111ca40c51862883142),(555,p 0x3a7316358a2e525025271e3148)] ?_
  decide +kernel

theorem step30853 : Forces 15 137 14 [1,3,12,0,13,6,11,9,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a325a502d2714930949478c41862083102),(3,p 0x1ac6094a42108)] ?_
  decide +kernel

theorem step30854 : Forces 15 137 14 [1,3,12,0,0,6,11,9,13,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62c731431892278c41852082902),(2,p 0x1d398b1e68841842082102),(2,p 0x398c1a2108)] ?_
  decide +kernel

theorem step30855 : Forces 15 137 14 [1,3,12,0,0,6,11,9,0,8,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step21429 : Forces 15 137 13 [1,3,12,0,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step30851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30852⟩, step30853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30854⟩, True.intro⟩, True.intro⟩, step30855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21430 : Forces 15 137 13 [1,3,0,12,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c73145cb4a0524e292622394834518828c2),(1,p 0x3a7316318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step21431 : Forces 15 137 13 [1,3,0,0,12,6,11,9,0,8,10,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step21432 : Forces 15 137 13 [1,3,0,0,0,6,11,9,12,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step21433 : Forces 15 137 13 [1,3,0,0,0,6,11,9,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step11566 : Forces 15 137 12 [1,3,0,0,0,6,11,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step21428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21429⟩, step21430⟩, step21431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21432⟩, True.intro⟩, True.intro⟩, step21433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11567 : Forces 15 137 12 [1,3,0,0,0,6,0,9,11,8,10,0,5,2] [] Required := by
  refine priced 20 [(1,p 0xe9cc58e628731231882e51cc4cf34618830c2),(1,p 0x3a7316318a2649cc3cd2c418820c2)] ?_
  decide +kernel

theorem step11568 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,8,10,11,5,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step5120 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step11562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11563⟩, step11564⟩, step11565⟩, True.intro⟩, step11566⟩, True.intro⟩, step11567⟩, True.intro⟩, True.intro⟩, step11568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11569 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11570 : Forces 15 137 12 [1,3,11,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step21434 : Forces 15 137 13 [1,3,0,11,0,6,0,9,0,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21435 : Forces 15 137 13 [1,3,12,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step21436 : Forces 15 137 13 [1,3,0,11,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step30856 : Forces 15 137 14 [1,3,0,11,0,6,12,9,0,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step30857 : Forces 15 137 14 [1,3,13,11,0,6,12,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30858 : Forces 15 137 14 [1,3,0,11,13,6,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step30859 : Forces 15 137 14 [1,3,0,11,0,6,12,9,13,8,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30860 : Forces 15 137 14 [1,3,0,11,0,6,12,9,0,8,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step21437 : Forces 15 137 13 [1,3,0,11,0,6,12,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30857⟩, True.intro⟩, step30858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30859⟩, True.intro⟩, step30860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30861 : Forces 15 137 14 [1,3,0,11,0,6,0,9,12,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30862 : Forces 15 137 14 [1,3,13,11,0,6,0,9,12,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30863 : Forces 15 137 14 [1,3,0,11,13,6,0,9,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(333,p 0x2d6b2239cc1c318818c2),(333,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step36268 : Forces 15 137 15 [1,3,0,11,0,6,13,9,12,8,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36269 : Forces 15 137 15 [1,3,14,11,0,6,13,9,12,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step36270 : Forces 15 137 15 [1,3,0,11,14,6,13,9,12,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step36271 : Forces 15 137 15 [1,3,0,11,0,6,13,9,12,8,14,10,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step30864 : Forces 15 137 14 [1,3,0,11,0,6,13,9,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step36268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36269⟩, True.intro⟩, step36270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30865 : Forces 15 137 14 [1,3,0,11,0,6,0,9,12,8,13,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step21438 : Forces 15 137 13 [1,3,0,11,0,6,0,9,12,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30862⟩, True.intro⟩, step30863⟩, True.intro⟩, step30864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21439 : Forces 15 137 13 [1,3,0,11,0,6,0,9,0,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11571 : Forces 15 137 12 [1,3,0,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step21434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21435⟩, True.intro⟩, step21436⟩, True.intro⟩, step21437⟩, True.intro⟩, step21438⟩, True.intro⟩, step21439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11572 : Forces 15 137 12 [1,3,0,0,11,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step11573 : Forces 15 137 12 [1,3,0,0,0,6,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step21440 : Forces 15 137 13 [1,3,0,0,0,6,0,9,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21441 : Forces 15 137 13 [1,3,12,0,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step30866 : Forces 15 137 14 [1,3,0,12,0,6,0,9,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30867 : Forces 15 137 14 [1,3,13,12,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30868 : Forces 15 137 14 [1,3,0,12,13,6,0,9,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30869 : Forces 15 137 14 [1,3,0,12,0,6,13,9,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step30870 : Forces 15 137 14 [1,3,0,12,0,6,0,9,11,8,13,10,5,2] [] Required := by
  refine collision 7 10 10 13 28 ?_
  decide +kernel

theorem step21442 : Forces 15 137 13 [1,3,0,12,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step30866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30867⟩, True.intro⟩, step30868⟩, True.intro⟩, step30869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21443 : Forces 15 137 13 [1,3,0,0,12,6,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21444 : Forces 15 137 13 [1,3,0,0,0,6,12,9,11,8,0,10,5,2] [] Required := by
  refine priced 10001 [(323,p 0x1d396a1cb48d5a05ace4d134618830c2),(322,p 0xe9cb50c5a45ad044f2c418820c2),(1290,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21445 : Forces 15 137 13 [1,3,0,0,0,6,0,9,11,8,12,10,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step11574 : Forces 15 137 12 [1,3,0,0,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step21440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21441⟩, step21442⟩, step21443⟩, True.intro⟩, step21444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11575 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5121 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step11569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11570⟩, step11571⟩, step11572⟩, True.intro⟩, step11573⟩, True.intro⟩, step11574⟩, True.intro⟩, step11575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5122 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa49cc44f34518828c2),(2,p 0x3ae96b50b5a4aa641cc3cd24418820c2),(2,p 0x74b5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5123 : Forces 15 137 11 [1,3,10,0,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1d74e5a872d25d728e62678c41862083102),(303,p 0x1d74e5a872d25d528e62278c41862083102),(152,p 0xeae5ad44d11ce61a48841842082102),(757,p 0x3ab96b5134473986922106)] ?_
  decide +kernel

theorem step11576 : Forces 15 137 12 [1,3,0,10,0,6,0,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step11577 : Forces 15 137 12 [1,3,11,10,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0xeba72d439692ea9473111ca40c51862883142),(527,p 0x1d64b5a85ad255320e61a3148),(526,p 0x3ab96b5133c7398314a)] ?_
  decide +kernel

theorem step11578 : Forces 15 137 12 [1,3,0,10,11,6,0,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11579 : Forces 15 137 12 [1,3,0,10,0,6,11,0,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step21446 : Forces 15 137 13 [1,3,0,10,0,6,0,11,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21447 : Forces 15 137 13 [1,3,12,10,0,6,0,11,9,8,0,0,5,2] [] Required := by
  refine priced 10003 [(472,p 0x75d396a1ab48b5a0b9473111ca40c51862883142),(94,p 0x7592d6a16b49320e61e3148),(189,p 0x7592d6a16b49320e61a2948),(849,p 0x3ac96b5111ce61a2948),(94,p 0x3ab96b5111ce61a2948)] ?_
  decide +kernel

theorem step21448 : Forces 15 137 13 [1,3,0,10,12,6,0,11,9,8,0,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step21449 : Forces 15 137 13 [1,3,0,10,0,6,12,11,9,8,0,0,5,2] [] Required := by
  refine priced 10002 [(397,p 0x1d74e5a872d22d6826414834618830c2),(555,p 0xeba62d42d691e314824418820c2),(318,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step21450 : Forces 15 137 13 [1,3,0,10,0,6,0,11,9,8,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step21451 : Forces 15 137 13 [1,3,0,10,0,6,0,11,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step11580 : Forces 15 137 12 [1,3,0,10,0,6,0,11,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21447⟩, True.intro⟩, step21448⟩, True.intro⟩, step21449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21450⟩, step21451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11581 : Forces 15 137 12 [1,3,0,10,0,6,0,0,9,8,11,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xe9cc58e62873125d528e622394834618830c2),(555,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step21452 : Forces 15 137 13 [1,3,0,10,0,6,0,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21453 : Forces 15 137 13 [1,3,12,10,0,6,0,0,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step21454 : Forces 15 137 13 [1,3,0,10,12,6,0,0,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21455 : Forces 15 137 13 [1,3,0,10,0,6,12,0,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step30871 : Forces 15 137 14 [1,3,0,10,0,6,0,12,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30872 : Forces 15 137 14 [1,3,13,10,0,6,0,12,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30873 : Forces 15 137 14 [1,3,0,10,13,6,0,12,9,8,0,11,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step36272 : Forces 15 137 15 [1,3,0,10,0,6,13,12,9,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step36273 : Forces 15 137 15 [1,3,14,10,0,6,13,12,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step36274 : Forces 15 137 15 [1,3,0,10,14,6,13,12,9,8,0,11,5,2] [] Required := by
  refine priced 9998 [(556,p 0xe9cb50e5a45ad034618830c2),(277,p 0x74e5a862d234618830c2)] ?_
  decide +kernel

theorem step36275 : Forces 15 137 15 [1,3,0,10,0,6,13,12,9,8,14,11,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step30874 : Forces 15 137 14 [1,3,0,10,0,6,13,12,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step36272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36273⟩, True.intro⟩, step36274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30875 : Forces 15 137 14 [1,3,0,10,0,6,0,12,9,8,13,11,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step21456 : Forces 15 137 13 [1,3,0,10,0,6,0,12,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30872⟩, True.intro⟩, step30873⟩, True.intro⟩, step30874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21457 : Forces 15 137 13 [1,3,0,10,0,6,0,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11582 : Forces 15 137 12 [1,3,0,10,0,6,0,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21453⟩, True.intro⟩, step21454⟩, True.intro⟩, step21455⟩, step21456⟩, True.intro⟩, True.intro⟩, step21457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5124 : Forces 15 137 11 [1,3,0,10,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11577⟩, True.intro⟩, step11578⟩, True.intro⟩, step11579⟩, step11580⟩, True.intro⟩, True.intro⟩, step11581⟩, step11582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5125 : Forces 15 137 11 [1,3,0,0,10,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step11583 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step11584 : Forces 15 137 12 [1,3,11,0,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step21458 : Forces 15 137 13 [1,3,0,11,0,6,10,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step21459 : Forces 15 137 13 [1,3,12,11,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step21460 : Forces 15 137 13 [1,3,0,11,12,6,10,0,9,8,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step21461 : Forces 15 137 13 [1,3,0,11,0,6,10,12,9,8,0,0,5,2] [] Required := by
  refine priced 10002 [(397,p 0x1d74e5a872d22d6826414834618830c2),(555,p 0xeba62d42d691e314824418820c2),(318,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step21462 : Forces 15 137 13 [1,3,0,11,0,6,10,0,9,8,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21463 : Forces 15 137 13 [1,3,0,11,0,6,10,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step11585 : Forces 15 137 12 [1,3,0,11,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21459⟩, True.intro⟩, step21460⟩, True.intro⟩, True.intro⟩, step21461⟩, True.intro⟩, True.intro⟩, step21462⟩, step21463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11586 : Forces 15 137 12 [1,3,0,0,11,6,10,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11587 : Forces 15 137 12 [1,3,0,0,0,6,10,11,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step11588 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,8,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step11589 : Forces 15 137 12 [1,3,0,0,0,6,10,0,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5126 : Forces 15 137 11 [1,3,0,0,0,6,10,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11584⟩, step11585⟩, step11586⟩, True.intro⟩, True.intro⟩, step11587⟩, True.intro⟩, True.intro⟩, step11588⟩, step11589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11590 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11591 : Forces 15 137 12 [1,3,11,0,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0xeba72d4396918b41728e62678c41862083102),(357,p 0xeba72d4356916b41528e62278c41862083102),(119,p 0x7592d6a16b49120e61a58841842082102),(834,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step21464 : Forces 15 137 13 [1,3,0,11,0,6,0,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step21465 : Forces 15 137 13 [1,3,12,11,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step21466 : Forces 15 137 13 [1,3,0,11,12,6,0,10,9,8,0,0,5,2] [] Required := by
  refine priced 9996 [(130,p 0x75d396a1cb48e5a0b96730a39449c834618830c2),(26,p 0x75d396a18b48b5a0a94730939441c834618830c2),(651,p 0x75d396a18b48b5a0a94730839439c834618830c2),(26,p 0x75d316a16b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step21467 : Forces 15 137 13 [1,3,0,11,0,6,12,10,9,8,0,0,5,2] [] Required := by
  refine priced 10002 [(397,p 0x1d74e5a872d22d6826414834618830c2),(555,p 0xeba62d42d691e314824418820c2),(318,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step21468 : Forces 15 137 13 [1,3,0,11,0,6,0,10,9,8,12,0,5,2] [] Required := by
  refine priced 9997 [(88,p 0x74e62c7314398918c4172ce626414834618830c2),(263,p 0x74e62c7314398918c41728e626414834618830c2),(175,p 0x3a7316398a18c49528e622394834618830c2),(614,p 0xe9cc59320e61a314824418820c2)] ?_
  decide +kernel

theorem step21469 : Forces 15 137 13 [1,3,0,11,0,6,0,10,9,8,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step11592 : Forces 15 137 12 [1,3,0,11,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step21464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21465⟩, True.intro⟩, step21466⟩, True.intro⟩, step21467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21468⟩, step21469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11593 : Forces 15 137 12 [1,3,0,0,11,6,0,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11594 : Forces 15 137 12 [1,3,0,0,0,6,11,10,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step11595 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,8,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step21470 : Forces 15 137 13 [1,3,0,0,0,6,0,10,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21471 : Forces 15 137 13 [1,3,12,0,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step30876 : Forces 15 137 14 [1,3,0,12,0,6,0,10,9,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step30877 : Forces 15 137 14 [1,3,13,12,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30878 : Forces 15 137 14 [1,3,0,12,13,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step30879 : Forces 15 137 14 [1,3,0,12,0,6,13,10,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step30880 : Forces 15 137 14 [1,3,0,12,0,6,0,10,9,8,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step21472 : Forces 15 137 13 [1,3,0,12,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step30876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30877⟩, True.intro⟩, step30878⟩, True.intro⟩, step30879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21473 : Forces 15 137 13 [1,3,0,0,12,6,0,10,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step21474 : Forces 15 137 13 [1,3,0,0,0,6,12,10,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step21475 : Forces 15 137 13 [1,3,0,0,0,6,0,10,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11596 : Forces 15 137 12 [1,3,0,0,0,6,0,10,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step21470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21471⟩, step21472⟩, step21473⟩, True.intro⟩, step21474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5127 : Forces 15 137 11 [1,3,0,0,0,6,0,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step11590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11591⟩, step11592⟩, step11593⟩, True.intro⟩, step11594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step11595⟩, step11596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5128 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,8,10,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step5129 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,8,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2352 : Forces 15 137 10 [1,3,0,0,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5123⟩, step5124⟩, step5125⟩, True.intro⟩, step5126⟩, step5127⟩, True.intro⟩, True.intro⟩, step5128⟩, step5129⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
