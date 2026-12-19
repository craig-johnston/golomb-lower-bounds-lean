import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step51793 : Forces 17 181 13 [1,3,0,0,0,11,9,0,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51794 : Forces 17 181 13 [1,3,12,0,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86723 : Forces 17 181 15 [1,3,0,12,0,11,9,0,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step86724 : Forces 17 181 15 [1,3,14,12,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step86725 : Forces 17 181 15 [1,3,0,12,14,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(222,p 0x2141ac4272d4659310714830941442083c718838c2),(445,p 0x10a0d61d356a32b948389418420a34518828c2),(222,p 0x10a0d61b316a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134411 : Forces 17 181 17 [1,3,0,12,0,11,9,14,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134412 : Forces 17 181 17 [1,3,16,12,0,11,9,14,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step134413 : Forces 17 181 17 [1,3,0,12,16,11,9,14,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159279 : Forces 17 181 18 [1,3,0,12,0,11,9,14,16,10,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159280 : Forces 17 181 18 [1,3,17,12,0,11,9,14,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step159281 : Forces 17 181 18 [1,3,0,12,17,11,9,14,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step159282 : Forces 17 181 18 [1,3,0,12,0,11,9,14,16,10,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step159283 : Forces 17 181 18 [1,3,0,12,0,11,9,14,16,10,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134414 : Forces 17 181 17 [1,3,0,12,0,11,9,14,16,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159280⟩, True.intro⟩, step159281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159282⟩, True.intro⟩, step159283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159284 : Forces 17 181 18 [1,3,0,12,0,11,9,14,0,10,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159285 : Forces 17 181 18 [1,3,17,12,0,11,9,14,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step159286 : Forces 17 181 18 [1,3,0,12,17,11,9,14,0,10,16,6,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x42835841ab20d519312818938b498524a3c718838c2),(334,p 0x2141ac20d58e6a8c98940b49c524c3c618830c2)] ?_
  decide +kernel

theorem step159287 : Forces 17 181 18 [1,3,0,12,0,11,9,14,17,10,16,6,0,8,5,2] [] Required := by
  refine priced 9993 [(519,p 0x10a0d6106ac835435a92641483c718838c2),(130,p 0x42835835ab1e314824418820c2)] ?_
  decide +kernel

theorem step159288 : Forces 17 181 18 [1,3,0,12,0,11,9,14,0,10,16,6,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step134415 : Forces 17 181 17 [1,3,0,12,0,11,9,14,0,10,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159285⟩, True.intro⟩, step159286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134416 : Forces 17 181 17 [1,3,0,12,0,11,9,14,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106821 : Forces 17 181 16 [1,3,0,12,0,11,9,14,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134412⟩, True.intro⟩, step134413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134414⟩, True.intro⟩, step134415⟩, True.intro⟩, step134416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86726 : Forces 17 181 15 [1,3,0,12,0,11,9,14,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106821
  decide +kernel

theorem step134417 : Forces 17 181 17 [1,3,0,12,0,11,9,0,14,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134418 : Forces 17 181 17 [1,3,16,12,0,11,9,0,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step134419 : Forces 17 181 17 [1,3,0,12,16,11,9,0,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(25,p 0x10a0d621416a1cb499310716830a4144a083c718838c2),(271,p 0x10a0d621416a1ab499310714830941442083c718838c2),(124,p 0x10a0d621356a18b4992d0714830941442083c718838c2),(370,p 0x8506b0d98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step159289 : Forces 17 181 18 [1,3,0,12,0,11,9,16,14,10,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159290 : Forces 17 181 18 [1,3,17,12,0,11,9,16,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step159291 : Forces 17 181 18 [1,3,0,12,17,11,9,16,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 40 ?_
  decide +kernel

theorem step172968 : Forces 17 181 19 [1,3,0,12,0,11,9,16,14,10,17,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172969 : Forces 17 181 19 [1,3,18,12,0,11,9,16,14,10,17,6,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step172970 : Forces 17 181 19 [1,3,0,12,18,11,9,16,14,10,17,6,0,8,5,2] [] Required := by
  refine collision 3 6 8 11 41 ?_
  decide +kernel

theorem step172971 : Forces 17 181 19 [1,3,0,12,0,11,9,16,14,10,17,6,18,8,5,2] [] Required := by
  refine collision 9 12 12 16 33 ?_
  decide +kernel

theorem step159292 : Forces 17 181 18 [1,3,0,12,0,11,9,16,14,10,17,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172969⟩, True.intro⟩, step172970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159293 : Forces 17 181 18 [1,3,0,12,0,11,9,16,14,10,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134420 : Forces 17 181 17 [1,3,0,12,0,11,9,16,14,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159290⟩, True.intro⟩, step159291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159292⟩, True.intro⟩, step159293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159294 : Forces 17 181 18 [1,3,0,12,0,11,9,0,14,10,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step159295 : Forces 17 181 18 [1,3,17,12,0,11,9,0,14,10,16,6,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step159296 : Forces 17 181 18 [1,3,0,12,17,11,9,0,14,10,16,6,0,8,5,2] [] Required := by
  refine collision 3 6 8 11 40 ?_
  decide +kernel

theorem step159297 : Forces 17 181 18 [1,3,0,12,0,11,9,17,14,10,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step159298 : Forces 17 181 18 [1,3,0,12,0,11,9,0,14,10,16,6,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step134421 : Forces 17 181 17 [1,3,0,12,0,11,9,0,14,10,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159295⟩, True.intro⟩, step159296⟩, True.intro⟩, True.intro⟩, step159297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134422 : Forces 17 181 17 [1,3,0,12,0,11,9,0,14,10,0,6,16,8,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step106822 : Forces 17 181 16 [1,3,0,12,0,11,9,0,14,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134418⟩, True.intro⟩, step134419⟩, True.intro⟩, True.intro⟩, step134420⟩, True.intro⟩, True.intro⟩, step134421⟩, True.intro⟩, step134422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86727 : Forces 17 181 15 [1,3,0,12,0,11,9,0,14,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106822
  decide +kernel

theorem step86728 : Forces 17 181 15 [1,3,0,12,0,11,9,0,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step86729 : Forces 17 181 15 [1,3,0,12,0,11,9,0,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step71148 : Forces 17 181 14 [1,3,0,12,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86724⟩, True.intro⟩, step86725⟩, True.intro⟩, True.intro⟩, step86726⟩, step86727⟩, True.intro⟩, step86728⟩, True.intro⟩, step86729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51795 : Forces 17 181 13 [1,3,0,12,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71148
  decide +kernel

theorem step51796 : Forces 17 181 13 [1,3,0,0,12,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x4283588505a8db2620e29061482913c718838c2),(371,p 0x4283586cc5a8caa520e250610828d2c518828c2),(370,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step86730 : Forces 17 181 15 [1,3,0,0,0,11,9,12,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86731 : Forces 17 181 15 [1,3,14,0,0,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134423 : Forces 17 181 17 [1,3,0,14,0,11,9,12,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134424 : Forces 17 181 17 [1,3,16,14,0,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step134425 : Forces 17 181 17 [1,3,0,14,16,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159299 : Forces 17 181 18 [1,3,0,14,0,11,9,12,16,10,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159300 : Forces 17 181 18 [1,3,17,14,0,11,9,12,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step159301 : Forces 17 181 18 [1,3,0,14,17,11,9,12,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step159302 : Forces 17 181 18 [1,3,0,14,0,11,9,12,16,10,17,6,0,8,5,2] [] Required := by
  refine priced 5002 [(200,p 0x10a0d6106ac835435a92a41483c718838c2),(178,p 0x42835835ab1e314824418820c2),(311,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step159303 : Forces 17 181 18 [1,3,0,14,0,11,9,12,16,10,0,6,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step134426 : Forces 17 181 17 [1,3,0,14,0,11,9,12,16,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159300⟩, True.intro⟩, step159301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159302⟩, True.intro⟩, step159303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134427 : Forces 17 181 17 [1,3,0,14,0,11,9,12,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step134428 : Forces 17 181 17 [1,3,0,14,0,11,9,12,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106823 : Forces 17 181 16 [1,3,0,14,0,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134424⟩, True.intro⟩, step134425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134426⟩, True.intro⟩, step134427⟩, True.intro⟩, step134428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86732 : Forces 17 181 15 [1,3,0,14,0,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106823
  decide +kernel

theorem step86733 : Forces 17 181 15 [1,3,0,0,14,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(247,p 0x10a0d61b316a325250292712930f2c518828c2),(124,p 0x10a0d61b316a2e5250292712930d24418820c2),(370,p 0x6b5a2d6b1294891c318818c2),(124,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step86734 : Forces 17 181 15 [1,3,0,0,0,11,9,12,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step86735 : Forces 17 181 15 [1,3,0,0,0,11,9,12,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step86736 : Forces 17 181 15 [1,3,0,0,0,11,9,12,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step71149 : Forces 17 181 14 [1,3,0,0,0,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86731⟩, step86732⟩, step86733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86734⟩, True.intro⟩, step86735⟩, True.intro⟩, step86736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51797 : Forces 17 181 13 [1,3,0,0,0,11,9,12,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71149
  decide +kernel

theorem step86737 : Forces 17 181 15 [1,3,0,0,0,11,9,0,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step86738 : Forces 17 181 15 [1,3,14,0,0,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac3662d431692a520e25061e68a41852082902),(1,p 0xd6b462d62108162108),(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step134429 : Forces 17 181 17 [1,3,0,14,0,11,9,0,12,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134430 : Forces 17 181 17 [1,3,16,14,0,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step134431 : Forces 17 181 17 [1,3,0,14,16,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(25,p 0x10a0d621416a1cb499310716830a4144a083c718838c2),(271,p 0x10a0d621416a1ab499310714830941442083c718838c2),(124,p 0x10a0d621356a18b4992d0714830941442083c718838c2),(370,p 0x8506b0d98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134432 : Forces 17 181 17 [1,3,0,14,0,11,9,16,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(165,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(458,p 0x4283586cc5a862d22d682239482c518828c2),(384,p 0x2141ac3262d431691e314824418820c2),(367,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step134433 : Forces 17 181 17 [1,3,0,14,0,11,9,0,12,10,16,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step134434 : Forces 17 181 17 [1,3,0,14,0,11,9,0,12,10,0,6,16,8,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step106824 : Forces 17 181 16 [1,3,0,14,0,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134430⟩, True.intro⟩, step134431⟩, True.intro⟩, True.intro⟩, step134432⟩, True.intro⟩, True.intro⟩, step134433⟩, True.intro⟩, step134434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86739 : Forces 17 181 15 [1,3,0,14,0,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106824
  decide +kernel

theorem step86740 : Forces 17 181 15 [1,3,0,0,14,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(283,p 0x2141ac4282d4356932620e29061482913c718838c2),(392,p 0x2141ac3662d431692a520e250610828f2c518828c2),(131,p 0x2141ac3662d431692a520e250610828d24418820c2),(479,p 0x6b5a316b1084091c318818c2)] ?_
  decide +kernel

theorem step86741 : Forces 17 181 15 [1,3,0,0,0,11,9,14,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step86742 : Forces 17 181 15 [1,3,0,0,0,11,9,0,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step86743 : Forces 17 181 15 [1,3,0,0,0,11,9,0,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step71150 : Forces 17 181 14 [1,3,0,0,0,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86738⟩, step86739⟩, step86740⟩, True.intro⟩, True.intro⟩, step86741⟩, True.intro⟩, True.intro⟩, step86742⟩, True.intro⟩, step86743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51798 : Forces 17 181 13 [1,3,0,0,0,11,9,0,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71150
  decide +kernel

theorem step51799 : Forces 17 181 13 [1,3,0,0,0,11,9,0,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10006 [(78,p 0x42835841ab20d51d64c41c5a0c4d13c718838c2),(387,p 0x42835841ab20d51b64c41c5a0c4d13c718838c2),(78,p 0x42835841ab20d51b64c41c5a0c44f34618830c2),(77,p 0xd6b4aa2420e2c91c318818c2),(155,p 0xd6b49a2420e2c91c318818c2),(388,p 0x35ad2642102c91c318818c2),(77,p 0xd6b499084091c318818c2)] ?_
  decide +kernel

theorem step51800 : Forces 17 181 13 [1,3,0,0,0,11,9,0,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step28410 : Forces 17 181 12 [1,3,0,0,0,11,9,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51794⟩, step51795⟩, step51796⟩, True.intro⟩, True.intro⟩, step51797⟩, step51798⟩, True.intro⟩, step51799⟩, True.intro⟩, step51800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51801 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51802 : Forces 17 181 13 [1,3,12,0,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86744 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step86745 : Forces 17 181 15 [1,3,14,12,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3662d464a4a0524e4d118a40a51852882942),(2,p 0xd6b462d625291a294a)] ?_
  decide +kernel

theorem step86746 : Forces 17 181 15 [1,3,0,12,14,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134435 : Forces 17 181 17 [1,3,0,12,0,14,9,11,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134436 : Forces 17 181 17 [1,3,16,12,0,14,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step134437 : Forces 17 181 17 [1,3,0,12,16,14,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134438 : Forces 17 181 17 [1,3,0,12,0,14,9,11,16,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4283586cc5a862d22d682239482c518828c2),(278,p 0x2141ac3662d431691e31482c418820c2),(556,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step159304 : Forces 17 181 18 [1,3,0,12,0,14,9,11,0,10,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159305 : Forces 17 181 18 [1,3,17,12,0,14,9,11,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 1 4 9 12 32 ?_
  decide +kernel

theorem step159306 : Forces 17 181 18 [1,3,0,12,17,14,9,11,0,10,16,6,0,8,5,2] [] Required := by
  refine priced 23 [(1,p 0x2141ac20d58e6a8c98940b49c524c34618830c2),(1,p 0x10a0d60d6acc96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step172972 : Forces 17 181 19 [1,3,0,12,0,14,9,11,17,10,16,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172973 : Forces 17 181 19 [1,3,18,12,0,14,9,11,17,10,16,6,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 22 ?_
  decide +kernel

theorem step172974 : Forces 17 181 19 [1,3,0,12,18,14,9,11,17,10,16,6,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 32 ?_
  decide +kernel

theorem step172975 : Forces 17 181 19 [1,3,0,12,0,14,9,11,17,10,16,6,18,8,5,2] [] Required := by
  refine collision 9 11 12 14 26 ?_
  decide +kernel

theorem step159307 : Forces 17 181 18 [1,3,0,12,0,14,9,11,17,10,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172973⟩, True.intro⟩, step172974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159308 : Forces 17 181 18 [1,3,0,12,0,14,9,11,0,10,16,6,17,8,5,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step134439 : Forces 17 181 17 [1,3,0,12,0,14,9,11,0,10,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159305⟩, True.intro⟩, step159306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134440 : Forces 17 181 17 [1,3,0,12,0,14,9,11,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106825 : Forces 17 181 16 [1,3,0,12,0,14,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134436⟩, True.intro⟩, step134437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134438⟩, True.intro⟩, step134439⟩, True.intro⟩, step134440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86747 : Forces 17 181 15 [1,3,0,12,0,14,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106825
  decide +kernel

theorem step86748 : Forces 17 181 15 [1,3,0,12,0,0,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(926,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(185,p 0x8506b0d98b50c5a489a294824418820c2),(185,p 0x316b1e294a1c318818c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step86749 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step86750 : Forces 17 181 15 [1,3,0,12,0,0,9,11,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step71151 : Forces 17 181 14 [1,3,0,12,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86745⟩, True.intro⟩, step86746⟩, step86747⟩, True.intro⟩, True.intro⟩, step86748⟩, True.intro⟩, step86749⟩, True.intro⟩, step86750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51803 : Forces 17 181 13 [1,3,0,12,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71151
  decide +kernel

theorem step51804 : Forces 17 181 13 [1,3,0,0,12,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(196,p 0x4283588505a8d98940c49ca9462913c718838c2),(392,p 0x42835874d5a8c96940a49c990628f2c518828c2),(262,p 0x4283586cc5a8c94940a49c990628d2c518828c2),(130,p 0x62d625290e63091c318818c2),(131,p 0x5ad625290e63091c318818c2),(131,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step86751 : Forces 17 181 15 [1,3,0,0,0,12,9,11,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86752 : Forces 17 181 15 [1,3,14,0,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134441 : Forces 17 181 17 [1,3,0,14,0,12,9,11,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134442 : Forces 17 181 17 [1,3,16,14,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step134443 : Forces 17 181 17 [1,3,0,14,16,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134444 : Forces 17 181 17 [1,3,0,14,0,12,9,11,16,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(385,p 0x42835874d5a862d231682239482c518828c2),(512,p 0x4283586cc5a862d22d682239482c518828c2),(129,p 0x2141ac3662d431691e314824418820c2),(384,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step134445 : Forces 17 181 17 [1,3,0,14,0,12,9,11,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step134446 : Forces 17 181 17 [1,3,0,14,0,12,9,11,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106826 : Forces 17 181 16 [1,3,0,14,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134442⟩, True.intro⟩, step134443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134444⟩, True.intro⟩, step134445⟩, True.intro⟩, step134446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86753 : Forces 17 181 15 [1,3,0,14,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106826
  decide +kernel

theorem step86754 : Forces 17 181 15 [1,3,0,0,14,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac4282d46cc4a0624e29261492913c718838c2),(247,p 0x10a0d61b316a325250292712930f2c518828c2),(124,p 0x10a0d61b316a2e5250292712930d24418820c2),(370,p 0x6b5a2d6b1294891c318818c2),(124,p 0x2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step86755 : Forces 17 181 15 [1,3,0,0,0,12,9,11,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(580,p 0x8506b0e98b50c5a462d044f2c518828c2),(290,p 0x8506b0d98b50c5a45ad044f2c518828c2),(144,p 0x42835864c5a862d23cd24418820c2),(145,p 0x35ad325ad43491c318818c2),(290,p 0xd6b462d62c91c318818c2)] ?_
  decide +kernel

theorem step86756 : Forces 17 181 15 [1,3,0,0,0,12,9,11,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step86757 : Forces 17 181 15 [1,3,0,0,0,12,9,11,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step71152 : Forces 17 181 14 [1,3,0,0,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86752⟩, step86753⟩, step86754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86755⟩, True.intro⟩, step86756⟩, True.intro⟩, step86757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51805 : Forces 17 181 13 [1,3,0,0,0,12,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71152
  decide +kernel

theorem step51806 : Forces 17 181 13 [1,3,0,0,0,0,9,11,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step51807 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10003 [(222,p 0x42835841ab20d51931281893954d134618830c2),(222,p 0x42835841ab20d519312818939545134618830c2),(223,p 0x42835841ab1ad519312816939544f34618830c2),(666,p 0x12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51808 : Forces 17 181 13 [1,3,0,0,0,0,9,11,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step28411 : Forces 17 181 12 [1,3,0,0,0,0,9,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51802⟩, step51803⟩, step51804⟩, step51805⟩, True.intro⟩, True.intro⟩, step51806⟩, True.intro⟩, step51807⟩, True.intro⟩, step51808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51809 : Forces 17 181 13 [1,3,0,0,0,0,9,0,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step51810 : Forces 17 181 13 [1,3,12,0,0,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step51811 : Forces 17 181 13 [1,3,0,12,0,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(145,p 0x4283588505a86ad264c41cba641483c718838c2),(725,p 0x4283586cc5a862d25ca41c99e39482c518828c2),(144,p 0x4273586cc5a862d254a41c89e31482c418820c2),(290,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step51812 : Forces 17 181 13 [1,3,0,0,12,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(280,p 0x4283588505a872d264c41ca9462913c718838c2),(32,p 0x42835874d5a862d25ca41c990628f2c518828c2),(93,p 0x42835874c5a862d25ca41c990628f2c518828c2),(31,p 0x42835874c5a862d25ca41c990628d2c518828c2),(358,p 0x4283586cc5a862d254a41c990628d2c518828c2),(16,p 0x4283586cc5a862d254a41c88e628d2c518828c2),(343,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step51813 : Forces 17 181 13 [1,3,0,0,0,12,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step51814 : Forces 17 181 13 [1,3,0,0,0,0,9,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step51815 : Forces 17 181 13 [1,3,0,0,0,0,9,0,11,10,12,6,0,8,5,2] [] Required := by
  refine priced 10001 [(189,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(70,p 0x42835841ab20d50d6a4c9883954d13c718838c2),(190,p 0x42835841ab20d50d6a4c9883954cf3c618830c2),(50,p 0x2141ac20d58d6a8c96839344f2c518828c2),(89,p 0x2141ac1cd58d6a8c96839344f2c518828c2),(50,p 0x2141ac1cd58d6a8c9483933cf2c518828c2),(648,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step51816 : Forces 17 181 13 [1,3,0,0,0,0,9,0,11,10,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4c9683954cf34618830c2),(4,p 0x109ab50c5a4b96839544f34618830c2),(12,p 0xe9ab50c5a4b94839344f34518828c2),(8,p 0xc98b50b5a4a9283913cb24418820c2),(4,p 0x64b5a8890838f3491c318818c2),(2,p 0x2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step28412 : Forces 17 181 12 [1,3,0,0,0,0,9,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51810⟩, step51811⟩, step51812⟩, step51813⟩, True.intro⟩, step51814⟩, True.intro⟩, True.intro⟩, step51815⟩, True.intro⟩, step51816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28413 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,10,11,6,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b0835641aa36c9883974d13c718838c2),(1,p 0x8506b0835635aa32c94839344f2c518828c2),(2,p 0x35ad2a890838f2c91c318818c2),(1,p 0xd6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step28414 : Forces 17 181 12 [1,3,0,0,0,0,9,0,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11371 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 10006 [(93,p 0x10a0d6106ad0b6c9883974d13c718838c2),(277,p 0x10a0d6106acdb2c96839344f34618830c2),(371,p 0x10a0d6106acdb2c96839344f34518828c2),(463,p 0x2a990840f2c91c318818c2),(185,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step11372 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db2c9683954cf34618830c2),(4,p 0x42db2b96839544f34618830c2),(12,p 0x3adb2b94839344f34518828c2),(8,p 0x32caea9283913cb24418820c2),(4,p 0x32baa890838f3491c318818c2),(2,p 0xbaa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11373 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db262505d54cf34618830c2),(4,p 0x2141ac42db25a505d544f34618830c2),(12,p 0x2141ac3adb25a5055344f34518828c2),(8,p 0x2135ac32cae52504d13cb24418820c2),(4,p 0xd6b4cae525244f3491c318818c2),(2,p 0xd6b4baa4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11374 : Forces 17 181 11 [1,3,10,0,0,0,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 15 13 ?_
  decide +kernel

theorem step11375 : Forces 17 181 11 [1,3,0,10,0,0,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(93,p 0x10a0d62175931282eaa2414834618830c2),(185,p 0x10a0d6216d931282eaa2414834618830c2),(92,p 0x10a0d6216d931282aaa2414834618830c2),(371,p 0x10a0d61d6592d282a9a239482c518828c2),(92,p 0x109cd61965529282689a294824418820c2),(278,p 0xe9ad61965529282289a294824418820c2)] ?_
  decide +kernel

theorem step11376 : Forces 17 181 11 [1,3,0,0,10,0,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(325,p 0x10a0d62175931282ea92629134618830c2),(102,p 0x10a0d6216d931282aa92629134618830c2),(101,p 0x10a0d61d6592d282a990628d2c518828c2),(82,p 0x10a0d61b6592d282a990628d2c518828c2),(183,p 0x10a0d61b6592d282a890628d2c518828c2),(81,p 0x10a0d61b65729282a890628d2c518828c2),(81,p 0x5d5252922318c1c318818c2),(204,p 0x17294a1e318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
