import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step51929 : Forces 17 181 13 [1,3,0,11,0,10,0,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e626394834618830c2),(4,p 0x8506b109ab5195d728e622394834618830c2),(12,p 0x8506b0e9ab5195d524e622394834518828c2),(8,p 0x84d6b0c98b51755320e61e294824418820c2),(4,p 0x35ad325ad4551447398314a1c318818c2),(2,p 0x35ad16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step51930 : Forces 17 181 13 [1,3,12,11,0,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step51931 : Forces 17 181 13 [1,3,0,11,12,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835884d5a8cb2b94730939441c83c718838c2),(158,p 0x42835884d5a8cb2b94730939439c834618830c2),(27,p 0x42835874d5a8cb2a94730939439c834618830c2),(631,p 0x42835874d5a8caea92730839439c834518828c2),(26,p 0x4283586cc5a8caea92730839439c834518828c2),(71,p 0x1ad6992d6a2a9a239cc24418820c2),(61,p 0x1ad6992d6a2a8a239cc1c318818c2),(70,p 0x192d6a2a8a239cc1c318818c2)] ?_
  decide +kernel

theorem step86898 : Forces 17 181 15 [1,3,0,11,0,10,12,0,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step86899 : Forces 17 181 15 [1,3,14,11,0,10,12,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(667,p 0x2141ac3662d4655290712830f18a40a51852882942),(1333,p 0x1d35ac3262d455321071a2948)] ?_
  decide +kernel

theorem step86900 : Forces 17 181 15 [1,3,0,11,14,10,12,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(222,p 0x2141ac4272d4659310714830941442083c718838c2),(445,p 0x10a0d61d356a32b948389418420a34518828c2),(222,p 0x10a0d61b316a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134561 : Forces 17 181 17 [1,3,0,11,0,10,12,14,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159334 : Forces 17 181 18 [1,3,16,11,0,10,12,14,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159335 : Forces 17 181 18 [1,3,16,11,17,10,12,14,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 27 ?_
  decide +kernel

theorem step159336 : Forces 17 181 18 [1,3,16,11,0,10,12,14,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159337 : Forces 17 181 18 [1,3,16,11,0,10,12,14,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step159338 : Forces 17 181 18 [1,3,16,11,0,10,12,14,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 1 4 12 15 30 ?_
  decide +kernel

theorem step134562 : Forces 17 181 17 [1,3,16,11,0,10,12,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159336⟩, True.intro⟩, step159337⟩, True.intro⟩, step159338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134563 : Forces 17 181 17 [1,3,0,11,16,10,12,14,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step159339 : Forces 17 181 18 [1,3,0,11,0,10,12,14,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step172976 : Forces 17 181 19 [1,3,17,11,0,10,12,14,16,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b3931ca40c51862883142),(4,p 0x42835884d5a862d22d6816b3911ca40c51862883142),(12,p 0x2141ac3a6ad4316916b4111ca40c51852882942),(8,p 0x2135ac3262d42d691e2948),(4,p 0x6b5a64b5a8314a),(2,p 0x1ad68b5ac294a)] ?_
  decide +kernel

theorem step172977 : Forces 17 181 19 [1,3,17,11,18,10,12,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step177046 : Forces 17 181 20 [1,3,17,11,0,10,12,14,16,9,18,6,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5131ca40c51862883142),(4,p 0x42835841ab1ad5111ca40c51862883142),(12,p 0x42835839ab1ad5111ca40c51852882942),(8,p 0x2135ac1e2948),(4,p 0xd6b4314a),(2,p 0xd6b4294a)] ?_
  decide +kernel

theorem step177047 : Forces 17 181 20 [1,3,17,11,19,10,12,14,16,9,18,6,0,8,5,2] [] Required := by
  refine collision 2 6 7 11 57 ?_
  decide +kernel

theorem step177048 : Forces 17 181 20 [1,3,17,11,0,10,12,14,16,9,18,6,19,8,5,2] [] Required := by
  refine collision 0 4 12 15 32 ?_
  decide +kernel

theorem step172978 : Forces 17 181 19 [1,3,17,11,0,10,12,14,16,9,18,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step177046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172979 : Forces 17 181 19 [1,3,17,11,0,10,12,14,16,9,0,6,18,8,5,2] [] Required := by
  refine collision 1 4 12 15 31 ?_
  decide +kernel

theorem step159340 : Forces 17 181 18 [1,3,17,11,0,10,12,14,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172978⟩, True.intro⟩, step172979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159341 : Forces 17 181 18 [1,3,0,11,17,10,12,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step159342 : Forces 17 181 18 [1,3,0,11,0,10,12,14,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step159343 : Forces 17 181 18 [1,3,0,11,0,10,12,14,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134564 : Forces 17 181 17 [1,3,0,11,0,10,12,14,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159340⟩, True.intro⟩, step159341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159342⟩, True.intro⟩, step159343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134565 : Forces 17 181 17 [1,3,0,11,0,10,12,14,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134566 : Forces 17 181 17 [1,3,0,11,0,10,12,14,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106846 : Forces 17 181 16 [1,3,0,11,0,10,12,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134562⟩, True.intro⟩, step134563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134564⟩, True.intro⟩, step134565⟩, True.intro⟩, step134566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86901 : Forces 17 181 15 [1,3,0,11,0,10,12,14,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106846
  decide +kernel

theorem step134567 : Forces 17 181 17 [1,3,0,11,0,10,12,0,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134568 : Forces 17 181 17 [1,3,16,11,0,10,12,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(834,p 0x74d6b0c98b51321071a2948),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step134569 : Forces 17 181 17 [1,3,0,11,16,10,12,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(625,p 0x8506b109ab50c5a4c94838a418420a34618830c2),(208,p 0x8506b0d98b50c5a4b948389418420a34618830c2)] ?_
  decide +kernel

theorem step159344 : Forces 17 181 18 [1,3,0,11,0,10,12,16,14,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159345 : Forces 17 181 18 [1,3,17,11,0,10,12,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 28 ?_
  decide +kernel

theorem step159346 : Forces 17 181 18 [1,3,0,11,17,10,12,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step159347 : Forces 17 181 18 [1,3,0,11,0,10,12,16,14,9,17,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step159348 : Forces 17 181 18 [1,3,0,11,0,10,12,16,14,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134570 : Forces 17 181 17 [1,3,0,11,0,10,12,16,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159345⟩, True.intro⟩, step159346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159347⟩, True.intro⟩, step159348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134571 : Forces 17 181 17 [1,3,0,11,0,10,12,0,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134572 : Forces 17 181 17 [1,3,0,11,0,10,12,0,14,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106847 : Forces 17 181 16 [1,3,0,11,0,10,12,0,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134568⟩, True.intro⟩, step134569⟩, True.intro⟩, True.intro⟩, step134570⟩, True.intro⟩, True.intro⟩, step134571⟩, True.intro⟩, step134572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86902 : Forces 17 181 15 [1,3,0,11,0,10,12,0,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106847
  decide +kernel

theorem step86903 : Forces 17 181 15 [1,3,0,11,0,10,12,0,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8db2620e29062241483c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step86904 : Forces 17 181 15 [1,3,0,11,0,10,12,0,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step71173 : Forces 17 181 14 [1,3,0,11,0,10,12,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86899⟩, True.intro⟩, step86900⟩, True.intro⟩, True.intro⟩, step86901⟩, step86902⟩, True.intro⟩, step86903⟩, True.intro⟩, step86904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51932 : Forces 17 181 13 [1,3,0,11,0,10,12,0,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71173
  decide +kernel

theorem step86905 : Forces 17 181 15 [1,3,0,11,0,10,0,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86906 : Forces 17 181 15 [1,3,14,11,0,10,0,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a9473111ca40c51862883142),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step86907 : Forces 17 181 15 [1,3,0,11,14,10,0,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(209,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(208,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(208,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step134573 : Forces 17 181 17 [1,3,0,11,0,10,14,12,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159349 : Forces 17 181 18 [1,3,16,11,0,10,14,12,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159350 : Forces 17 181 18 [1,3,16,11,17,10,14,12,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 27 ?_
  decide +kernel

theorem step159351 : Forces 17 181 18 [1,3,16,11,0,10,14,12,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step159352 : Forces 17 181 18 [1,3,16,11,0,10,14,12,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step159353 : Forces 17 181 18 [1,3,16,11,0,10,14,12,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 1 4 12 15 30 ?_
  decide +kernel

theorem step134574 : Forces 17 181 17 [1,3,16,11,0,10,14,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159351⟩, True.intro⟩, step159352⟩, True.intro⟩, step159353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134575 : Forces 17 181 17 [1,3,0,11,16,10,14,12,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step159354 : Forces 17 181 18 [1,3,0,11,0,10,14,12,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159355 : Forces 17 181 18 [1,3,17,11,0,10,14,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step159356 : Forces 17 181 18 [1,3,0,11,17,10,14,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step159357 : Forces 17 181 18 [1,3,0,11,0,10,14,12,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step159358 : Forces 17 181 18 [1,3,0,11,0,10,14,12,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134576 : Forces 17 181 17 [1,3,0,11,0,10,14,12,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159355⟩, True.intro⟩, step159356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159357⟩, True.intro⟩, step159358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134577 : Forces 17 181 17 [1,3,0,11,0,10,14,12,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step134578 : Forces 17 181 17 [1,3,0,11,0,10,14,12,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step106848 : Forces 17 181 16 [1,3,0,11,0,10,14,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134574⟩, True.intro⟩, step134575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134576⟩, True.intro⟩, step134577⟩, True.intro⟩, step134578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86908 : Forces 17 181 15 [1,3,0,11,0,10,14,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106848
  decide +kernel

theorem step86909 : Forces 17 181 15 [1,3,0,11,0,10,0,12,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(222,p 0x10a0d61b316a18b49524e61e31482c418820c2),(444,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step86910 : Forces 17 181 15 [1,3,0,11,0,10,0,12,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(145,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(435,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(145,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(434,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86911 : Forces 17 181 15 [1,3,0,11,0,10,0,12,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71174 : Forces 17 181 14 [1,3,0,11,0,10,0,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86906⟩, True.intro⟩, step86907⟩, True.intro⟩, step86908⟩, True.intro⟩, step86909⟩, True.intro⟩, step86910⟩, True.intro⟩, step86911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51933 : Forces 17 181 13 [1,3,0,11,0,10,0,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71174
  decide +kernel

theorem step51934 : Forces 17 181 13 [1,3,0,11,0,10,0,0,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42835884d5a862d265528e622394834618830c2),(454,p 0x4283586cc5a862d25d524e61e39482c518828c2),(455,p 0x5ad644739c18c6),(454,p 0x39ce)] ?_
  decide +kernel

theorem step51935 : Forces 17 181 13 [1,3,0,11,0,10,0,0,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 5002 [(39,p 0x42835841ab20d51d65930e62641483c718838c2),(124,p 0x42835841ab20d51b65928e62241483c618830c2),(20,p 0x42835841ab1cd51965728e62241483c618830c2),(124,p 0x42835841ab1cd51965728e622394834618830c2),(176,p 0x1ad6954d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step51936 : Forces 17 181 13 [1,3,0,11,0,10,0,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e626394834618830c2),(4,p 0x109ab5195d728e622394834618830c2),(12,p 0xe9ab5195d524e622394834518828c2),(8,p 0xc98b51755320e61e294824418820c2),(4,p 0x325ad4551447398314a1c318818c2),(2,p 0x16b59344739c294a1c318818c2)] ?_
  decide +kernel

theorem step28489 : Forces 17 181 12 [1,3,0,11,0,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51930⟩, True.intro⟩, step51931⟩, True.intro⟩, step51932⟩, step51933⟩, step51934⟩, True.intro⟩, step51935⟩, True.intro⟩, step51936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28490 : Forces 17 181 12 [1,3,0,0,11,10,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(149,p 0x8506b10a0b51b65928e61472913c718838c2),(398,p 0x8506b109cb51965528e612728f34618830c2),(50,p 0x8506b0e9ab51965528e612728f34618830c2),(149,p 0x8506b0d98b51955524e610728f34518828c2),(299,p 0x9a239ce1c318818c2)] ?_
  decide +kernel

theorem step51937 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step51938 : Forces 17 181 13 [1,3,12,0,0,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86912 : Forces 17 181 15 [1,3,0,12,0,10,11,0,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step86913 : Forces 17 181 15 [1,3,14,12,0,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step86914 : Forces 17 181 15 [1,3,0,12,14,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(222,p 0x2141ac4272d4659310714830941442083c718838c2),(445,p 0x10a0d61d356a32b948389418420a34518828c2),(222,p 0x10a0d61b316a32a948389418420a34518828c2)] ?_
  decide +kernel

theorem step134579 : Forces 17 181 17 [1,3,0,12,0,10,11,14,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159359 : Forces 17 181 18 [1,3,16,12,0,10,11,14,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159360 : Forces 17 181 18 [1,3,16,12,17,10,11,14,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835884d5a8c98940a49c524c),(286,p 0x4283586cc5a8b94940a49c4a4c),(857,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step159361 : Forces 17 181 18 [1,3,16,12,0,10,11,14,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 31 ?_
  decide +kernel

theorem step159362 : Forces 17 181 18 [1,3,16,12,0,10,11,14,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step159363 : Forces 17 181 18 [1,3,16,12,0,10,11,14,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step134580 : Forces 17 181 17 [1,3,16,12,0,10,11,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159361⟩, True.intro⟩, step159362⟩, True.intro⟩, step159363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134581 : Forces 17 181 17 [1,3,0,12,16,10,11,14,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(360,p 0x8506b109ab519312816938a4984a4a3c718830c2),(216,p 0x8506b109ab519312814938a4984a4a34618830c2),(143,p 0x42835884d5a8c96940a49c524c34618830c2),(72,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134582 : Forces 17 181 17 [1,3,0,12,0,10,11,14,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step134583 : Forces 17 181 17 [1,3,0,12,0,10,11,14,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step134584 : Forces 17 181 17 [1,3,0,12,0,10,11,14,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step106849 : Forces 17 181 16 [1,3,0,12,0,10,11,14,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134580⟩, True.intro⟩, step134581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134582⟩, True.intro⟩, step134583⟩, True.intro⟩, step134584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86915 : Forces 17 181 15 [1,3,0,12,0,10,11,14,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106849
  decide +kernel

theorem step134585 : Forces 17 181 17 [1,3,0,12,0,10,11,0,14,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step134586 : Forces 17 181 17 [1,3,16,12,0,10,11,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(769,p 0x10a0d61b316a18b495290712830f1ca40a51852882942),(385,p 0x2141ac3262d431692a4a0e21061e3148),(1154,p 0x18b588420294a)] ?_
  decide +kernel

theorem step134587 : Forces 17 181 17 [1,3,0,12,16,10,11,0,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(25,p 0x10a0d621416a1cb499310716830a4144a083c718838c2),(271,p 0x10a0d621416a1ab499310714830941442083c718838c2),(124,p 0x10a0d621356a18b4992d0714830941442083c718838c2),(370,p 0x8506b0d98b50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step159364 : Forces 17 181 18 [1,3,0,12,0,10,11,16,14,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159365 : Forces 17 181 18 [1,3,17,12,0,10,11,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159366 : Forces 17 181 18 [1,3,0,12,17,10,11,16,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step159367 : Forces 17 181 18 [1,3,0,12,0,10,11,16,14,9,17,6,0,8,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step159368 : Forces 17 181 18 [1,3,0,12,0,10,11,16,14,9,0,6,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step134588 : Forces 17 181 17 [1,3,0,12,0,10,11,16,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159365⟩, True.intro⟩, step159366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159367⟩, True.intro⟩, step159368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159369 : Forces 17 181 18 [1,3,0,12,0,10,11,0,14,9,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step159370 : Forces 17 181 18 [1,3,17,12,0,10,11,0,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159371 : Forces 17 181 18 [1,3,0,12,17,10,11,0,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 3 6 8 11 39 ?_
  decide +kernel

theorem step159372 : Forces 17 181 18 [1,3,0,12,0,10,11,17,14,9,16,6,0,8,5,2] [] Required := by
  refine collision 7 9 9 12 31 ?_
  decide +kernel

theorem step159373 : Forces 17 181 18 [1,3,0,12,0,10,11,0,14,9,16,6,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step134589 : Forces 17 181 17 [1,3,0,12,0,10,11,0,14,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159370⟩, True.intro⟩, step159371⟩, True.intro⟩, True.intro⟩, step159372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134590 : Forces 17 181 17 [1,3,0,12,0,10,11,0,14,9,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step106850 : Forces 17 181 16 [1,3,0,12,0,10,11,0,14,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134586⟩, True.intro⟩, step134587⟩, True.intro⟩, True.intro⟩, step134588⟩, True.intro⟩, True.intro⟩, step134589⟩, True.intro⟩, step134590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86916 : Forces 17 181 15 [1,3,0,12,0,10,11,0,14,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106850
  decide +kernel

theorem step86917 : Forces 17 181 15 [1,3,0,12,0,10,11,0,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8db2620e29062241483c718838c2),(1177,p 0x4c842018c6)] ?_
  decide +kernel

theorem step86918 : Forces 17 181 15 [1,3,0,12,0,10,11,0,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step71175 : Forces 17 181 14 [1,3,0,12,0,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86913⟩, True.intro⟩, step86914⟩, True.intro⟩, True.intro⟩, step86915⟩, step86916⟩, True.intro⟩, step86917⟩, True.intro⟩, step86918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51939 : Forces 17 181 13 [1,3,0,12,0,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71175
  decide +kernel

theorem step51940 : Forces 17 181 13 [1,3,0,0,12,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(370,p 0x4283588505a8db2620e29061482913c718838c2),(371,p 0x4283586cc5a8caa520e250610828d2c518828c2),(370,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step86919 : Forces 17 181 15 [1,3,0,0,0,10,11,12,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86920 : Forces 17 181 15 [1,3,14,0,0,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134591 : Forces 17 181 17 [1,3,0,14,0,10,11,12,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134592 : Forces 17 181 17 [1,3,16,14,0,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step134593 : Forces 17 181 17 [1,3,0,14,16,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(360,p 0x8506b109ab519312816938a4984a4a3c718830c2),(216,p 0x8506b109ab519312814938a4984a4a34618830c2),(143,p 0x42835884d5a8c96940a49c524c34618830c2),(72,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159374 : Forces 17 181 18 [1,3,0,14,0,10,11,12,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159375 : Forces 17 181 18 [1,3,17,14,0,10,11,12,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step159376 : Forces 17 181 18 [1,3,0,14,17,10,11,12,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step159377 : Forces 17 181 18 [1,3,0,14,0,10,11,12,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step159378 : Forces 17 181 18 [1,3,0,14,0,10,11,12,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134594 : Forces 17 181 17 [1,3,0,14,0,10,11,12,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159375⟩, True.intro⟩, step159376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159377⟩, True.intro⟩, step159378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159379 : Forces 17 181 18 [1,3,0,14,0,10,11,12,0,9,16,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159380 : Forces 17 181 18 [1,3,17,14,0,10,11,12,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 31 ?_
  decide +kernel

theorem step159381 : Forces 17 181 18 [1,3,0,14,17,10,11,12,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 31 ?_
  decide +kernel

theorem step159382 : Forces 17 181 18 [1,3,0,14,0,10,11,12,17,9,16,6,0,8,5,2] [] Required := by
  refine priced 14 [(1,p 0x8506b0835639aa22414834618830c2)] ?_
  decide +kernel

theorem step159383 : Forces 17 181 18 [1,3,0,14,0,10,11,12,0,9,16,6,17,8,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step134595 : Forces 17 181 17 [1,3,0,14,0,10,11,12,0,9,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159380⟩, True.intro⟩, step159381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134596 : Forces 17 181 17 [1,3,0,14,0,10,11,12,0,9,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106851 : Forces 17 181 16 [1,3,0,14,0,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134592⟩, True.intro⟩, step134593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134594⟩, True.intro⟩, step134595⟩, True.intro⟩, step134596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86921 : Forces 17 181 15 [1,3,0,14,0,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106851
  decide +kernel

theorem step134597 : Forces 17 181 17 [1,3,0,0,14,10,11,12,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159384 : Forces 17 181 18 [1,3,16,0,14,10,11,12,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159385 : Forces 17 181 18 [1,3,16,17,14,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step172980 : Forces 17 181 19 [1,3,16,0,14,10,11,12,17,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172981 : Forces 17 181 19 [1,3,16,18,14,10,11,12,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 38 ?_
  decide +kernel

theorem step172982 : Forces 17 181 19 [1,3,16,0,14,10,11,12,17,9,18,6,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step172983 : Forces 17 181 19 [1,3,16,0,14,10,11,12,17,9,0,6,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step159386 : Forces 17 181 18 [1,3,16,0,14,10,11,12,17,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172982⟩, True.intro⟩, step172983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159387 : Forces 17 181 18 [1,3,16,0,14,10,11,12,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step159388 : Forces 17 181 18 [1,3,16,0,14,10,11,12,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step134598 : Forces 17 181 17 [1,3,16,0,14,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159386⟩, True.intro⟩, step159387⟩, True.intro⟩, step159388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134599 : Forces 17 181 17 [1,3,0,16,14,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(161,p 0x8506b109cb519312816938a4984a4a34618830c2),(323,p 0x8506b109ab519312816938a4984a4a34618830c2),(161,p 0x42835884d5a8c98940a49c524c34618830c2),(161,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134600 : Forces 17 181 17 [1,3,0,0,14,10,11,12,16,9,0,6,0,8,5,2] [] Required := by
  refine priced 10005 [(541,p 0x42835884e5a862d2316816b39134618830c2),(202,p 0x10a0d61b316a18b48f2c518828c2),(68,p 0x10a0d61b316a18b48d24418820c2)] ?_
  decide +kernel

theorem step134601 : Forces 17 181 17 [1,3,0,0,14,10,11,12,0,9,16,6,0,8,5,2] [] Required := by
  refine priced 10005 [(233,p 0x10a0d6106ac835464c4a0624e29261292913c718838c2),(232,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(233,p 0x8506b07b5635aa325a50292712930f34518828c2),(465,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step134602 : Forces 17 181 17 [1,3,0,0,14,10,11,12,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step106852 : Forces 17 181 16 [1,3,0,0,14,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134598⟩, step134599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134600⟩, True.intro⟩, step134601⟩, True.intro⟩, step134602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86922 : Forces 17 181 15 [1,3,0,0,14,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106852
  decide +kernel

theorem step86923 : Forces 17 181 15 [1,3,0,0,0,10,11,12,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step86924 : Forces 17 181 15 [1,3,0,0,0,10,11,12,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step86925 : Forces 17 181 15 [1,3,0,0,0,10,11,12,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 8 11 15 33 ?_
  decide +kernel

theorem step71176 : Forces 17 181 14 [1,3,0,0,0,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86920⟩, step86921⟩, step86922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86923⟩, True.intro⟩, step86924⟩, True.intro⟩, step86925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51941 : Forces 17 181 13 [1,3,0,0,0,10,11,12,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71176
  decide +kernel

theorem step51942 : Forces 17 181 13 [1,3,0,0,0,10,11,0,12,9,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step51943 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,9,12,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step51944 : Forces 17 181 13 [1,3,0,0,0,10,11,0,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step28491 : Forces 17 181 12 [1,3,0,0,0,10,11,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51938⟩, step51939⟩, step51940⟩, True.intro⟩, True.intro⟩, step51941⟩, step51942⟩, True.intro⟩, step51943⟩, True.intro⟩, step51944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51945 : Forces 17 181 13 [1,3,0,0,0,10,0,11,0,9,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step51946 : Forces 17 181 13 [1,3,12,0,0,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86926 : Forces 17 181 15 [1,3,0,12,0,10,0,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86927 : Forces 17 181 15 [1,3,14,12,0,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a9473111ca40c51862883142),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step86928 : Forces 17 181 15 [1,3,0,12,14,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(209,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(208,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(208,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step134603 : Forces 17 181 17 [1,3,0,12,0,10,14,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159389 : Forces 17 181 18 [1,3,16,12,0,10,14,11,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159390 : Forces 17 181 18 [1,3,16,12,17,10,14,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835884d5a8c98940a49c524c),(286,p 0x4283586cc5a8b94940a49c4a4c),(857,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step159391 : Forces 17 181 18 [1,3,16,12,0,10,14,11,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 28 ?_
  decide +kernel

theorem step159392 : Forces 17 181 18 [1,3,16,12,0,10,14,11,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step159393 : Forces 17 181 18 [1,3,16,12,0,10,14,11,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step134604 : Forces 17 181 17 [1,3,16,12,0,10,14,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159391⟩, True.intro⟩, step159392⟩, True.intro⟩, step159393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134605 : Forces 17 181 17 [1,3,0,12,16,10,14,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(161,p 0x8506b109cb519312816938a4984a4a34618830c2),(323,p 0x8506b109ab519312816938a4984a4a34618830c2),(161,p 0x42835884d5a8c98940a49c524c34618830c2),(161,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134606 : Forces 17 181 17 [1,3,0,12,0,10,14,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step134607 : Forces 17 181 17 [1,3,0,12,0,10,14,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step134608 : Forces 17 181 17 [1,3,0,12,0,10,14,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step106853 : Forces 17 181 16 [1,3,0,12,0,10,14,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134604⟩, True.intro⟩, step134605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134606⟩, True.intro⟩, step134607⟩, True.intro⟩, step134608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86929 : Forces 17 181 15 [1,3,0,12,0,10,14,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106853
  decide +kernel

theorem step86930 : Forces 17 181 15 [1,3,0,12,0,10,0,11,14,9,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(112,p 0x2141ac4272d4316918b41728e622394834618830c2),(450,p 0x2141ac3e6ad4316918b41528e622394834618830c2),(337,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(225,p 0x16b58739c18c6),(786,p 0x39ce)] ?_
  decide +kernel

theorem step86931 : Forces 17 181 15 [1,3,0,12,0,10,0,11,0,9,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(145,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(435,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(145,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(434,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86932 : Forces 17 181 15 [1,3,0,12,0,10,0,11,0,9,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71177 : Forces 17 181 14 [1,3,0,12,0,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86927⟩, True.intro⟩, step86928⟩, True.intro⟩, step86929⟩, True.intro⟩, step86930⟩, True.intro⟩, step86931⟩, True.intro⟩, step86932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51947 : Forces 17 181 13 [1,3,0,12,0,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71177
  decide +kernel

theorem step51948 : Forces 17 181 13 [1,3,0,0,12,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(93,p 0x4283588505a8d98941928e61472913c718838c2),(370,p 0x42835884e5a8c98941528e612729134618830c2),(93,p 0x42835884e5a8c98941528e612728f34618830c2),(92,p 0x4283587cd5a8c98941528e612728f34618830c2),(93,p 0x4283586cc5a8c94941524e610728d2c518828c2),(370,p 0x94a439ce1c318818c2)] ?_
  decide +kernel

theorem step86933 : Forces 17 181 15 [1,3,0,0,0,10,12,11,0,9,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86934 : Forces 17 181 15 [1,3,14,0,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134609 : Forces 17 181 17 [1,3,0,14,0,10,12,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134610 : Forces 17 181 17 [1,3,16,14,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step134611 : Forces 17 181 17 [1,3,0,14,16,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(161,p 0x8506b109cb519312816938a4984a4a34618830c2),(323,p 0x8506b109ab519312816938a4984a4a34618830c2),(161,p 0x42835884d5a8c98940a49c524c34618830c2),(161,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159394 : Forces 17 181 18 [1,3,0,14,0,10,12,11,16,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step172984 : Forces 17 181 19 [1,3,17,14,0,10,12,11,16,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b3931ca40c51862883142),(4,p 0x42835884d5a862d22d6816b3911ca40c51862883142),(12,p 0x2141ac3a6ad4316916b4111ca40c51852882942),(8,p 0x2135ac3262d42d691e2948),(4,p 0x6b5a64b5a8314a),(2,p 0x1ad68b5ac294a)] ?_
  decide +kernel

theorem step172985 : Forces 17 181 19 [1,3,17,14,18,10,12,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 49 ?_
  decide +kernel

theorem step172986 : Forces 17 181 19 [1,3,17,14,0,10,12,11,16,9,18,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step172987 : Forces 17 181 19 [1,3,17,14,0,10,12,11,16,9,0,6,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step159395 : Forces 17 181 18 [1,3,17,14,0,10,12,11,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172986⟩, True.intro⟩, step172987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159396 : Forces 17 181 18 [1,3,0,14,17,10,12,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step159397 : Forces 17 181 18 [1,3,0,14,0,10,12,11,16,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step159398 : Forces 17 181 18 [1,3,0,14,0,10,12,11,16,9,0,6,17,8,5,2] [] Required := by
  refine collision 8 10 12 14 25 ?_
  decide +kernel

theorem step134612 : Forces 17 181 17 [1,3,0,14,0,10,12,11,16,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159395⟩, True.intro⟩, step159396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159397⟩, True.intro⟩, step159398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134613 : Forces 17 181 17 [1,3,0,14,0,10,12,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134614 : Forces 17 181 17 [1,3,0,14,0,10,12,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step106854 : Forces 17 181 16 [1,3,0,14,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134610⟩, True.intro⟩, step134611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134612⟩, True.intro⟩, step134613⟩, True.intro⟩, step134614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86935 : Forces 17 181 15 [1,3,0,14,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106854
  decide +kernel

theorem step134615 : Forces 17 181 17 [1,3,0,0,14,10,12,11,0,9,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step159399 : Forces 17 181 18 [1,3,16,0,14,10,12,11,0,9,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step159400 : Forces 17 181 18 [1,3,16,17,14,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step172988 : Forces 17 181 19 [1,3,16,0,14,10,12,11,17,9,0,6,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172989 : Forces 17 181 19 [1,3,16,18,14,10,12,11,17,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step172990 : Forces 17 181 19 [1,3,16,0,14,10,12,11,17,9,18,6,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step172991 : Forces 17 181 19 [1,3,16,0,14,10,12,11,17,9,0,6,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step159401 : Forces 17 181 18 [1,3,16,0,14,10,12,11,17,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step172988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172990⟩, True.intro⟩, step172991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159402 : Forces 17 181 18 [1,3,16,0,14,10,12,11,0,9,17,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step159403 : Forces 17 181 18 [1,3,16,0,14,10,12,11,0,9,0,6,17,8,5,2] [] Required := by
  refine collision 4 7 11 15 36 ?_
  decide +kernel

theorem step134616 : Forces 17 181 17 [1,3,16,0,14,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159401⟩, True.intro⟩, step159402⟩, True.intro⟩, step159403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134617 : Forces 17 181 17 [1,3,0,16,14,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(161,p 0x8506b109cb519312816938a4984a4a34618830c2),(323,p 0x8506b109ab519312816938a4984a4a34618830c2),(161,p 0x42835884d5a8c98940a49c524c34618830c2),(161,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134618 : Forces 17 181 17 [1,3,0,0,14,10,12,11,16,9,0,6,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step134619 : Forces 17 181 17 [1,3,0,0,14,10,12,11,0,9,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step134620 : Forces 17 181 17 [1,3,0,0,14,10,12,11,0,9,0,6,16,8,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step106855 : Forces 17 181 16 [1,3,0,0,14,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134616⟩, step134617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134618⟩, True.intro⟩, step134619⟩, True.intro⟩, step134620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86936 : Forces 17 181 15 [1,3,0,0,14,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106855
  decide +kernel

theorem step86937 : Forces 17 181 15 [1,3,0,0,0,10,12,11,14,9,0,6,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step86938 : Forces 17 181 15 [1,3,0,0,0,10,12,11,0,9,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step86939 : Forces 17 181 15 [1,3,0,0,0,10,12,11,0,9,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step71178 : Forces 17 181 14 [1,3,0,0,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86934⟩, step86935⟩, step86936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86937⟩, True.intro⟩, step86938⟩, True.intro⟩, step86939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51949 : Forces 17 181 13 [1,3,0,0,0,10,12,11,0,9,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71178
  decide +kernel

theorem step51950 : Forces 17 181 13 [1,3,0,0,0,10,0,11,12,9,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x42835884d5a862d231682e51cc4cf34618830c2),(87,p 0x4283587cd5a862d231682a51cc44f34618830c2),(258,p 0x42835874d5a862d231682a51cc44f34518828c2),(259,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(172,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(259,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step51951 : Forces 17 181 13 [1,3,0,0,0,10,0,11,0,9,12,6,0,8,5,2] [] Required := by
  refine priced 10006 [(33,p 0x42835841ab20d51b31283259cc4d134618830c2),(266,p 0x42835841ab1ed51931282e51cc4d134618830c2),(99,p 0x42835841ab1ed51931282e51cc45134618830c2),(299,p 0x42835841ab1ad51931282e51cc44f34618830c2),(82,p 0x6b5a25292239cc2c91c318818c2),(83,p 0x25292239cc2c91c318818c2),(83,p 0x94a439ce2c91c318818c2),(299,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step51952 : Forces 17 181 13 [1,3,0,0,0,10,0,11,0,9,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28492 : Forces 17 181 12 [1,3,0,0,0,10,0,11,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51946⟩, step51947⟩, step51948⟩, True.intro⟩, step51949⟩, True.intro⟩, step51950⟩, True.intro⟩, step51951⟩, True.intro⟩, step51952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
