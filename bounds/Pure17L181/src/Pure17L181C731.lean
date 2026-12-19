import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47802 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step47803 : Forces 17 181 13 [1,3,12,11,0,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47804 : Forces 17 181 13 [1,3,0,11,12,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(156,p 0x4283588505a8db2620e54a31441883c718838c2),(548,p 0x42835874d5a8cae520e4c8314398834518828c2),(89,p 0x427b5864c5a8cae520e44831439882c518828c2),(15,p 0x42735864c5a8cae520e44731431882c518828c2),(89,p 0x42735864c5a8caa520e44731431882c518828c2),(74,p 0x35ad3262d455321071e318a24418820c2)] ?_
  decide +kernel

theorem step84152 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step84153 : Forces 17 181 15 [1,3,14,11,0,12,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x2139ac3262d455321071a2948),(1428,p 0xd6b4c96b51544841c314a),(2857,p 0x4c8420294a)] ?_
  decide +kernel

theorem step84154 : Forces 17 181 15 [1,3,0,11,14,12,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x2141ac4282d46d92d0714830941442083c718838c2),(186,p 0x10a0d61d356a32b94838a418420a34618830c2),(185,p 0x10a0d61b316a32b948389418420a34618830c2),(555,p 0x264210)] ?_
  decide +kernel

theorem step131875 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157477 : Forces 17 181 18 [1,3,16,11,0,12,10,14,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step157478 : Forces 17 181 18 [1,3,16,11,17,12,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835874d5a8c96940a49c4a4c),(1,p 0x4283586cc5a8c94940a49c4a4c),(2,p 0x6b5a64b5a85252)] ?_
  decide +kernel

theorem step157479 : Forces 17 181 18 [1,3,16,11,0,12,10,14,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step157480 : Forces 17 181 18 [1,3,16,11,0,12,10,14,0,6,17,9,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0xe9ad61525281a2948)] ?_
  decide +kernel

theorem step157481 : Forces 17 181 18 [1,3,16,11,0,12,10,14,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 1 4 12 15 30 ?_
  decide +kernel

theorem step131876 : Forces 17 181 17 [1,3,16,11,0,12,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157479⟩, True.intro⟩, step157480⟩, True.intro⟩, step157481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131877 : Forces 17 181 17 [1,3,0,11,16,12,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131878 : Forces 17 181 17 [1,3,0,11,0,12,10,14,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131879 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131880 : Forces 17 181 17 [1,3,0,11,0,12,10,14,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104390 : Forces 17 181 16 [1,3,0,11,0,12,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131876⟩, True.intro⟩, step131877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131878⟩, True.intro⟩, step131879⟩, True.intro⟩, step131880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84155 : Forces 17 181 15 [1,3,0,11,0,12,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104390
  decide +kernel

theorem step131881 : Forces 17 181 17 [1,3,0,11,0,12,10,0,14,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131882 : Forces 17 181 17 [1,3,16,11,0,12,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131883 : Forces 17 181 17 [1,3,0,11,16,12,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(297,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(21,p 0x8506b0d98b50c5a4b94838a418420a34518828c2),(529,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step157482 : Forces 17 181 18 [1,3,0,11,0,12,10,16,14,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157483 : Forces 17 181 18 [1,3,17,11,0,12,10,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step157484 : Forces 17 181 18 [1,3,0,11,17,12,10,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step157485 : Forces 17 181 18 [1,3,0,11,0,12,10,16,14,6,17,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step157486 : Forces 17 181 18 [1,3,0,11,0,12,10,16,14,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131884 : Forces 17 181 17 [1,3,0,11,0,12,10,16,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157483⟩, True.intro⟩, step157484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157485⟩, True.intro⟩, step157486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131885 : Forces 17 181 17 [1,3,0,11,0,12,10,0,14,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131886 : Forces 17 181 17 [1,3,0,11,0,12,10,0,14,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104391 : Forces 17 181 16 [1,3,0,11,0,12,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131882⟩, True.intro⟩, step131883⟩, True.intro⟩, True.intro⟩, step131884⟩, True.intro⟩, True.intro⟩, step131885⟩, True.intro⟩, step131886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84156 : Forces 17 181 15 [1,3,0,11,0,12,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104391
  decide +kernel

theorem step84157 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step84158 : Forces 17 181 15 [1,3,0,11,0,12,10,0,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step67927 : Forces 17 181 14 [1,3,0,11,0,12,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84153⟩, True.intro⟩, step84154⟩, True.intro⟩, True.intro⟩, step84155⟩, step84156⟩, True.intro⟩, step84157⟩, True.intro⟩, step84158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47805 : Forces 17 181 13 [1,3,0,11,0,12,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67927
  decide +kernel

theorem step84159 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step84160 : Forces 17 181 15 [1,3,14,11,0,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f35ac3262d45494a079a2948),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step84161 : Forces 17 181 15 [1,3,0,11,14,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131887 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131888 : Forces 17 181 17 [1,3,16,11,0,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(448,p 0x10a0d61b316a325a5029271293111ca40a51852882942),(149,p 0x8506b0d98b51929281493911ca40a51852882942),(299,p 0x84d6b0c98b51529281a2948),(1044,p 0x74d6b0c98b51525281a2948)] ?_
  decide +kernel

theorem step131889 : Forces 17 181 17 [1,3,0,11,16,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x8506b109eb519312816938a4984a4a3c718838c2),(416,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131890 : Forces 17 181 17 [1,3,0,11,0,14,10,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131891 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step131892 : Forces 17 181 17 [1,3,0,11,0,14,10,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104392 : Forces 17 181 16 [1,3,0,11,0,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131888⟩, True.intro⟩, step131889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131890⟩, True.intro⟩, step131891⟩, True.intro⟩, step131892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84162 : Forces 17 181 15 [1,3,0,11,0,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104392
  decide +kernel

theorem step84163 : Forces 17 181 15 [1,3,0,11,0,0,10,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84164 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step84165 : Forces 17 181 15 [1,3,0,11,0,0,10,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67928 : Forces 17 181 14 [1,3,0,11,0,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84160⟩, True.intro⟩, step84161⟩, step84162⟩, True.intro⟩, True.intro⟩, step84163⟩, True.intro⟩, step84164⟩, True.intro⟩, step84165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47806 : Forces 17 181 13 [1,3,0,11,0,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67928
  decide +kernel

theorem step47807 : Forces 17 181 13 [1,3,0,11,0,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x4283586cd5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac421034529418c6)] ?_
  decide +kernel

theorem step47808 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10003 [(212,p 0x42835841ab20d51b64c41cba641483c718838c2),(63,p 0x42835841ab20d51b64c41caa641483c718838c2),(213,p 0x42835841ab20d51b64c41caa2394834618830c2),(12,p 0x42835839ab1ad51964b41c9a2394834518828c2),(100,p 0x42835835ab1ad5195ca41c8a239482c518828c2),(575,p 0x1ad69544841c796294824318818c2)] ?_
  decide +kernel

theorem step47809 : Forces 17 181 13 [1,3,0,11,0,0,10,0,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25783 : Forces 17 181 12 [1,3,0,11,0,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47803⟩, True.intro⟩, step47804⟩, step47805⟩, True.intro⟩, step47806⟩, step47807⟩, True.intro⟩, step47808⟩, True.intro⟩, step47809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47810 : Forces 17 181 13 [1,3,0,0,11,0,10,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41ca92628f34618830c2),(4,p 0x8506b109ab5195cb41ca90628f34618830c2),(12,p 0x8506b0e9ab5195ca41c990628f34518828c2),(8,p 0x84d6b0c98b51754941c88e628b24418820c2),(4,p 0xd6b4c96b51544841c78c62891c318818c2),(2,p 0x35ad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step47811 : Forces 17 181 13 [1,3,12,0,11,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47812 : Forces 17 181 13 [1,3,0,12,11,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(156,p 0x4283588505a8db2620e54a31441883c718838c2),(548,p 0x42835874d5a8cae520e4c8314398834518828c2),(89,p 0x427b5864c5a8cae520e44831439882c518828c2),(15,p 0x42735864c5a8cae520e44731431882c518828c2),(89,p 0x42735864c5a8caa520e44731431882c518828c2),(74,p 0x35ad3262d455321071e318a24418820c2)] ?_
  decide +kernel

theorem step47813 : Forces 17 181 13 [1,3,0,0,11,12,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step84166 : Forces 17 181 15 [1,3,0,0,11,0,10,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step84167 : Forces 17 181 15 [1,3,14,0,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84168 : Forces 17 181 15 [1,3,0,14,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step131893 : Forces 17 181 17 [1,3,0,0,11,14,10,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157487 : Forces 17 181 18 [1,3,16,0,11,14,10,12,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157488 : Forces 17 181 18 [1,3,16,17,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step157489 : Forces 17 181 18 [1,3,16,0,11,14,10,12,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step157490 : Forces 17 181 18 [1,3,16,0,11,14,10,12,0,6,17,9,0,8,5,2] [] Required := by
  refine priced 17 [(1,p 0x8506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step157491 : Forces 17 181 18 [1,3,16,0,11,14,10,12,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step131894 : Forces 17 181 17 [1,3,16,0,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157489⟩, True.intro⟩, step157490⟩, True.intro⟩, step157491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131895 : Forces 17 181 17 [1,3,0,16,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131896 : Forces 17 181 17 [1,3,0,0,11,14,10,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131897 : Forces 17 181 17 [1,3,0,0,11,14,10,12,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step131898 : Forces 17 181 17 [1,3,0,0,11,14,10,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104393 : Forces 17 181 16 [1,3,0,0,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131894⟩, step131895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131896⟩, True.intro⟩, step131897⟩, True.intro⟩, step131898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84169 : Forces 17 181 15 [1,3,0,0,11,14,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104393
  decide +kernel

theorem step84170 : Forces 17 181 15 [1,3,0,0,11,0,10,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step84171 : Forces 17 181 15 [1,3,0,0,11,0,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step84172 : Forces 17 181 15 [1,3,0,0,11,0,10,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67929 : Forces 17 181 14 [1,3,0,0,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84167⟩, step84168⟩, True.intro⟩, step84169⟩, True.intro⟩, True.intro⟩, step84170⟩, True.intro⟩, step84171⟩, True.intro⟩, step84172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47814 : Forces 17 181 13 [1,3,0,0,11,0,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67929
  decide +kernel

theorem step84173 : Forces 17 181 15 [1,3,0,0,11,0,10,0,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step84174 : Forces 17 181 15 [1,3,14,0,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step84175 : Forces 17 181 15 [1,3,0,14,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692e520e44831439882c518828c2)] ?_
  decide +kernel

theorem step131899 : Forces 17 181 17 [1,3,0,0,11,14,10,0,12,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step157492 : Forces 17 181 18 [1,3,16,0,11,14,10,0,12,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step157493 : Forces 17 181 18 [1,3,16,17,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0e9ab50c5a4b948389418420a),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step157494 : Forces 17 181 18 [1,3,16,0,11,14,10,17,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step157495 : Forces 17 181 18 [1,3,16,0,11,14,10,0,12,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step157496 : Forces 17 181 18 [1,3,16,0,11,14,10,0,12,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step131900 : Forces 17 181 17 [1,3,16,0,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157494⟩, True.intro⟩, True.intro⟩, step157495⟩, True.intro⟩, step157496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131901 : Forces 17 181 17 [1,3,0,16,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(297,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(21,p 0x8506b0d98b50c5a4b94838a418420a34518828c2),(529,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step131902 : Forces 17 181 17 [1,3,0,0,11,14,10,16,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9993 [(67,p 0x8506b10a0b50d5a462d0316716b3113c718838c2),(201,p 0x4283588505a86ad2316818b39134618830c2),(604,p 0x2141ac3662d4316916b40f2c518828c2)] ?_
  decide +kernel

theorem step131903 : Forces 17 181 17 [1,3,0,0,11,14,10,0,12,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step131904 : Forces 17 181 17 [1,3,0,0,11,14,10,0,12,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104394 : Forces 17 181 16 [1,3,0,0,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131900⟩, step131901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131902⟩, True.intro⟩, True.intro⟩, step131903⟩, True.intro⟩, step131904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84176 : Forces 17 181 15 [1,3,0,0,11,14,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104394
  decide +kernel

theorem step84177 : Forces 17 181 15 [1,3,0,0,11,0,10,14,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step84178 : Forces 17 181 15 [1,3,0,0,11,0,10,0,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 9997 [(42,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(211,p 0x2141ac20d5906a86b5264c41cb9462913c718838c2),(42,p 0x2141ac20d5906a86b5264c41ca92628f34518828c2),(85,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(42,p 0x10a0d60e6ac6b545ca41c990628f2c518828c2),(337,p 0x8506b06b565ca41c890628f2c518828c2),(507,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step84179 : Forces 17 181 15 [1,3,0,0,11,0,10,0,12,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step67930 : Forces 17 181 14 [1,3,0,0,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84174⟩, step84175⟩, True.intro⟩, step84176⟩, True.intro⟩, step84177⟩, True.intro⟩, True.intro⟩, step84178⟩, True.intro⟩, step84179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47815 : Forces 17 181 13 [1,3,0,0,11,0,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67930
  decide +kernel

theorem step47816 : Forces 17 181 13 [1,3,0,0,11,0,10,0,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10003 [(104,p 0x42835841ab20d51b64c41cb9462913c718838c2),(313,p 0x42835841ab20d51b64c41ca9262913c718838c2),(208,p 0x42835839ab1ad5195ca41c890628f2c518828c2),(208,p 0x6b5a55121070c630b1c318818c2),(417,p 0x6b5a55121070c63091c318818c2)] ?_
  decide +kernel

theorem step47817 : Forces 17 181 13 [1,3,0,0,11,0,10,0,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41ca92628f34618830c2),(4,p 0x109ab5195cb41ca90628f34618830c2),(12,p 0xe9ab5195ca41c990628f34518828c2),(8,p 0xc98b51754941c88e628b24418820c2),(4,p 0xc96b51544841c78c62891c318818c2),(2,p 0x16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step25784 : Forces 17 181 12 [1,3,0,0,11,0,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47811⟩, step47812⟩, True.intro⟩, step47813⟩, True.intro⟩, step47814⟩, step47815⟩, True.intro⟩, step47816⟩, True.intro⟩, step47817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47818 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step47819 : Forces 17 181 13 [1,3,12,0,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step84180 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step84181 : Forces 17 181 15 [1,3,14,12,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step84182 : Forces 17 181 15 [1,3,0,12,14,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(370,p 0x2141ac4282d46d92d0714830941442083c718838c2),(186,p 0x10a0d61d356a32b94838a418420a34618830c2),(185,p 0x10a0d61b316a32b948389418420a34618830c2),(555,p 0x264210)] ?_
  decide +kernel

theorem step131905 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157497 : Forces 17 181 18 [1,3,16,12,0,11,10,14,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step157498 : Forces 17 181 18 [1,3,16,12,17,11,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 28 ?_
  decide +kernel

theorem step157499 : Forces 17 181 18 [1,3,16,12,0,11,10,14,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 31 ?_
  decide +kernel

theorem step157500 : Forces 17 181 18 [1,3,16,12,0,11,10,14,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step157501 : Forces 17 181 18 [1,3,16,12,0,11,10,14,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step131906 : Forces 17 181 17 [1,3,16,12,0,11,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157499⟩, True.intro⟩, step157500⟩, True.intro⟩, step157501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131907 : Forces 17 181 17 [1,3,0,12,16,11,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step157502 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157503 : Forces 17 181 18 [1,3,17,12,0,11,10,14,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step157504 : Forces 17 181 18 [1,3,0,12,17,11,10,14,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step172550 : Forces 17 181 19 [1,3,0,12,0,11,10,14,16,6,17,9,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step172551 : Forces 17 181 19 [1,3,18,12,0,11,10,14,16,6,17,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step172552 : Forces 17 181 19 [1,3,0,12,18,11,10,14,16,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step172553 : Forces 17 181 19 [1,3,0,12,0,11,10,14,16,6,17,9,18,8,5,2] [] Required := by
  refine collision 10 12 12 14 26 ?_
  decide +kernel

theorem step157505 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,6,17,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172551⟩, True.intro⟩, step172552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157506 : Forces 17 181 18 [1,3,0,12,0,11,10,14,16,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131908 : Forces 17 181 17 [1,3,0,12,0,11,10,14,16,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157503⟩, True.intro⟩, step157504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157505⟩, True.intro⟩, step157506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157507 : Forces 17 181 18 [1,3,0,12,0,11,10,14,0,6,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157508 : Forces 17 181 18 [1,3,17,12,0,11,10,14,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step157509 : Forces 17 181 18 [1,3,0,12,17,11,10,14,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x42835841ab20d519312818938b498524a3c718838c2),(334,p 0x2141ac20d58e6a8c98940b49c524c3c618830c2)] ?_
  decide +kernel

theorem step157510 : Forces 17 181 18 [1,3,0,12,0,11,10,14,17,6,16,9,0,8,5,2] [] Required := by
  refine collision 7 9 9 12 31 ?_
  decide +kernel

theorem step157511 : Forces 17 181 18 [1,3,0,12,0,11,10,14,0,6,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step131909 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157508⟩, True.intro⟩, step157509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131910 : Forces 17 181 17 [1,3,0,12,0,11,10,14,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104395 : Forces 17 181 16 [1,3,0,12,0,11,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131906⟩, True.intro⟩, step131907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131908⟩, True.intro⟩, step131909⟩, True.intro⟩, step131910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84183 : Forces 17 181 15 [1,3,0,12,0,11,10,14,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104395
  decide +kernel

theorem step131911 : Forces 17 181 17 [1,3,0,12,0,11,10,0,14,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131912 : Forces 17 181 17 [1,3,16,12,0,11,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131913 : Forces 17 181 17 [1,3,0,12,16,11,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(297,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(21,p 0x8506b0d98b50c5a4b94838a418420a34518828c2),(529,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step157512 : Forces 17 181 18 [1,3,0,12,0,11,10,16,14,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157513 : Forces 17 181 18 [1,3,17,12,0,11,10,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step157514 : Forces 17 181 18 [1,3,0,12,17,11,10,16,14,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step157515 : Forces 17 181 18 [1,3,0,12,0,11,10,16,14,6,17,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step157516 : Forces 17 181 18 [1,3,0,12,0,11,10,16,14,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 9 12 15 30 ?_
  decide +kernel

theorem step131914 : Forces 17 181 17 [1,3,0,12,0,11,10,16,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157513⟩, True.intro⟩, step157514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157515⟩, True.intro⟩, step157516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131915 : Forces 17 181 17 [1,3,0,12,0,11,10,0,14,6,16,9,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac83543da932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(196,p 0x1ad688420294a1c318818c2),(393,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131916 : Forces 17 181 17 [1,3,0,12,0,11,10,0,14,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104396 : Forces 17 181 16 [1,3,0,12,0,11,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131912⟩, True.intro⟩, step131913⟩, True.intro⟩, True.intro⟩, step131914⟩, True.intro⟩, True.intro⟩, step131915⟩, True.intro⟩, step131916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84184 : Forces 17 181 15 [1,3,0,12,0,11,10,0,14,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104396
  decide +kernel

theorem step84185 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step84186 : Forces 17 181 15 [1,3,0,12,0,11,10,0,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67931 : Forces 17 181 14 [1,3,0,12,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84181⟩, True.intro⟩, step84182⟩, True.intro⟩, True.intro⟩, step84183⟩, step84184⟩, True.intro⟩, step84185⟩, True.intro⟩, step84186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47820 : Forces 17 181 13 [1,3,0,12,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67931
  decide +kernel

theorem step47821 : Forces 17 181 13 [1,3,0,0,12,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x4283588505a8db25a0e29061482913c718838c2),(223,p 0x4283586cc5a8caa520e250610828d2c518828c2),(444,p 0x6b5a2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step84187 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step84188 : Forces 17 181 15 [1,3,14,0,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step131917 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131918 : Forces 17 181 17 [1,3,16,14,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step131919 : Forces 17 181 17 [1,3,0,14,16,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131920 : Forces 17 181 17 [1,3,0,14,0,11,10,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131921 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step131922 : Forces 17 181 17 [1,3,0,14,0,11,10,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104397 : Forces 17 181 16 [1,3,0,14,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131918⟩, True.intro⟩, step131919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131920⟩, True.intro⟩, step131921⟩, True.intro⟩, step131922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84189 : Forces 17 181 15 [1,3,0,14,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104397
  decide +kernel

theorem step131923 : Forces 17 181 17 [1,3,0,0,14,11,10,12,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157517 : Forces 17 181 18 [1,3,16,0,14,11,10,12,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157518 : Forces 17 181 18 [1,3,16,17,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step157519 : Forces 17 181 18 [1,3,16,0,14,11,10,12,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step157520 : Forces 17 181 18 [1,3,16,0,14,11,10,12,0,6,17,9,0,8,5,2] [] Required := by
  refine priced 17 [(1,p 0x8506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step157521 : Forces 17 181 18 [1,3,16,0,14,11,10,12,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step131924 : Forces 17 181 17 [1,3,16,0,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157519⟩, True.intro⟩, step157520⟩, True.intro⟩, step157521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131925 : Forces 17 181 17 [1,3,0,16,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step131926 : Forces 17 181 17 [1,3,0,0,14,11,10,12,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131927 : Forces 17 181 17 [1,3,0,0,14,11,10,12,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step131928 : Forces 17 181 17 [1,3,0,0,14,11,10,12,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104398 : Forces 17 181 16 [1,3,0,0,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131924⟩, step131925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131926⟩, True.intro⟩, step131927⟩, True.intro⟩, step131928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84190 : Forces 17 181 15 [1,3,0,0,14,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104398
  decide +kernel

theorem step84191 : Forces 17 181 15 [1,3,0,0,0,11,10,12,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84192 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10005 [(155,p 0x2141ac20d5906a8d98940c49c5a4c4d134618830c2),(388,p 0x2141ac20d5906a8c98940b49c524c45134618830c2),(1085,p 0xd6b452523491c318818c2),(77,p 0xd6b452522c91c318818c2),(1241,p 0x2108)] ?_
  decide +kernel

theorem step84193 : Forces 17 181 15 [1,3,0,0,0,11,10,12,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67932 : Forces 17 181 14 [1,3,0,0,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84188⟩, step84189⟩, step84190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84191⟩, True.intro⟩, step84192⟩, True.intro⟩, step84193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47822 : Forces 17 181 13 [1,3,0,0,0,11,10,12,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67932
  decide +kernel

theorem step84194 : Forces 17 181 15 [1,3,0,0,0,11,10,0,12,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step84195 : Forces 17 181 15 [1,3,14,0,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step131929 : Forces 17 181 17 [1,3,0,14,0,11,10,0,12,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131930 : Forces 17 181 17 [1,3,16,14,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step131931 : Forces 17 181 17 [1,3,0,14,16,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(297,p 0x10a0d621416a1ab499310716830a41442083c718838c2),(21,p 0x8506b0d98b50c5a4b94838a418420a34518828c2),(529,p 0x4283586cc5a862d254a41c4a0c2c518828c2),(191,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step131932 : Forces 17 181 17 [1,3,0,14,0,11,10,16,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(220,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(183,p 0x4283586cc5a862d22d682239482c518828c2),(769,p 0x2139ac3262d42d691e314824418820c2),(147,p 0x5cb5a8294a1c318818c2)] ?_
  decide +kernel

theorem step131933 : Forces 17 181 17 [1,3,0,14,0,11,10,0,12,6,16,9,0,8,5,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0d6106ac83543da932620e2d062a41483c718838c2),(392,p 0x2139ac2a4a0e21061e314824418820c2),(196,p 0x1ad688420294a1c318818c2),(393,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131934 : Forces 17 181 17 [1,3,0,14,0,11,10,0,12,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step104399 : Forces 17 181 16 [1,3,0,14,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131930⟩, True.intro⟩, step131931⟩, True.intro⟩, True.intro⟩, step131932⟩, True.intro⟩, True.intro⟩, step131933⟩, True.intro⟩, step131934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84196 : Forces 17 181 15 [1,3,0,14,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104399
  decide +kernel

theorem step84197 : Forces 17 181 15 [1,3,0,0,14,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(303,p 0x2141ac4282d4396932620e2d061482913c718838c2),(404,p 0x2141ac3662d431692a520e250610828f2c518828c2),(51,p 0x10a0d619316a18b495290712830d24418820c2),(505,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step84198 : Forces 17 181 15 [1,3,0,0,0,11,10,14,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84199 : Forces 17 181 15 [1,3,0,0,0,11,10,0,12,6,14,9,0,8,5,2] [] Required := by
  refine priced 10007 [(417,p 0x2141ac20d5906a883526cc41c620c5513c718838c2),(416,p 0x35ad22420e3491c318818c2),(834,p 0xd6b442102c91c318818c2),(1666,p 0x2108)] ?_
  decide +kernel

theorem step84200 : Forces 17 181 15 [1,3,0,0,0,11,10,0,12,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step67933 : Forces 17 181 14 [1,3,0,0,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84195⟩, step84196⟩, step84197⟩, True.intro⟩, True.intro⟩, step84198⟩, True.intro⟩, True.intro⟩, step84199⟩, True.intro⟩, step84200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47823 : Forces 17 181 13 [1,3,0,0,0,11,10,0,12,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67933
  decide +kernel

theorem step47824 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step47825 : Forces 17 181 13 [1,3,0,0,0,11,10,0,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step25785 : Forces 17 181 12 [1,3,0,0,0,11,10,0,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47819⟩, step47820⟩, step47821⟩, True.intro⟩, True.intro⟩, step47822⟩, step47823⟩, True.intro⟩, step47824⟩, True.intro⟩, step47825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
