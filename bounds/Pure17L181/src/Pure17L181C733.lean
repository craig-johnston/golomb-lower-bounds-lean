import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47850 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47851 : Forces 17 181 13 [1,3,12,0,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step84250 : Forces 17 181 15 [1,3,0,12,0,11,0,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step84251 : Forces 17 181 15 [1,3,14,12,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(476,p 0x213dac3262d45ca4a0890730f18a40a51852882942),(476,p 0x426b5864c5a8a94941120e61a3148),(1429,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step84252 : Forces 17 181 15 [1,3,0,12,14,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step131989 : Forces 17 181 17 [1,3,0,12,0,11,14,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131990 : Forces 17 181 17 [1,3,16,12,0,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(111,p 0x10a0d621396a326250292714931120a40c51862883142),(222,p 0x10a0d61d356a325a5029271493111ca40c51862883142),(445,p 0x84e6b0c98b51529281e3148),(1111,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step131991 : Forces 17 181 17 [1,3,0,12,16,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(213,p 0x42835884e5a8c98940b49c524c3c618830c2),(425,p 0x42835874d5a8c98940a49c524c34618830c2),(213,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step157558 : Forces 17 181 18 [1,3,0,12,0,11,14,10,16,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step157559 : Forces 17 181 18 [1,3,17,12,0,11,14,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step157560 : Forces 17 181 18 [1,3,0,12,17,11,14,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step157561 : Forces 17 181 18 [1,3,0,12,0,11,14,10,16,6,17,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step157562 : Forces 17 181 18 [1,3,0,12,0,11,14,10,16,6,0,9,17,8,5,2] [] Required := by
  refine collision 7 10 12 16 32 ?_
  decide +kernel

theorem step131992 : Forces 17 181 17 [1,3,0,12,0,11,14,10,16,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157559⟩, True.intro⟩, step157560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157561⟩, True.intro⟩, step157562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131993 : Forces 17 181 17 [1,3,0,12,0,11,14,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step131994 : Forces 17 181 17 [1,3,0,12,0,11,14,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104409 : Forces 17 181 16 [1,3,0,12,0,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131990⟩, True.intro⟩, step131991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131992⟩, True.intro⟩, step131993⟩, True.intro⟩, step131994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84253 : Forces 17 181 15 [1,3,0,12,0,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104409
  decide +kernel

theorem step84254 : Forces 17 181 15 [1,3,0,12,0,11,0,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(139,p 0x2141ac4272d4316918b41728e622394834618830c2),(278,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(208,p 0x2141ac3662d4316918b41528e62239482c518828c2),(208,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(209,p 0x109cd619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step84255 : Forces 17 181 15 [1,3,0,12,0,11,0,10,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10002 [(625,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(104,p 0x84d6b0b94941120e61a294824418820c2),(104,p 0x74d6b0b94941120e61a294824418820c2),(105,p 0x74d6b0b9494111ce61a294824418820c2),(104,p 0xd6b4a9294111ce61a294824418820c2)] ?_
  decide +kernel

theorem step84256 : Forces 17 181 15 [1,3,0,12,0,11,0,10,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step67941 : Forces 17 181 14 [1,3,0,12,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84251⟩, True.intro⟩, step84252⟩, True.intro⟩, step84253⟩, True.intro⟩, step84254⟩, True.intro⟩, step84255⟩, True.intro⟩, step84256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47852 : Forces 17 181 13 [1,3,0,12,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67941
  decide +kernel

theorem step84257 : Forces 17 181 15 [1,3,0,0,12,11,0,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step131995 : Forces 17 181 17 [1,3,14,0,12,11,0,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step131996 : Forces 17 181 17 [1,3,14,16,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 5002 [(435,p 0x2141ac3a6ad464b4a0a92730839439c8),(217,p 0x35ad325ad429292239cc)] ?_
  decide +kernel

theorem step177005 : Forces 17 181 20 [1,3,14,0,12,11,16,10,0,6,0,9,0,8,5,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step177006 : Forces 17 181 20 [1,3,14,19,12,11,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step177845 : Forces 17 181 21 [1,3,14,0,12,11,16,10,19,6,0,9,0,8,5,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177846 : Forces 17 181 21 [1,3,14,20,12,11,16,10,19,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 37 ?_
  decide +kernel

theorem step177847 : Forces 17 181 21 [1,3,14,0,12,11,16,10,19,6,20,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177848 : Forces 17 181 21 [1,3,14,0,12,11,16,10,19,6,0,9,20,8,5,2] [] Required := by
  refine collision 7 10 12 16 35 ?_
  decide +kernel

theorem step177007 : Forces 17 181 20 [1,3,14,0,12,11,16,10,19,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step177845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177847⟩, True.intro⟩, step177848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177849 : Forces 17 181 21 [1,3,14,0,12,11,16,10,0,6,19,9,0,8,5,2] [20] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step177850 : Forces 17 181 21 [1,3,14,20,12,11,16,10,0,6,19,9,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step177851 : Forces 17 181 21 [1,3,14,0,12,11,16,10,20,6,19,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step177852 : Forces 17 181 21 [1,3,14,0,12,11,16,10,0,6,19,9,20,8,5,2] [] Required := by
  refine collision 10 12 12 14 28 ?_
  decide +kernel

theorem step177008 : Forces 17 181 20 [1,3,14,0,12,11,16,10,0,6,19,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step177849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177009 : Forces 17 181 20 [1,3,14,0,12,11,16,10,0,6,0,9,19,8,5,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step172555 : Forces 17 181 19 [1,3,14,0,12,11,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step177005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177007⟩, True.intro⟩, step177008⟩, True.intro⟩, step177009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157563 : Forces 17 181 18 [1,3,14,0,12,11,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 0 3 ?_ step172555
  decide +kernel

theorem step131997 : Forces 17 181 17 [1,3,14,0,12,11,16,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 1 3 ?_ step157563
  decide +kernel

theorem step131998 : Forces 17 181 17 [1,3,14,0,12,11,0,10,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step131999 : Forces 17 181 17 [1,3,14,0,12,11,0,10,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0d6106ac735464c4a0a94730839478c41862083102),(238,p 0x10a0d60e6ac6b5464c4a0a94730839478c41862083102),(715,p 0xd6b452524473982108)] ?_
  decide +kernel

theorem step132000 : Forces 17 181 17 [1,3,14,0,12,11,0,10,0,6,0,9,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a0b94730939478c41862083102),(4,p 0x426ad464b4a0b94730839478c41862083102),(12,p 0x3a6ad464b4a0a92730839478c41852082902),(8,p 0x3262d45ca4a0990730739458841842082102),(4,p 0x64b5a852524473982108),(2,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step104410 : Forces 17 181 16 [1,3,14,0,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step131995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131996⟩, True.intro⟩, True.intro⟩, step131997⟩, True.intro⟩, step131998⟩, True.intro⟩, step131999⟩, True.intro⟩, step132000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84258 : Forces 17 181 15 [1,3,14,0,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104410
  decide +kernel

theorem step84259 : Forces 17 181 15 [1,3,0,14,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x2141ac3e6ad464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step132001 : Forces 17 181 17 [1,3,0,0,12,11,14,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157564 : Forces 17 181 18 [1,3,16,0,12,11,14,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157565 : Forces 17 181 18 [1,3,16,17,12,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step157566 : Forces 17 181 18 [1,3,16,0,12,11,14,10,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step157567 : Forces 17 181 18 [1,3,16,0,12,11,14,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step157568 : Forces 17 181 18 [1,3,16,0,12,11,14,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 5 7 12 14 25 ?_
  decide +kernel

theorem step132002 : Forces 17 181 17 [1,3,16,0,12,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157566⟩, True.intro⟩, step157567⟩, True.intro⟩, step157568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132003 : Forces 17 181 17 [1,3,0,16,12,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(213,p 0x42835884e5a8c98940b49c524c3c618830c2),(425,p 0x42835874d5a8c98940a49c524c34618830c2),(213,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step132004 : Forces 17 181 17 [1,3,0,0,12,11,14,10,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x42835884f5a862d2316816b39134618830c2),(416,p 0x2141ac3662d4316916b40f2c518828c2)] ?_
  decide +kernel

theorem step132005 : Forces 17 181 17 [1,3,0,0,12,11,14,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step132006 : Forces 17 181 17 [1,3,0,0,12,11,14,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104411 : Forces 17 181 16 [1,3,0,0,12,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132002⟩, step132003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132004⟩, True.intro⟩, step132005⟩, True.intro⟩, step132006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84260 : Forces 17 181 15 [1,3,0,0,12,11,14,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104411
  decide +kernel

theorem step84261 : Forces 17 181 15 [1,3,0,0,12,11,0,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9999 [(296,p 0x2141ac4272d4316918b41728e612728f34618830c2),(148,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(445,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(74,p 0x6b5a64b5a888e73091c318818c2),(148,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step84262 : Forces 17 181 15 [1,3,0,0,12,11,0,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step84263 : Forces 17 181 15 [1,3,0,0,12,11,0,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step67942 : Forces 17 181 14 [1,3,0,0,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84258⟩, step84259⟩, True.intro⟩, True.intro⟩, step84260⟩, True.intro⟩, step84261⟩, True.intro⟩, step84262⟩, True.intro⟩, step84263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47853 : Forces 17 181 13 [1,3,0,0,12,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67942
  decide +kernel

theorem step84264 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step84265 : Forces 17 181 15 [1,3,14,0,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step132007 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step132008 : Forces 17 181 17 [1,3,16,14,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step157569 : Forces 17 181 18 [1,3,0,14,16,11,12,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step172556 : Forces 17 181 19 [1,3,17,14,16,11,12,10,0,6,0,9,0,8,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step172557 : Forces 17 181 19 [1,3,17,14,16,11,12,10,18,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step172558 : Forces 17 181 19 [1,3,17,14,16,11,12,10,0,6,18,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step172559 : Forces 17 181 19 [1,3,17,14,16,11,12,10,0,6,0,9,18,8,5,2] [] Required := by
  refine collision 5 8 12 16 33 ?_
  decide +kernel

theorem step157570 : Forces 17 181 18 [1,3,17,14,16,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172557⟩, True.intro⟩, step172558⟩, True.intro⟩, step172559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157571 : Forces 17 181 18 [1,3,0,14,16,11,12,10,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157572 : Forces 17 181 18 [1,3,0,14,16,11,12,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157573 : Forces 17 181 18 [1,3,0,14,16,11,12,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step132009 : Forces 17 181 17 [1,3,0,14,16,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157571⟩, True.intro⟩, step157572⟩, True.intro⟩, step157573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132010 : Forces 17 181 17 [1,3,0,14,0,11,12,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step132011 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step132012 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104412 : Forces 17 181 16 [1,3,0,14,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132008⟩, True.intro⟩, step132009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132010⟩, True.intro⟩, step132011⟩, True.intro⟩, step132012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84266 : Forces 17 181 15 [1,3,0,14,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104412
  decide +kernel

theorem step132013 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157574 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157575 : Forces 17 181 18 [1,3,16,17,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step157576 : Forces 17 181 18 [1,3,16,0,14,11,12,10,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157577 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157578 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 12 14 25 ?_
  decide +kernel

theorem step132014 : Forces 17 181 17 [1,3,16,0,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157576⟩, True.intro⟩, step157577⟩, True.intro⟩, step157578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132015 : Forces 17 181 17 [1,3,0,16,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step132016 : Forces 17 181 17 [1,3,0,0,14,11,12,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step132017 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step132018 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104413 : Forces 17 181 16 [1,3,0,0,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132014⟩, step132015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132016⟩, True.intro⟩, step132017⟩, True.intro⟩, step132018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84267 : Forces 17 181 15 [1,3,0,0,14,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104413
  decide +kernel

theorem step84268 : Forces 17 181 15 [1,3,0,0,0,11,12,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84269 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step84270 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67943 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84265⟩, step84266⟩, step84267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84268⟩, True.intro⟩, step84269⟩, True.intro⟩, step84270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47854 : Forces 17 181 13 [1,3,0,0,0,11,12,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67943
  decide +kernel

theorem step47855 : Forces 17 181 13 [1,3,0,0,0,11,0,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9996 [(317,p 0x42835874d5a862d231682a51cc44f34618830c2),(635,p 0x4283586cd5a862d231682a51cc44d2c518828c2),(159,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step47856 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,6,12,9,0,8,5,2] [] Required := by
  refine priced 10001 [(336,p 0x42835841ab20d51b31283259cc4d13c618830c2),(268,p 0x42835841ab20d51931282e51cc45134618830c2),(805,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step47857 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,6,0,9,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25794 : Forces 17 181 12 [1,3,0,0,0,11,0,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47851⟩, step47852⟩, step47853⟩, True.intro⟩, step47854⟩, True.intro⟩, step47855⟩, True.intro⟩, step47856⟩, True.intro⟩, step47857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47858 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,6,0,9,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step47859 : Forces 17 181 13 [1,3,12,0,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step84271 : Forces 17 181 15 [1,3,0,12,0,0,11,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step84272 : Forces 17 181 15 [1,3,14,12,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f35ac3262d45494a079a2948),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step84273 : Forces 17 181 15 [1,3,0,12,14,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step132019 : Forces 17 181 17 [1,3,0,12,0,14,11,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157579 : Forces 17 181 18 [1,3,16,12,0,14,11,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step157580 : Forces 17 181 18 [1,3,16,12,17,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 4 6 31 ?_
  decide +kernel

theorem step157581 : Forces 17 181 18 [1,3,16,12,0,14,11,10,17,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(526,p 0x2141ac3a6ad4316918b4111ca40c51862883142),(1053,p 0xf9ad619316a1a2948)] ?_
  decide +kernel

theorem step157582 : Forces 17 181 18 [1,3,16,12,0,14,11,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 0 4 9 12 32 ?_
  decide +kernel

theorem step157583 : Forces 17 181 18 [1,3,16,12,0,14,11,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 0 4 12 16 32 ?_
  decide +kernel

theorem step132020 : Forces 17 181 17 [1,3,16,12,0,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157581⟩, True.intro⟩, step157582⟩, True.intro⟩, step157583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157584 : Forces 17 181 18 [1,3,0,12,16,14,11,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step157585 : Forces 17 181 18 [1,3,17,12,16,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157586 : Forces 17 181 18 [1,3,0,12,16,14,11,10,17,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step157587 : Forces 17 181 18 [1,3,0,12,16,14,11,10,0,6,17,9,0,8,5,2] [] Required := by
  refine priced 23 [(1,p 0x2141ac20d58e6a8c98940b49c524c34618830c2),(1,p 0x10a0d60d6acc96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step157588 : Forces 17 181 18 [1,3,0,12,16,14,11,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 12 15 30 ?_
  decide +kernel

theorem step132021 : Forces 17 181 17 [1,3,0,12,16,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157586⟩, True.intro⟩, step157587⟩, True.intro⟩, step157588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132022 : Forces 17 181 17 [1,3,0,12,0,14,11,10,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(220,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(183,p 0x4283586cc5a862d22d682239482c518828c2),(769,p 0x2139ac3262d42d691e314824418820c2),(147,p 0x5cb5a8294a1c318818c2)] ?_
  decide +kernel

theorem step132023 : Forces 17 181 17 [1,3,0,12,0,14,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step132024 : Forces 17 181 17 [1,3,0,12,0,14,11,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step104414 : Forces 17 181 16 [1,3,0,12,0,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132020⟩, True.intro⟩, step132021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132022⟩, True.intro⟩, step132023⟩, True.intro⟩, step132024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84274 : Forces 17 181 15 [1,3,0,12,0,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104414
  decide +kernel

theorem step84275 : Forces 17 181 15 [1,3,0,12,0,0,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a099e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84276 : Forces 17 181 15 [1,3,0,12,0,0,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(334,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(666,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step84277 : Forces 17 181 15 [1,3,0,12,0,0,11,10,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67944 : Forces 17 181 14 [1,3,0,12,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84272⟩, True.intro⟩, step84273⟩, step84274⟩, True.intro⟩, True.intro⟩, step84275⟩, True.intro⟩, step84276⟩, True.intro⟩, step84277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47860 : Forces 17 181 13 [1,3,0,12,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67944
  decide +kernel

theorem step84278 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step84279 : Forces 17 181 15 [1,3,14,0,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(789,p 0x2141ac3662d464b4a0524e44831468a41852082902),(264,p 0x2141ac3662d45ca4a0524e44831468a41852082902),(526,p 0x6b5a5cb5a852523c63142108),(1053,p 0xb5ac318c)] ?_
  decide +kernel

theorem step84280 : Forces 17 181 15 [1,3,0,14,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(233,p 0x2141ac4282d464c4a0624e54931441883c718838c2),(697,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(233,p 0x2d6b12948631818c6)] ?_
  decide +kernel

theorem step132025 : Forces 17 181 17 [1,3,0,0,12,14,11,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157589 : Forces 17 181 18 [1,3,16,0,12,14,11,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157590 : Forces 17 181 18 [1,3,16,17,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step157591 : Forces 17 181 18 [1,3,16,0,12,14,11,10,17,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x10a0d61b316a18b48b5a068a41852082902),(526,p 0x6b5a64b5a82108)] ?_
  decide +kernel

theorem step157592 : Forces 17 181 18 [1,3,16,0,12,14,11,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157593 : Forces 17 181 18 [1,3,16,0,12,14,11,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 5 7 12 14 25 ?_
  decide +kernel

theorem step132026 : Forces 17 181 17 [1,3,16,0,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157591⟩, True.intro⟩, step157592⟩, True.intro⟩, step157593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132027 : Forces 17 181 17 [1,3,0,16,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 10000 [(270,p 0x8506b10a0b519312818938a4984a4a3c718838c2),(451,p 0x4283586cc5a8c96940a49c4a4c2c518828c2),(180,p 0x2141ac3662d464a4a0524e2c518828c2),(270,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step132028 : Forces 17 181 17 [1,3,0,0,12,14,11,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step132029 : Forces 17 181 17 [1,3,0,0,12,14,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step132030 : Forces 17 181 17 [1,3,0,0,12,14,11,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step104415 : Forces 17 181 16 [1,3,0,0,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132026⟩, step132027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132028⟩, True.intro⟩, step132029⟩, True.intro⟩, step132030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84281 : Forces 17 181 15 [1,3,0,0,12,14,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104415
  decide +kernel

theorem step84282 : Forces 17 181 15 [1,3,0,0,12,0,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 10001 [(118,p 0x2141ac4282d4356918b40c59ca94629134618830c2),(400,p 0x10a0d61b316a18b48b5a0a90628f2c518828c2),(444,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(14,p 0x84e6b0c98b50b5a488e628b24318818c2),(311,p 0x6b5a64b5a878c62891c318818c2)] ?_
  decide +kernel

theorem step84283 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine priced 10001 [(92,p 0x2141ac20d5906a8d98940c49cb9462913c718838c2),(30,p 0x2141ac20d5906a8c98940c49ca9262913c718838c2),(276,p 0x2141ac20d5906a8c98940c49ca92629134618830c2),(30,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(306,p 0x2141ac1ad58d6a8c96940a49c890628f2c518828c2),(581,p 0x25290c63091c318818c2)] ?_
  decide +kernel

theorem step84284 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,6,0,9,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step67945 : Forces 17 181 14 [1,3,0,0,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84279⟩, step84280⟩, True.intro⟩, step84281⟩, True.intro⟩, True.intro⟩, step84282⟩, True.intro⟩, step84283⟩, True.intro⟩, step84284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47861 : Forces 17 181 13 [1,3,0,0,12,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67945
  decide +kernel

theorem step84285 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,6,0,9,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step84286 : Forces 17 181 15 [1,3,14,0,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step132031 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step132032 : Forces 17 181 17 [1,3,16,14,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step157594 : Forces 17 181 18 [1,3,0,14,16,12,11,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step157595 : Forces 17 181 18 [1,3,17,14,16,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157596 : Forces 17 181 18 [1,3,0,14,16,12,11,10,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157597 : Forces 17 181 18 [1,3,0,14,16,12,11,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step157598 : Forces 17 181 18 [1,3,0,14,16,12,11,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step132033 : Forces 17 181 17 [1,3,0,14,16,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157596⟩, True.intro⟩, step157597⟩, True.intro⟩, step157598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132034 : Forces 17 181 17 [1,3,0,14,0,12,11,10,16,6,0,9,0,8,5,2] [] Required := by
  refine priced 10003 [(220,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(183,p 0x4283586cc5a862d22d682239482c518828c2),(769,p 0x2139ac3262d42d691e314824418820c2),(147,p 0x5cb5a8294a1c318818c2)] ?_
  decide +kernel

theorem step157599 : Forces 17 181 18 [1,3,0,14,0,12,11,10,0,6,16,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157600 : Forces 17 181 18 [1,3,17,14,0,12,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 31 ?_
  decide +kernel

theorem step157601 : Forces 17 181 18 [1,3,0,14,17,12,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine collision 3 5 9 12 31 ?_
  decide +kernel

theorem step157602 : Forces 17 181 18 [1,3,0,14,0,12,11,10,17,6,16,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157603 : Forces 17 181 18 [1,3,0,14,0,12,11,10,0,6,16,9,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step132035 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157600⟩, True.intro⟩, step157601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132036 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104416 : Forces 17 181 16 [1,3,0,14,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132032⟩, True.intro⟩, step132033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132034⟩, True.intro⟩, step132035⟩, True.intro⟩, step132036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84287 : Forces 17 181 15 [1,3,0,14,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104416
  decide +kernel

theorem step132037 : Forces 17 181 17 [1,3,0,0,14,12,11,10,0,6,0,9,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step157604 : Forces 17 181 18 [1,3,16,0,14,12,11,10,0,6,0,9,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157605 : Forces 17 181 18 [1,3,16,17,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step157606 : Forces 17 181 18 [1,3,16,0,14,12,11,10,17,6,0,9,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step157607 : Forces 17 181 18 [1,3,16,0,14,12,11,10,0,6,17,9,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step157608 : Forces 17 181 18 [1,3,16,0,14,12,11,10,0,6,0,9,17,8,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step132038 : Forces 17 181 17 [1,3,16,0,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step157604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157606⟩, True.intro⟩, step157607⟩, True.intro⟩, step157608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132039 : Forces 17 181 17 [1,3,0,16,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x8506b10a0b519312816938a498524a3c718838c2),(1,p 0x4283586cc5a8c96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step132040 : Forces 17 181 17 [1,3,0,0,14,12,11,10,16,6,0,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step132041 : Forces 17 181 17 [1,3,0,0,14,12,11,10,0,6,16,9,0,8,5,2] [] Required := by
  refine priced 10004 [(145,p 0x10a0d6106ac83546cc4a05a4e29261492913c718838c2),(290,p 0x10a0d6106ac835464c4a05a4e29261492913c718838c2),(145,p 0x10a0d6106ac835464c4a05a4e292614929134618830c2),(579,p 0x35ad1494891c318818c2)] ?_
  decide +kernel

theorem step132042 : Forces 17 181 17 [1,3,0,0,14,12,11,10,0,6,0,9,16,8,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step104417 : Forces 17 181 16 [1,3,0,0,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step132037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132038⟩, step132039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132040⟩, True.intro⟩, step132041⟩, True.intro⟩, step132042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84288 : Forces 17 181 15 [1,3,0,0,14,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104417
  decide +kernel

theorem step84289 : Forces 17 181 15 [1,3,0,0,0,12,11,10,14,6,0,9,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61b316a18b48b5a05ace44f2c518828c2),(1,p 0x8506b0d98b50c5a45ad044f2c418820c2),(1,p 0x42735864c5a85ad23cd24418820c2),(1,p 0x35ad325ad43491c318818c2)] ?_
  decide +kernel

theorem step84290 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,6,14,9,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step84291 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,6,0,9,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step67946 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step84285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84286⟩, step84287⟩, step84288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84289⟩, True.intro⟩, step84290⟩, True.intro⟩, step84291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47862 : Forces 17 181 13 [1,3,0,0,0,12,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67946
  decide +kernel

theorem step47863 : Forces 17 181 13 [1,3,0,0,0,0,11,10,12,6,0,9,0,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x42835874d5a862d2316818b3954cf34518828c2),(218,p 0x2141ac3a6ad4316916b41544f2c518828c2),(217,p 0x2141ac3662d4316916b41344f2c518828c2),(652,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step47864 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,6,12,9,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step47865 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,6,0,9,12,8,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step25795 : Forces 17 181 12 [1,3,0,0,0,0,11,10,0,6,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step47858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47859⟩, step47860⟩, step47861⟩, step47862⟩, True.intro⟩, True.intro⟩, step47863⟩, True.intro⟩, step47864⟩, True.intro⟩, step47865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25796 : Forces 17 181 12 [1,3,0,0,0,0,0,10,11,6,0,9,0,8,5,2] [] Required := by
  refine priced 10004 [(374,p 0x8506b109ab50c5a462d05d54cf34618830c2),(187,p 0x8506b0e9ab50c5a462d055544f34518828c2),(187,p 0x8506b0d98b50c5a45ad055344d2c518828c2),(187,p 0x42735864c5a85ad255134d24418820c2),(280,p 0xd6b45ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step25797 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,6,11,9,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa36625065745134618830c2),(513,p 0xd6b4525244f3491c318818c2),(769,p 0xd6b44a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step25798 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,6,0,9,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
