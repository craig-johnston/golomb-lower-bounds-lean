import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90130 : Forces 17 181 15 [1,3,0,0,0,12,0,10,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90131 : Forces 17 181 15 [1,3,14,0,0,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step113189 : Forces 17 181 16 [1,3,0,14,0,12,0,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step113190 : Forces 17 181 16 [1,3,15,14,0,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step143375 : Forces 17 181 17 [1,3,0,14,15,12,0,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step143376 : Forces 17 181 17 [1,3,16,14,15,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step166244 : Forces 17 181 18 [1,3,0,14,15,12,16,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166245 : Forces 17 181 18 [1,3,17,14,15,12,16,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x42835884e5a8c98940a49c524c),(667,p 0x2141ac3262d45ca4a04a4e),(2000,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step166246 : Forces 17 181 18 [1,3,0,14,15,12,16,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step166247 : Forces 17 181 18 [1,3,0,14,15,12,16,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step166248 : Forces 17 181 18 [1,3,0,14,15,12,16,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step143377 : Forces 17 181 17 [1,3,0,14,15,12,16,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166246⟩, True.intro⟩, step166247⟩, True.intro⟩, step166248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143378 : Forces 17 181 17 [1,3,0,14,15,12,0,10,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(95,p 0x10a0d621396a18b48c5a0b94730939441c834618830c2),(191,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(666,p 0x8506b0d98b50c5a45ad054939841ca2c518828c2),(572,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step143379 : Forces 17 181 17 [1,3,0,14,15,12,0,10,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step143380 : Forces 17 181 17 [1,3,0,14,15,12,0,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113191 : Forces 17 181 16 [1,3,0,14,15,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143377⟩, True.intro⟩, step143378⟩, True.intro⟩, step143379⟩, True.intro⟩, step143380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143381 : Forces 17 181 17 [1,3,0,14,0,12,15,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143382 : Forces 17 181 17 [1,3,16,14,0,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166249 : Forces 17 181 18 [1,3,0,14,16,12,15,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175477 : Forces 17 181 19 [1,3,17,14,16,12,15,10,0,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175478 : Forces 17 181 19 [1,3,17,14,16,12,15,10,18,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 28 ?_
  decide +kernel

theorem step175479 : Forces 17 181 19 [1,3,17,14,16,12,15,10,0,8,18,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step175480 : Forces 17 181 19 [1,3,17,14,16,12,15,10,0,8,0,9,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step166250 : Forces 17 181 18 [1,3,17,14,16,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175478⟩, True.intro⟩, step175479⟩, True.intro⟩, step175480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166251 : Forces 17 181 18 [1,3,0,14,16,12,15,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step166252 : Forces 17 181 18 [1,3,0,14,16,12,15,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166253 : Forces 17 181 18 [1,3,0,14,16,12,15,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143383 : Forces 17 181 17 [1,3,0,14,16,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166251⟩, True.intro⟩, step166252⟩, True.intro⟩, step166253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166254 : Forces 17 181 18 [1,3,0,14,0,12,15,10,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166255 : Forces 17 181 18 [1,3,17,14,0,12,15,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step175481 : Forces 17 181 19 [1,3,0,14,17,12,15,10,16,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175482 : Forces 17 181 19 [1,3,18,14,17,12,15,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 49 ?_
  decide +kernel

theorem step175483 : Forces 17 181 19 [1,3,0,14,17,12,15,10,16,8,18,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step175484 : Forces 17 181 19 [1,3,0,14,17,12,15,10,16,8,0,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166256 : Forces 17 181 18 [1,3,0,14,17,12,15,10,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175483⟩, True.intro⟩, step175484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166257 : Forces 17 181 18 [1,3,0,14,0,12,15,10,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step166258 : Forces 17 181 18 [1,3,0,14,0,12,15,10,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 37 ?_
  decide +kernel

theorem step143384 : Forces 17 181 17 [1,3,0,14,0,12,15,10,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166255⟩, True.intro⟩, step166256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166257⟩, True.intro⟩, step166258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143385 : Forces 17 181 17 [1,3,0,14,0,12,15,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143386 : Forces 17 181 17 [1,3,0,14,0,12,15,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step113192 : Forces 17 181 16 [1,3,0,14,0,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143382⟩, True.intro⟩, step143383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143384⟩, True.intro⟩, step143385⟩, True.intro⟩, step143386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113193 : Forces 17 181 16 [1,3,0,14,0,12,0,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(253,p 0x2141ac4272d4316918b41728e622394834618830c2),(633,p 0x2141ac3662d4316916b41524e62231482c518828c2),(127,p 0x109cd619316a16b49320e61a314824418820c2),(506,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step113194 : Forces 17 181 16 [1,3,0,14,0,12,0,10,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58f6a8c98941728e622414834618830c2),(277,p 0x84e6b0b94941120e61a294824418820c2),(139,p 0x12948739c294a1c318818c2),(1250,p 0x25290e738529418c6)] ?_
  decide +kernel

theorem step113195 : Forces 17 181 16 [1,3,0,14,0,12,0,10,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step90132 : Forces 17 181 15 [1,3,0,14,0,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113190⟩, True.intro⟩, step113191⟩, True.intro⟩, step113192⟩, True.intro⟩, step113193⟩, True.intro⟩, step113194⟩, True.intro⟩, step113195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113196 : Forces 17 181 16 [1,3,0,0,14,12,0,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step113197 : Forces 17 181 16 [1,3,15,0,14,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step143387 : Forces 17 181 17 [1,3,0,15,14,12,0,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step143388 : Forces 17 181 17 [1,3,16,15,14,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step143389 : Forces 17 181 17 [1,3,0,15,14,12,16,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step143390 : Forces 17 181 17 [1,3,0,15,14,12,0,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143391 : Forces 17 181 17 [1,3,0,15,14,12,0,10,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step143392 : Forces 17 181 17 [1,3,0,15,14,12,0,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113198 : Forces 17 181 16 [1,3,0,15,14,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143389⟩, True.intro⟩, step143390⟩, True.intro⟩, step143391⟩, True.intro⟩, step143392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143393 : Forces 17 181 17 [1,3,0,0,14,12,15,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143394 : Forces 17 181 17 [1,3,16,0,14,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x10a0d621416a3262502d2714930949488c41862083102),(3,p 0x42835864c5a8b94940949c68841842082102),(8,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166259 : Forces 17 181 18 [1,3,0,16,14,12,15,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166260 : Forces 17 181 18 [1,3,17,16,14,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166261 : Forces 17 181 18 [1,3,0,16,14,12,15,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step166262 : Forces 17 181 18 [1,3,0,16,14,12,15,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166263 : Forces 17 181 18 [1,3,0,16,14,12,15,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143395 : Forces 17 181 17 [1,3,0,16,14,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166261⟩, True.intro⟩, step166262⟩, True.intro⟩, step166263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143396 : Forces 17 181 17 [1,3,0,0,14,12,15,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143397 : Forces 17 181 17 [1,3,0,0,14,12,15,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step143398 : Forces 17 181 17 [1,3,0,0,14,12,15,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step113199 : Forces 17 181 16 [1,3,0,0,14,12,15,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143394⟩, step143395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143396⟩, True.intro⟩, step143397⟩, True.intro⟩, step143398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113200 : Forces 17 181 16 [1,3,0,0,14,12,0,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(313,p 0x2141ac4272d4316918b41728e612728f34618830c2),(624,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(157,p 0x2d6b0e73891c318818c2),(156,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step113201 : Forces 17 181 16 [1,3,0,0,14,12,0,10,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x2141ac20d5906a8c98941728e612729134618830c2),(455,p 0x2141ac20d58e6a8c98941728e610729134618830c2),(454,p 0x25290e73891c318818c2),(455,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step113202 : Forces 17 181 16 [1,3,0,0,14,12,0,10,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90133 : Forces 17 181 15 [1,3,0,0,14,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113197⟩, step113198⟩, True.intro⟩, True.intro⟩, step113199⟩, True.intro⟩, step113200⟩, True.intro⟩, step113201⟩, True.intro⟩, step113202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113203 : Forces 17 181 16 [1,3,0,0,0,12,14,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step113204 : Forces 17 181 16 [1,3,15,0,0,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step143399 : Forces 17 181 17 [1,3,0,15,0,12,14,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143400 : Forces 17 181 17 [1,3,16,15,0,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166264 : Forces 17 181 18 [1,3,0,15,16,12,14,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166265 : Forces 17 181 18 [1,3,17,15,16,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step175485 : Forces 17 181 19 [1,3,0,15,16,12,14,10,17,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175486 : Forces 17 181 19 [1,3,18,15,16,12,14,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 49 ?_
  decide +kernel

theorem step175487 : Forces 17 181 19 [1,3,0,15,16,12,14,10,17,8,18,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step175488 : Forces 17 181 19 [1,3,0,15,16,12,14,10,17,8,0,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166266 : Forces 17 181 18 [1,3,0,15,16,12,14,10,17,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175487⟩, True.intro⟩, step175488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166267 : Forces 17 181 18 [1,3,0,15,16,12,14,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166268 : Forces 17 181 18 [1,3,0,15,16,12,14,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step143401 : Forces 17 181 17 [1,3,0,15,16,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166266⟩, True.intro⟩, step166267⟩, True.intro⟩, step166268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143402 : Forces 17 181 17 [1,3,0,15,0,12,14,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step143403 : Forces 17 181 17 [1,3,0,15,0,12,14,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143404 : Forces 17 181 17 [1,3,0,15,0,12,14,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step113205 : Forces 17 181 16 [1,3,0,15,0,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143400⟩, True.intro⟩, step143401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143402⟩, True.intro⟩, step143403⟩, True.intro⟩, step143404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143405 : Forces 17 181 17 [1,3,0,0,15,12,14,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143406 : Forces 17 181 17 [1,3,16,0,15,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166269 : Forces 17 181 18 [1,3,0,16,15,12,14,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166270 : Forces 17 181 18 [1,3,17,16,15,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step166271 : Forces 17 181 18 [1,3,0,16,15,12,14,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step166272 : Forces 17 181 18 [1,3,0,16,15,12,14,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166273 : Forces 17 181 18 [1,3,0,16,15,12,14,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step143407 : Forces 17 181 17 [1,3,0,16,15,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166271⟩, True.intro⟩, step166272⟩, True.intro⟩, step166273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143408 : Forces 17 181 17 [1,3,0,0,15,12,14,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step143409 : Forces 17 181 17 [1,3,0,0,15,12,14,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step143410 : Forces 17 181 17 [1,3,0,0,15,12,14,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113206 : Forces 17 181 16 [1,3,0,0,15,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143406⟩, step143407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143408⟩, True.intro⟩, step143409⟩, True.intro⟩, step143410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113207 : Forces 17 181 16 [1,3,0,0,0,12,14,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a45ad044d2c518828c2),(555,p 0x8506b0d98b50c5a45ad044d2c418820c2),(1111,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step113208 : Forces 17 181 16 [1,3,0,0,0,12,14,10,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step113209 : Forces 17 181 16 [1,3,0,0,0,12,14,10,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90134 : Forces 17 181 15 [1,3,0,0,0,12,14,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113204⟩, step113205⟩, step113206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113207⟩, True.intro⟩, step113208⟩, True.intro⟩, step113209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90135 : Forces 17 181 15 [1,3,0,0,0,12,0,10,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(245,p 0x42835884e5a862d231682e51cc44f34618830c2),(686,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(49,p 0x2139ac3262d42d692641cc34b24418820c2),(98,p 0x1ad6992d6a2239cc3491c318818c2),(295,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step90136 : Forces 17 181 15 [1,3,0,0,0,12,0,10,0,8,14,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step90137 : Forces 17 181 15 [1,3,0,0,0,12,0,10,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71645 : Forces 17 181 14 [1,3,0,0,0,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90131⟩, step90132⟩, step90133⟩, True.intro⟩, step90134⟩, True.intro⟩, step90135⟩, True.intro⟩, step90136⟩, True.intro⟩, step90137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53481 : Forces 17 181 13 [1,3,0,0,0,12,0,10,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71645
  decide +kernel

theorem step90138 : Forces 17 181 15 [1,3,0,0,0,0,12,10,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90139 : Forces 17 181 15 [1,3,14,0,0,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step113210 : Forces 17 181 16 [1,3,0,14,0,0,12,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step113211 : Forces 17 181 16 [1,3,15,14,0,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step113212 : Forces 17 181 16 [1,3,0,14,15,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831431882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step143411 : Forces 17 181 17 [1,3,0,14,0,15,12,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143412 : Forces 17 181 17 [1,3,16,14,0,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166274 : Forces 17 181 18 [1,3,0,14,16,15,12,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166275 : Forces 17 181 18 [1,3,17,14,16,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 31 ?_
  decide +kernel

theorem step166276 : Forces 17 181 18 [1,3,0,14,16,15,12,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step175489 : Forces 17 181 19 [1,3,0,14,16,15,12,10,0,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175490 : Forces 17 181 19 [1,3,18,14,16,15,12,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step175491 : Forces 17 181 19 [1,3,0,14,16,15,12,10,18,8,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175492 : Forces 17 181 19 [1,3,0,14,16,15,12,10,0,8,17,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step166277 : Forces 17 181 18 [1,3,0,14,16,15,12,10,0,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166278 : Forces 17 181 18 [1,3,0,14,16,15,12,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143413 : Forces 17 181 17 [1,3,0,14,16,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166276⟩, True.intro⟩, step166277⟩, True.intro⟩, step166278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143414 : Forces 17 181 17 [1,3,0,14,0,15,12,10,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d42d691e314824418820c2),(2,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step166279 : Forces 17 181 18 [1,3,0,14,0,15,12,10,0,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step166280 : Forces 17 181 18 [1,3,17,14,0,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2e525025271a2948)] ?_
  decide +kernel

theorem step175493 : Forces 17 181 19 [1,3,0,14,17,15,12,10,0,8,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175494 : Forces 17 181 19 [1,3,18,14,17,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step175495 : Forces 17 181 19 [1,3,0,14,17,15,12,10,18,8,16,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b542c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step175496 : Forces 17 181 19 [1,3,0,14,17,15,12,10,0,8,16,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166281 : Forces 17 181 18 [1,3,0,14,17,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166282 : Forces 17 181 18 [1,3,0,14,0,15,12,10,17,8,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step166283 : Forces 17 181 18 [1,3,0,14,0,15,12,10,0,8,16,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 37 ?_
  decide +kernel

theorem step143415 : Forces 17 181 17 [1,3,0,14,0,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166280⟩, True.intro⟩, step166281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143416 : Forces 17 181 17 [1,3,0,14,0,15,12,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step113213 : Forces 17 181 16 [1,3,0,14,0,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143412⟩, True.intro⟩, step143413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143414⟩, True.intro⟩, step143415⟩, True.intro⟩, step143416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113214 : Forces 17 181 16 [1,3,0,14,0,0,12,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(580,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(145,p 0x10a0d61b316a18b48b5a089e31482c518828c2),(289,p 0x10a0d619316a18b48b5a089e31482c518828c2),(145,p 0x8506b0c98b50c5a489e314824418820c2),(1305,p 0xb5ac318c)] ?_
  decide +kernel

theorem step113215 : Forces 17 181 16 [1,3,0,14,0,0,12,10,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10003 [(479,p 0x2141ac20d5906a8c98940b49caa2414834618830c2),(120,p 0x2141ac1cd58d6a8c96940a49c9a231482c518828c2),(120,p 0x84e6b0b94940949c89a294824418820c2),(299,p 0x6b5a25291a294a1c318818c2),(1557,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step113216 : Forces 17 181 16 [1,3,0,14,0,0,12,10,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step90140 : Forces 17 181 15 [1,3,0,14,0,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113211⟩, True.intro⟩, step113212⟩, step113213⟩, True.intro⟩, True.intro⟩, step113214⟩, True.intro⟩, step113215⟩, True.intro⟩, step113216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113217 : Forces 17 181 16 [1,3,0,0,14,0,12,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step113218 : Forces 17 181 16 [1,3,15,0,14,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step113219 : Forces 17 181 16 [1,3,0,15,14,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831431882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step143417 : Forces 17 181 17 [1,3,0,0,14,15,12,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143418 : Forces 17 181 17 [1,3,16,0,14,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0x42835864c5a8b94940949c58841842082102),(6,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166284 : Forces 17 181 18 [1,3,0,16,14,15,12,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166285 : Forces 17 181 18 [1,3,17,16,14,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166286 : Forces 17 181 18 [1,3,0,16,14,15,12,10,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step175497 : Forces 17 181 19 [1,3,0,16,14,15,12,10,0,8,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175498 : Forces 17 181 19 [1,3,18,16,14,15,12,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step175499 : Forces 17 181 19 [1,3,0,16,14,15,12,10,18,8,17,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175500 : Forces 17 181 19 [1,3,0,16,14,15,12,10,0,8,17,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step166287 : Forces 17 181 18 [1,3,0,16,14,15,12,10,0,8,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166288 : Forces 17 181 18 [1,3,0,16,14,15,12,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143419 : Forces 17 181 17 [1,3,0,16,14,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166286⟩, True.intro⟩, step166287⟩, True.intro⟩, step166288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143420 : Forces 17 181 17 [1,3,0,0,14,15,12,10,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step166289 : Forces 17 181 18 [1,3,0,0,14,15,12,10,0,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step175501 : Forces 17 181 19 [1,3,17,0,14,15,12,10,0,8,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step177482 : Forces 17 181 20 [1,3,17,18,14,15,12,10,0,8,16,9,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a),(4,p 0x2141ac20d58d6a8c96940b49c524c),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c),(8,p 0x426b585ca4a04a4e),(4,p 0xd6b45252),(2,p 0xd6b44a52)] ?_
  decide +kernel

theorem step177483 : Forces 17 181 20 [1,3,17,18,14,15,12,10,19,8,16,9,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 52 ?_
  decide +kernel

theorem step177484 : Forces 17 181 20 [1,3,17,18,14,15,12,10,0,8,16,9,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step175502 : Forces 17 181 19 [1,3,17,18,14,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175503 : Forces 17 181 19 [1,3,17,0,14,15,12,10,18,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step175504 : Forces 17 181 19 [1,3,17,0,14,15,12,10,0,8,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step166290 : Forces 17 181 18 [1,3,17,0,14,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166291 : Forces 17 181 18 [1,3,0,17,14,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step166292 : Forces 17 181 18 [1,3,0,0,14,15,12,10,17,8,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step166293 : Forces 17 181 18 [1,3,0,0,14,15,12,10,0,8,16,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 37 ?_
  decide +kernel

theorem step143421 : Forces 17 181 17 [1,3,0,0,14,15,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166290⟩, step166291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143422 : Forces 17 181 17 [1,3,0,0,14,15,12,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113220 : Forces 17 181 16 [1,3,0,0,14,15,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143418⟩, step143419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143420⟩, True.intro⟩, step143421⟩, True.intro⟩, step143422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113221 : Forces 17 181 16 [1,3,0,0,14,0,12,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10006 [(93,p 0x2141ac4272d4316918b40b59ca90628f2c518828c2),(185,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(555,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(186,p 0x10a0d61b316a18b48b5a0990628d2c518828c2),(833,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step113222 : Forces 17 181 16 [1,3,0,0,14,0,12,10,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(244,p 0x10a0d60d6acc96940a49c890628d2c518828c2),(488,p 0x25290c63091c318818c2),(487,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step113223 : Forces 17 181 16 [1,3,0,0,14,0,12,10,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step90141 : Forces 17 181 15 [1,3,0,0,14,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113218⟩, step113219⟩, True.intro⟩, step113220⟩, True.intro⟩, True.intro⟩, step113221⟩, True.intro⟩, step113222⟩, True.intro⟩, step113223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113224 : Forces 17 181 16 [1,3,0,0,0,14,12,10,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step113225 : Forces 17 181 16 [1,3,15,0,0,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step143423 : Forces 17 181 17 [1,3,0,15,0,14,12,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143424 : Forces 17 181 17 [1,3,16,15,0,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step166294 : Forces 17 181 18 [1,3,0,15,16,14,12,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166295 : Forces 17 181 18 [1,3,17,15,16,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step166296 : Forces 17 181 18 [1,3,0,15,16,14,12,10,17,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step166297 : Forces 17 181 18 [1,3,0,15,16,14,12,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166298 : Forces 17 181 18 [1,3,0,15,16,14,12,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step143425 : Forces 17 181 17 [1,3,0,15,16,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166296⟩, True.intro⟩, step166297⟩, True.intro⟩, step166298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143426 : Forces 17 181 17 [1,3,0,15,0,14,12,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step166299 : Forces 17 181 18 [1,3,0,15,0,14,12,10,0,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step166300 : Forces 17 181 18 [1,3,17,15,0,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step175505 : Forces 17 181 19 [1,3,0,15,17,14,12,10,0,8,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175506 : Forces 17 181 19 [1,3,18,15,17,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 33 ?_
  decide +kernel

theorem step175507 : Forces 17 181 19 [1,3,0,15,17,14,12,10,18,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175508 : Forces 17 181 19 [1,3,0,15,17,14,12,10,0,8,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step166301 : Forces 17 181 18 [1,3,0,15,17,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166302 : Forces 17 181 18 [1,3,0,15,0,14,12,10,17,8,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step166303 : Forces 17 181 18 [1,3,0,15,0,14,12,10,0,8,16,9,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step143427 : Forces 17 181 17 [1,3,0,15,0,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166300⟩, True.intro⟩, step166301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143428 : Forces 17 181 17 [1,3,0,15,0,14,12,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step113226 : Forces 17 181 16 [1,3,0,15,0,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143424⟩, True.intro⟩, step143425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143426⟩, True.intro⟩, step143427⟩, True.intro⟩, step143428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143429 : Forces 17 181 17 [1,3,0,0,15,14,12,10,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143430 : Forces 17 181 17 [1,3,16,0,15,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x4283586cc5a8b94940a49c68a41852082902),(2,p 0x42835864c5a8b94940949c58841842082102),(6,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166304 : Forces 17 181 18 [1,3,0,16,15,14,12,10,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166305 : Forces 17 181 18 [1,3,17,16,15,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step166306 : Forces 17 181 18 [1,3,0,16,15,14,12,10,17,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step166307 : Forces 17 181 18 [1,3,0,16,15,14,12,10,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166308 : Forces 17 181 18 [1,3,0,16,15,14,12,10,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step143431 : Forces 17 181 17 [1,3,0,16,15,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166306⟩, True.intro⟩, step166307⟩, True.intro⟩, step166308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143432 : Forces 17 181 17 [1,3,0,0,15,14,12,10,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step166309 : Forces 17 181 18 [1,3,0,0,15,14,12,10,0,8,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step175509 : Forces 17 181 19 [1,3,17,0,15,14,12,10,0,8,16,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step175510 : Forces 17 181 19 [1,3,17,18,15,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 33 ?_
  decide +kernel

theorem step175511 : Forces 17 181 19 [1,3,17,0,15,14,12,10,18,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 8 8 12 51 ?_
  decide +kernel

theorem step175512 : Forces 17 181 19 [1,3,17,0,15,14,12,10,0,8,16,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step166310 : Forces 17 181 18 [1,3,17,0,15,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166311 : Forces 17 181 18 [1,3,0,17,15,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a34618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step166312 : Forces 17 181 18 [1,3,0,0,15,14,12,10,17,8,16,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step166313 : Forces 17 181 18 [1,3,0,0,15,14,12,10,0,8,16,9,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step143433 : Forces 17 181 17 [1,3,0,0,15,14,12,10,0,8,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166310⟩, step166311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143434 : Forces 17 181 17 [1,3,0,0,15,14,12,10,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113227 : Forces 17 181 16 [1,3,0,0,15,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143430⟩, step143431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143432⟩, True.intro⟩, step143433⟩, True.intro⟩, step143434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113228 : Forces 17 181 16 [1,3,0,0,0,14,12,10,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a45ad044d2c518828c2),(555,p 0x8506b0d98b50c5a45ad044d2c418820c2),(1111,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step113229 : Forces 17 181 16 [1,3,0,0,0,14,12,10,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8c98940b49c524c45134618830c2),(588,p 0xd6b452522c91c318818c2),(1177,p 0x94a459218c6)] ?_
  decide +kernel

theorem step113230 : Forces 17 181 16 [1,3,0,0,0,14,12,10,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90142 : Forces 17 181 15 [1,3,0,0,0,14,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113225⟩, step113226⟩, step113227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113228⟩, True.intro⟩, step113229⟩, True.intro⟩, step113230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90143 : Forces 17 181 15 [1,3,0,0,0,0,12,10,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step90144 : Forces 17 181 15 [1,3,0,0,0,0,12,10,0,8,14,9,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step90145 : Forces 17 181 15 [1,3,0,0,0,0,12,10,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71646 : Forces 17 181 14 [1,3,0,0,0,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90139⟩, step90140⟩, step90141⟩, step90142⟩, True.intro⟩, True.intro⟩, step90143⟩, True.intro⟩, step90144⟩, True.intro⟩, step90145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53482 : Forces 17 181 13 [1,3,0,0,0,0,12,10,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71646
  decide +kernel

theorem step53483 : Forces 17 181 13 [1,3,0,0,0,0,0,10,12,8,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(161,p 0x8506b10a0b50d5a462d06554d134618830c2),(807,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(161,p 0x5ad63cd2c91c318818c2),(323,p 0xb5ac79a59218c6),(645,p 0x79a294a)] ?_
  decide +kernel

theorem step53484 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,8,12,9,0,6,5,2] [] Required := by
  refine priced 10005 [(412,p 0x8506b0835641aa3262505d545134618830c2),(207,p 0x8506b0835639aa3262505d344f2c518828c2),(206,p 0xd6b44a5244d2c91c318818c2),(309,p 0xd6b44a523cd2c91c318818c2),(1650,p 0x94a479a59218c6)] ?_
  decide +kernel

theorem step53485 : Forces 17 181 13 [1,3,0,0,0,0,0,10,0,8,0,9,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11990 : Forces 17 181 11 [1,3,0,0,0,0,0,0,10,8,0,9,0,6,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d621396a1ab4995d544f34618830c2),(6,p 0x10a0d61b316a18b4975533cd2c518828c2),(2,p 0x109ed619316a18b4954d13cd24418820c2),(1,p 0x35ad16b5913cd2c91c318818c2),(6,p 0x2d6b2279a59218c6),(8,p 0x79a294a),(4,p 0x318c)] ?_
  decide +kernel

end Pure17L181
