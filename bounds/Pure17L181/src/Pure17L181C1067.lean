import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89922 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step89923 : Forces 17 181 15 [1,3,14,0,0,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step112713 : Forces 17 181 16 [1,3,0,14,0,12,0,9,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step112714 : Forces 17 181 16 [1,3,15,14,0,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step142607 : Forces 17 181 17 [1,3,0,14,15,12,0,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step142608 : Forces 17 181 17 [1,3,16,14,15,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step165694 : Forces 17 181 18 [1,3,0,14,15,12,16,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175069 : Forces 17 181 19 [1,3,17,14,15,12,16,9,0,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175070 : Forces 17 181 19 [1,3,17,14,15,12,16,9,18,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step175071 : Forces 17 181 19 [1,3,17,14,15,12,16,9,0,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step175072 : Forces 17 181 19 [1,3,17,14,15,12,16,9,0,8,0,10,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step165695 : Forces 17 181 18 [1,3,17,14,15,12,16,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175070⟩, True.intro⟩, step175071⟩, True.intro⟩, step175072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165696 : Forces 17 181 18 [1,3,0,14,15,12,16,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step165697 : Forces 17 181 18 [1,3,0,14,15,12,16,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165698 : Forces 17 181 18 [1,3,0,14,15,12,16,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step142609 : Forces 17 181 17 [1,3,0,14,15,12,16,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165696⟩, True.intro⟩, step165697⟩, True.intro⟩, step165698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142610 : Forces 17 181 17 [1,3,0,14,15,12,0,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(95,p 0x10a0d621396a18b48c5a0b94730939441c834618830c2),(191,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(666,p 0x8506b0d98b50c5a45ad054939841ca2c518828c2),(572,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step142611 : Forces 17 181 17 [1,3,0,14,15,12,0,9,0,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step142612 : Forces 17 181 17 [1,3,0,14,15,12,0,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112715 : Forces 17 181 16 [1,3,0,14,15,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142609⟩, True.intro⟩, step142610⟩, True.intro⟩, step142611⟩, True.intro⟩, step142612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142613 : Forces 17 181 17 [1,3,0,14,0,12,15,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142614 : Forces 17 181 17 [1,3,16,14,0,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step165699 : Forces 17 181 18 [1,3,0,14,16,12,15,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175073 : Forces 17 181 19 [1,3,17,14,16,12,15,9,0,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175074 : Forces 17 181 19 [1,3,17,14,16,12,15,9,18,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step175075 : Forces 17 181 19 [1,3,17,14,16,12,15,9,0,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step175076 : Forces 17 181 19 [1,3,17,14,16,12,15,9,0,8,0,10,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step165700 : Forces 17 181 18 [1,3,17,14,16,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175074⟩, True.intro⟩, step175075⟩, True.intro⟩, step175076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175077 : Forces 17 181 19 [1,3,0,14,16,12,15,9,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175078 : Forces 17 181 19 [1,3,18,14,16,12,15,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step175079 : Forces 17 181 19 [1,3,0,14,16,12,15,9,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step175080 : Forces 17 181 19 [1,3,0,14,16,12,15,9,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step165701 : Forces 17 181 18 [1,3,0,14,16,12,15,9,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175079⟩, True.intro⟩, step175080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165702 : Forces 17 181 18 [1,3,0,14,16,12,15,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165703 : Forces 17 181 18 [1,3,0,14,16,12,15,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142615 : Forces 17 181 17 [1,3,0,14,16,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165701⟩, True.intro⟩, step165702⟩, True.intro⟩, step165703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142616 : Forces 17 181 17 [1,3,0,14,0,12,15,9,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142617 : Forces 17 181 17 [1,3,0,14,0,12,15,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step142618 : Forces 17 181 17 [1,3,0,14,0,12,15,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step112716 : Forces 17 181 16 [1,3,0,14,0,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142614⟩, True.intro⟩, step142615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142616⟩, True.intro⟩, step142617⟩, True.intro⟩, step142618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112717 : Forces 17 181 16 [1,3,0,14,0,12,0,9,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(214,p 0x2141ac4272d4316918b41728e626414834618830c2),(72,p 0x2141ac4272d4316918b41528e622394834618830c2),(428,p 0x2141ac3662d4316916b41524e62231482c518828c2),(357,p 0x109cd619316a16b49320e61a314824418820c2),(572,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step112718 : Forces 17 181 16 [1,3,0,14,0,12,0,9,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58f6a8c98941728e622414834618830c2),(277,p 0x84e6b0b94941120e61a294824418820c2),(139,p 0x12948739c294a1c318818c2),(1250,p 0x25290e738529418c6)] ?_
  decide +kernel

theorem step112719 : Forces 17 181 16 [1,3,0,14,0,12,0,9,0,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step89924 : Forces 17 181 15 [1,3,0,14,0,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112714⟩, True.intro⟩, step112715⟩, True.intro⟩, step112716⟩, True.intro⟩, step112717⟩, True.intro⟩, step112718⟩, True.intro⟩, step112719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112720 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step112721 : Forces 17 181 16 [1,3,15,0,14,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step142619 : Forces 17 181 17 [1,3,0,15,14,12,0,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step142620 : Forces 17 181 17 [1,3,16,15,14,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step165704 : Forces 17 181 18 [1,3,0,15,14,12,16,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175081 : Forces 17 181 19 [1,3,17,15,14,12,16,9,0,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175082 : Forces 17 181 19 [1,3,17,15,14,12,16,9,18,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step175083 : Forces 17 181 19 [1,3,17,15,14,12,16,9,0,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step175084 : Forces 17 181 19 [1,3,17,15,14,12,16,9,0,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 15 29 ?_
  decide +kernel

theorem step165705 : Forces 17 181 18 [1,3,17,15,14,12,16,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175082⟩, True.intro⟩, step175083⟩, True.intro⟩, step175084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165706 : Forces 17 181 18 [1,3,0,15,14,12,16,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step165707 : Forces 17 181 18 [1,3,0,15,14,12,16,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step165708 : Forces 17 181 18 [1,3,0,15,14,12,16,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step142621 : Forces 17 181 17 [1,3,0,15,14,12,16,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165706⟩, True.intro⟩, step165707⟩, True.intro⟩, step165708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142622 : Forces 17 181 17 [1,3,0,15,14,12,0,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(95,p 0x10a0d621396a18b48c5a0b94730939441c834618830c2),(191,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(666,p 0x8506b0d98b50c5a45ad054939841ca2c518828c2),(572,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step142623 : Forces 17 181 17 [1,3,0,15,14,12,0,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step142624 : Forces 17 181 17 [1,3,0,15,14,12,0,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step112722 : Forces 17 181 16 [1,3,0,15,14,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142621⟩, True.intro⟩, step142622⟩, True.intro⟩, step142623⟩, True.intro⟩, step142624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142625 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165709 : Forces 17 181 18 [1,3,16,0,14,12,15,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165710 : Forces 17 181 18 [1,3,16,17,14,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step165711 : Forces 17 181 18 [1,3,16,0,14,12,15,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step165712 : Forces 17 181 18 [1,3,16,0,14,12,15,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165713 : Forces 17 181 18 [1,3,16,0,14,12,15,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 27 ?_
  decide +kernel

theorem step142626 : Forces 17 181 17 [1,3,16,0,14,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165711⟩, True.intro⟩, step165712⟩, True.intro⟩, step165713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165714 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165715 : Forces 17 181 18 [1,3,17,16,14,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step165716 : Forces 17 181 18 [1,3,0,16,14,12,15,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step165717 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165718 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142627 : Forces 17 181 17 [1,3,0,16,14,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165716⟩, True.intro⟩, step165717⟩, True.intro⟩, step165718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142628 : Forces 17 181 17 [1,3,0,0,14,12,15,9,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step142629 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step142630 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step112723 : Forces 17 181 16 [1,3,0,0,14,12,15,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142626⟩, step142627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142628⟩, True.intro⟩, step142629⟩, True.intro⟩, step142630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112724 : Forces 17 181 16 [1,3,0,0,14,12,0,9,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(308,p 0x2141ac4272d4316918b41728e612728f34618830c2),(615,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(154,p 0x6b5a2d6b0e73891c318818c2),(308,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step112725 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x2141ac20d5906a8c98941728e612729134618830c2),(455,p 0x2141ac20d58e6a8c98941728e610729134618830c2),(454,p 0x25290e73891c318818c2),(455,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step112726 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89925 : Forces 17 181 15 [1,3,0,0,14,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112721⟩, step112722⟩, True.intro⟩, True.intro⟩, step112723⟩, True.intro⟩, step112724⟩, True.intro⟩, step112725⟩, True.intro⟩, step112726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112727 : Forces 17 181 16 [1,3,0,0,0,12,14,9,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step112728 : Forces 17 181 16 [1,3,15,0,0,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step142631 : Forces 17 181 17 [1,3,0,15,0,12,14,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142632 : Forces 17 181 17 [1,3,16,15,0,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step165719 : Forces 17 181 18 [1,3,0,15,16,12,14,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165720 : Forces 17 181 18 [1,3,17,15,16,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step165721 : Forces 17 181 18 [1,3,0,15,16,12,14,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165722 : Forces 17 181 18 [1,3,0,15,16,12,14,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165723 : Forces 17 181 18 [1,3,0,15,16,12,14,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step142633 : Forces 17 181 17 [1,3,0,15,16,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165721⟩, True.intro⟩, step165722⟩, True.intro⟩, step165723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165724 : Forces 17 181 18 [1,3,0,15,0,12,14,9,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165725 : Forces 17 181 18 [1,3,17,15,0,12,14,9,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step165726 : Forces 17 181 18 [1,3,0,15,17,12,14,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165727 : Forces 17 181 18 [1,3,0,15,0,12,14,9,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165728 : Forces 17 181 18 [1,3,0,15,0,12,14,9,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142634 : Forces 17 181 17 [1,3,0,15,0,12,14,9,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165725⟩, True.intro⟩, step165726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165727⟩, True.intro⟩, step165728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142635 : Forces 17 181 17 [1,3,0,15,0,12,14,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step142636 : Forces 17 181 17 [1,3,0,15,0,12,14,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step112729 : Forces 17 181 16 [1,3,0,15,0,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142632⟩, True.intro⟩, step142633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142634⟩, True.intro⟩, step142635⟩, True.intro⟩, step142636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142637 : Forces 17 181 17 [1,3,0,0,15,12,14,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step165729 : Forces 17 181 18 [1,3,16,0,15,12,14,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165730 : Forces 17 181 18 [1,3,16,17,15,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a5250),(3333,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step165731 : Forces 17 181 18 [1,3,16,0,15,12,14,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165732 : Forces 17 181 18 [1,3,16,0,15,12,14,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165733 : Forces 17 181 18 [1,3,16,0,15,12,14,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142638 : Forces 17 181 17 [1,3,16,0,15,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165731⟩, True.intro⟩, step165732⟩, True.intro⟩, step165733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165734 : Forces 17 181 18 [1,3,0,16,15,12,14,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step175085 : Forces 17 181 19 [1,3,17,16,15,12,14,9,0,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step175086 : Forces 17 181 19 [1,3,17,16,15,12,14,9,18,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step175087 : Forces 17 181 19 [1,3,17,16,15,12,14,9,0,8,18,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step175088 : Forces 17 181 19 [1,3,17,16,15,12,14,9,0,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165735 : Forces 17 181 18 [1,3,17,16,15,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175086⟩, True.intro⟩, step175087⟩, True.intro⟩, step175088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165736 : Forces 17 181 18 [1,3,0,16,15,12,14,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165737 : Forces 17 181 18 [1,3,0,16,15,12,14,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165738 : Forces 17 181 18 [1,3,0,16,15,12,14,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142639 : Forces 17 181 17 [1,3,0,16,15,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165736⟩, True.intro⟩, step165737⟩, True.intro⟩, step165738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165739 : Forces 17 181 18 [1,3,0,0,15,12,14,9,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step165740 : Forces 17 181 18 [1,3,17,0,15,12,14,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step165741 : Forces 17 181 18 [1,3,0,17,15,12,14,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165742 : Forces 17 181 18 [1,3,0,0,15,12,14,9,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step165743 : Forces 17 181 18 [1,3,0,0,15,12,14,9,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step142640 : Forces 17 181 17 [1,3,0,0,15,12,14,9,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165740⟩, step165741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165742⟩, True.intro⟩, step165743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142641 : Forces 17 181 17 [1,3,0,0,15,12,14,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step142642 : Forces 17 181 17 [1,3,0,0,15,12,14,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step112730 : Forces 17 181 16 [1,3,0,0,15,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142638⟩, step142639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142640⟩, True.intro⟩, step142641⟩, True.intro⟩, step142642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112731 : Forces 17 181 16 [1,3,0,0,0,12,14,9,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step112732 : Forces 17 181 16 [1,3,0,0,0,12,14,9,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step112733 : Forces 17 181 16 [1,3,0,0,0,12,14,9,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89926 : Forces 17 181 15 [1,3,0,0,0,12,14,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112728⟩, step112729⟩, step112730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112731⟩, True.intro⟩, step112732⟩, True.intro⟩, step112733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89927 : Forces 17 181 15 [1,3,0,0,0,12,0,9,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(245,p 0x42835884e5a862d231682e51cc44f34618830c2),(686,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(49,p 0x2139ac3262d42d692641cc34b24418820c2),(98,p 0x1ad6992d6a2239cc3491c318818c2),(295,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step89928 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step89929 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71619 : Forces 17 181 14 [1,3,0,0,0,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89923⟩, step89924⟩, step89925⟩, True.intro⟩, step89926⟩, True.intro⟩, step89927⟩, True.intro⟩, step89928⟩, True.intro⟩, step89929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53391 : Forces 17 181 13 [1,3,0,0,0,12,0,9,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71619
  decide +kernel

theorem step89930 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step89931 : Forces 17 181 15 [1,3,14,0,0,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step112734 : Forces 17 181 16 [1,3,0,14,0,0,12,9,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step112735 : Forces 17 181 16 [1,3,15,14,0,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step112736 : Forces 17 181 16 [1,3,0,14,15,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831431882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step142643 : Forces 17 181 17 [1,3,0,14,0,15,12,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142644 : Forces 17 181 17 [1,3,16,14,0,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step165744 : Forces 17 181 18 [1,3,0,14,16,15,12,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165745 : Forces 17 181 18 [1,3,17,14,16,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165746 : Forces 17 181 18 [1,3,0,14,16,15,12,9,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165747 : Forces 17 181 18 [1,3,0,14,16,15,12,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165748 : Forces 17 181 18 [1,3,0,14,16,15,12,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142645 : Forces 17 181 17 [1,3,0,14,16,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165746⟩, True.intro⟩, step165747⟩, True.intro⟩, step165748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142646 : Forces 17 181 17 [1,3,0,14,0,15,12,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4283586cc5a862d22d682231482c518828c2),(417,p 0x2139ac3262d42d691a294824418820c2),(1250,p 0xb5ac294a)] ?_
  decide +kernel

theorem step165749 : Forces 17 181 18 [1,3,0,14,0,15,12,9,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165750 : Forces 17 181 18 [1,3,17,14,0,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step175089 : Forces 17 181 19 [1,3,0,14,17,15,12,9,0,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175090 : Forces 17 181 19 [1,3,18,14,17,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step175091 : Forces 17 181 19 [1,3,0,14,17,15,12,9,18,8,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175092 : Forces 17 181 19 [1,3,0,14,17,15,12,9,0,8,16,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165751 : Forces 17 181 18 [1,3,0,14,17,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165752 : Forces 17 181 18 [1,3,0,14,0,15,12,9,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step165753 : Forces 17 181 18 [1,3,0,14,0,15,12,9,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 27 ?_
  decide +kernel

theorem step142647 : Forces 17 181 17 [1,3,0,14,0,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165750⟩, True.intro⟩, step165751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142648 : Forces 17 181 17 [1,3,0,14,0,15,12,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step112737 : Forces 17 181 16 [1,3,0,14,0,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142644⟩, True.intro⟩, step142645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142646⟩, True.intro⟩, step142647⟩, True.intro⟩, step142648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112738 : Forces 17 181 16 [1,3,0,14,0,0,12,9,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(666,p 0x84e6b0c98b50b5a489e294824418820c2),(667,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step142649 : Forces 17 181 17 [1,3,0,14,0,0,12,9,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step142650 : Forces 17 181 17 [1,3,16,14,0,0,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step142651 : Forces 17 181 17 [1,3,0,14,16,0,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60e6ac6b5464b4a0524e4c831439882c518828c2),(1,p 0x12948631818c6),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step165754 : Forces 17 181 18 [1,3,0,14,0,16,12,9,0,8,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165755 : Forces 17 181 18 [1,3,17,14,0,16,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165756 : Forces 17 181 18 [1,3,0,14,17,16,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 12 33 ?_
  decide +kernel

theorem step165757 : Forces 17 181 18 [1,3,0,14,0,16,12,9,17,8,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step165758 : Forces 17 181 18 [1,3,0,14,0,16,12,9,0,8,15,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step142652 : Forces 17 181 17 [1,3,0,14,0,16,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165755⟩, True.intro⟩, step165756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142653 : Forces 17 181 17 [1,3,0,14,0,0,12,9,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step142654 : Forces 17 181 17 [1,3,0,14,0,0,12,9,0,8,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step112739 : Forces 17 181 16 [1,3,0,14,0,0,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142650⟩, True.intro⟩, step142651⟩, step142652⟩, True.intro⟩, True.intro⟩, step142653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112740 : Forces 17 181 16 [1,3,0,14,0,0,12,9,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89932 : Forces 17 181 15 [1,3,0,14,0,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112735⟩, True.intro⟩, step112736⟩, step112737⟩, True.intro⟩, True.intro⟩, step112738⟩, True.intro⟩, step112739⟩, True.intro⟩, step112740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112741 : Forces 17 181 16 [1,3,0,0,14,0,12,9,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step112742 : Forces 17 181 16 [1,3,15,0,14,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step112743 : Forces 17 181 16 [1,3,0,15,14,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac3a6ad464b4a0524e4c831439882c518828c2),(1,p 0x2141ac3662d464b4a0524e4c831431882c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step142655 : Forces 17 181 17 [1,3,0,0,14,15,12,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142656 : Forces 17 181 17 [1,3,16,0,14,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165759 : Forces 17 181 18 [1,3,0,16,14,15,12,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165760 : Forces 17 181 18 [1,3,17,16,14,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165761 : Forces 17 181 18 [1,3,0,16,14,15,12,9,17,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step165762 : Forces 17 181 18 [1,3,0,16,14,15,12,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step165763 : Forces 17 181 18 [1,3,0,16,14,15,12,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step142657 : Forces 17 181 17 [1,3,0,16,14,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165761⟩, True.intro⟩, step165762⟩, True.intro⟩, step165763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142658 : Forces 17 181 17 [1,3,0,0,14,15,12,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step165764 : Forces 17 181 18 [1,3,0,0,14,15,12,9,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292612928f34618830c2),(4,p 0x8506b0835635aa325a502d2714930f34618830c2),(12,p 0x8506b0735635aa325a50292712930f34518828c2),(8,p 0x109ad617292812938b24418820c2),(4,p 0x35ad1494891c318818c2),(2,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step165765 : Forces 17 181 18 [1,3,17,0,14,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step175093 : Forces 17 181 19 [1,3,0,17,14,15,12,9,0,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c34518828c2),(8,p 0x426b585ca4a04a4e24418820c2),(4,p 0xd6b452521c318818c2),(2,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step175094 : Forces 17 181 19 [1,3,18,17,14,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step175095 : Forces 17 181 19 [1,3,0,17,14,15,12,9,18,8,16,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step175096 : Forces 17 181 19 [1,3,0,17,14,15,12,9,0,8,16,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step165766 : Forces 17 181 18 [1,3,0,17,14,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step175093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165767 : Forces 17 181 18 [1,3,0,0,14,15,12,9,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step165768 : Forces 17 181 18 [1,3,0,0,14,15,12,9,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 11 13 27 ?_
  decide +kernel

theorem step142659 : Forces 17 181 17 [1,3,0,0,14,15,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165765⟩, step165766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142660 : Forces 17 181 17 [1,3,0,0,14,15,12,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112744 : Forces 17 181 16 [1,3,0,0,14,15,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142656⟩, step142657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142658⟩, True.intro⟩, step142659⟩, True.intro⟩, step142660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112745 : Forces 17 181 16 [1,3,0,0,14,0,12,9,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d61b316a18b48b5a0890628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step112746 : Forces 17 181 16 [1,3,0,0,14,0,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 10004 [(488,p 0x2141ac20d5906a8c98940b49ca92629134618830c2),(244,p 0x10a0d60d6acc96940a49c890628d2c518828c2),(488,p 0x25290c63091c318818c2),(487,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step112747 : Forces 17 181 16 [1,3,0,0,14,0,12,9,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step89933 : Forces 17 181 15 [1,3,0,0,14,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112742⟩, step112743⟩, True.intro⟩, step112744⟩, True.intro⟩, True.intro⟩, step112745⟩, True.intro⟩, step112746⟩, True.intro⟩, step112747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112748 : Forces 17 181 16 [1,3,0,0,0,14,12,9,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step112749 : Forces 17 181 16 [1,3,15,0,0,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step142661 : Forces 17 181 17 [1,3,0,15,0,14,12,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step142662 : Forces 17 181 17 [1,3,16,15,0,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step165769 : Forces 17 181 18 [1,3,0,15,16,14,12,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165770 : Forces 17 181 18 [1,3,17,15,16,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165771 : Forces 17 181 18 [1,3,0,15,16,14,12,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165772 : Forces 17 181 18 [1,3,0,15,16,14,12,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165773 : Forces 17 181 18 [1,3,0,15,16,14,12,9,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step142663 : Forces 17 181 17 [1,3,0,15,16,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165771⟩, True.intro⟩, step165772⟩, True.intro⟩, step165773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142664 : Forces 17 181 17 [1,3,0,15,0,14,12,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4283586cc5a862d22d682231482c518828c2),(417,p 0x2139ac3262d42d691a294824418820c2),(1250,p 0xb5ac294a)] ?_
  decide +kernel

theorem step142665 : Forces 17 181 17 [1,3,0,15,0,14,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step142666 : Forces 17 181 17 [1,3,0,15,0,14,12,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step112750 : Forces 17 181 16 [1,3,0,15,0,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142662⟩, True.intro⟩, step142663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142664⟩, True.intro⟩, step142665⟩, True.intro⟩, step142666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142667 : Forces 17 181 17 [1,3,0,0,15,14,12,9,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step142668 : Forces 17 181 17 [1,3,16,0,15,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step165774 : Forces 17 181 18 [1,3,0,16,15,14,12,9,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165775 : Forces 17 181 18 [1,3,17,16,15,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step165776 : Forces 17 181 18 [1,3,0,16,15,14,12,9,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step165777 : Forces 17 181 18 [1,3,0,16,15,14,12,9,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step165778 : Forces 17 181 18 [1,3,0,16,15,14,12,9,0,8,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab519312816938a4984a4a34618830c2),(4,p 0x84d5a8c96940b49c524c34618830c2),(12,p 0x74d5a8c96940a49c4a4c34518828c2),(8,p 0x3262d45ca4a04a4e24418820c2),(4,p 0x64b5a852521c318818c2),(2,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step142669 : Forces 17 181 17 [1,3,0,16,15,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165776⟩, True.intro⟩, step165777⟩, True.intro⟩, step165778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142670 : Forces 17 181 17 [1,3,0,0,15,14,12,9,16,8,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step142671 : Forces 17 181 17 [1,3,0,0,15,14,12,9,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step142672 : Forces 17 181 17 [1,3,0,0,15,14,12,9,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step112751 : Forces 17 181 16 [1,3,0,0,15,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142668⟩, step142669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142670⟩, True.intro⟩, step142671⟩, True.intro⟩, step142672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112752 : Forces 17 181 16 [1,3,0,0,0,14,12,9,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42735864c5a85ad23cb24418820c2),(1666,p 0x2d6b162108)] ?_
  decide +kernel

theorem step142673 : Forces 17 181 17 [1,3,0,0,0,14,12,9,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step142674 : Forces 17 181 17 [1,3,16,0,0,14,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step165779 : Forces 17 181 18 [1,3,0,16,0,14,12,9,0,8,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step165780 : Forces 17 181 18 [1,3,17,16,0,14,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 33 ?_
  decide +kernel

theorem step165781 : Forces 17 181 18 [1,3,0,16,17,14,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 33 ?_
  decide +kernel

theorem step165782 : Forces 17 181 18 [1,3,0,16,0,14,12,9,17,8,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step165783 : Forces 17 181 18 [1,3,0,16,0,14,12,9,0,8,15,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step142675 : Forces 17 181 17 [1,3,0,16,0,14,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step165779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165780⟩, True.intro⟩, step165781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142676 : Forces 17 181 17 [1,3,0,0,16,14,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(1,p 0x1294891c318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step142677 : Forces 17 181 17 [1,3,0,0,0,14,12,9,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step142678 : Forces 17 181 17 [1,3,0,0,0,14,12,9,0,8,15,10,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step112753 : Forces 17 181 16 [1,3,0,0,0,14,12,9,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step142673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142674⟩, step142675⟩, step142676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112754 : Forces 17 181 16 [1,3,0,0,0,14,12,9,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89934 : Forces 17 181 15 [1,3,0,0,0,14,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step112748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112749⟩, step112750⟩, step112751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112752⟩, True.intro⟩, step112753⟩, True.intro⟩, step112754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89935 : Forces 17 181 15 [1,3,0,0,0,0,12,9,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b4913cb24418820c2),(1666,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step89936 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step89937 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71620 : Forces 17 181 14 [1,3,0,0,0,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89931⟩, step89932⟩, step89933⟩, step89934⟩, True.intro⟩, True.intro⟩, step89935⟩, True.intro⟩, step89936⟩, True.intro⟩, step89937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53392 : Forces 17 181 13 [1,3,0,0,0,0,12,9,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71620
  decide +kernel

theorem step53393 : Forces 17 181 13 [1,3,0,0,0,0,0,9,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 147 [(5,p 0x8506b109ab50c5a462d05d54cf34618830c2),(1,p 0x8506b0d98b50c5a45ad055544f2c518828c2),(6,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(1,p 0x8506b0c98b50c5a45ad05533cd2c518828c2),(1,p 0x42835864c5a85ad255134d24418820c2),(3,p 0x35ad325ad444f3491c318818c2)] ?_
  decide +kernel

theorem step53394 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,8,12,10,0,6,5,2] [] Required := by
  refine priced 10005 [(412,p 0x8506b0835641aa3262505d545134618830c2),(207,p 0x8506b0835639aa3262505d344f2c518828c2),(206,p 0xd6b44a5244d2c91c318818c2),(309,p 0xd6b44a523cd2c91c318818c2),(1650,p 0x94a479a59218c6)] ?_
  decide +kernel

end Pure17L181
