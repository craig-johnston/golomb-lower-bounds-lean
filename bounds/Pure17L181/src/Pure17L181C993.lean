import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88698 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,9,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88699 : Forces 17 181 15 [1,3,14,0,0,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step110130 : Forces 17 181 16 [1,3,0,14,0,10,0,8,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step110131 : Forces 17 181 16 [1,3,15,14,0,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step139079 : Forces 17 181 17 [1,3,0,14,15,10,0,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step139080 : Forces 17 181 17 [1,3,16,14,15,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step162805 : Forces 17 181 18 [1,3,0,14,15,10,16,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162806 : Forces 17 181 18 [1,3,17,14,15,10,16,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step162807 : Forces 17 181 18 [1,3,0,14,15,10,16,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step162808 : Forces 17 181 18 [1,3,0,14,15,10,16,8,0,9,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step162809 : Forces 17 181 18 [1,3,0,14,15,10,16,8,0,9,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 11 13 29 ?_
  decide +kernel

theorem step139081 : Forces 17 181 17 [1,3,0,14,15,10,16,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162807⟩, True.intro⟩, step162808⟩, True.intro⟩, step162809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139082 : Forces 17 181 17 [1,3,0,14,15,10,0,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step139083 : Forces 17 181 17 [1,3,0,14,15,10,0,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139084 : Forces 17 181 17 [1,3,0,14,15,10,0,8,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110132 : Forces 17 181 16 [1,3,0,14,15,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139081⟩, True.intro⟩, step139082⟩, True.intro⟩, step139083⟩, True.intro⟩, step139084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139085 : Forces 17 181 17 [1,3,0,14,0,10,15,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139086 : Forces 17 181 17 [1,3,16,14,0,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step162810 : Forces 17 181 18 [1,3,0,14,16,10,15,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162811 : Forces 17 181 18 [1,3,17,14,16,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d454a4a04a4e)] ?_
  decide +kernel

theorem step162812 : Forces 17 181 18 [1,3,0,14,16,10,15,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162813 : Forces 17 181 18 [1,3,0,14,16,10,15,8,0,9,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162814 : Forces 17 181 18 [1,3,0,14,16,10,15,8,0,9,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139087 : Forces 17 181 17 [1,3,0,14,16,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162812⟩, True.intro⟩, step162813⟩, True.intro⟩, step162814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139088 : Forces 17 181 17 [1,3,0,14,0,10,15,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step139089 : Forces 17 181 17 [1,3,0,14,0,10,15,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step139090 : Forces 17 181 17 [1,3,0,14,0,10,15,8,0,9,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step110133 : Forces 17 181 16 [1,3,0,14,0,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139086⟩, True.intro⟩, step139087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139088⟩, True.intro⟩, step139089⟩, True.intro⟩, step139090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139091 : Forces 17 181 17 [1,3,0,14,0,10,0,8,15,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step139092 : Forces 17 181 17 [1,3,16,14,0,10,0,8,15,9,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(370,p 0x10a0d621356a18b48c5a0a9473111ca40c51862883142),(741,p 0x84f6b0c98b51320e61a3148),(2222,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step162815 : Forces 17 181 18 [1,3,0,14,16,10,0,8,15,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step162816 : Forces 17 181 18 [1,3,17,14,16,10,0,8,15,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad054939841ca)] ?_
  decide +kernel

theorem step162817 : Forces 17 181 18 [1,3,0,14,16,10,17,8,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step162818 : Forces 17 181 18 [1,3,0,14,16,10,0,8,15,9,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162819 : Forces 17 181 18 [1,3,0,14,16,10,0,8,15,9,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139093 : Forces 17 181 17 [1,3,0,14,16,10,0,8,15,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162818⟩, True.intro⟩, step162819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139094 : Forces 17 181 17 [1,3,0,14,0,10,16,8,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step139095 : Forces 17 181 17 [1,3,0,14,0,10,0,8,15,9,16,12,0,6,5,2] [] Required := by
  refine priced 10004 [(353,p 0x42835841ab1cd51728e626414834618830c2),(118,p 0x42835841ab1ad51528e622394834618830c2),(588,p 0x109cd61320e61a314824418820c2),(823,p 0xe738529418c6)] ?_
  decide +kernel

theorem step139096 : Forces 17 181 17 [1,3,0,14,0,10,0,8,15,9,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e626394834618830c2),(4,p 0x426ad4316916b41728e622394834618830c2),(12,p 0x3a6ad4316916b41524e622394834518828c2),(8,p 0x19316a16b49320e61e294824418820c2),(4,p 0x325ad4447398314a1c318818c2),(2,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step110134 : Forces 17 181 16 [1,3,0,14,0,10,0,8,15,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139092⟩, True.intro⟩, step139093⟩, True.intro⟩, step139094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139095⟩, True.intro⟩, step139096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139097 : Forces 17 181 17 [1,3,0,14,0,10,0,8,0,9,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step139098 : Forces 17 181 17 [1,3,16,14,0,10,0,8,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d6106ac6b5464c4a0a94731120a40c51862883142),(2,p 0x84e6b0a94941120e61a2948),(5,p 0x12948739c294a)] ?_
  decide +kernel

theorem step139099 : Forces 17 181 17 [1,3,0,14,16,10,0,8,0,9,15,12,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac735464c4a0b94730839441c834618830c2),(715,p 0x4a521ce70e18c4)] ?_
  decide +kernel

theorem step139100 : Forces 17 181 17 [1,3,0,14,0,10,16,8,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step139101 : Forces 17 181 17 [1,3,0,14,0,10,0,8,16,9,15,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step139102 : Forces 17 181 17 [1,3,0,14,0,10,0,8,0,9,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110135 : Forces 17 181 16 [1,3,0,14,0,10,0,8,0,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139098⟩, True.intro⟩, step139099⟩, True.intro⟩, step139100⟩, True.intro⟩, step139101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110136 : Forces 17 181 16 [1,3,0,14,0,10,0,8,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step88700 : Forces 17 181 15 [1,3,0,14,0,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110131⟩, True.intro⟩, step110132⟩, True.intro⟩, step110133⟩, True.intro⟩, step110134⟩, True.intro⟩, step110135⟩, True.intro⟩, step110136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110137 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step110138 : Forces 17 181 16 [1,3,15,0,14,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step139103 : Forces 17 181 17 [1,3,0,15,14,10,0,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step139104 : Forces 17 181 17 [1,3,16,15,14,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step139105 : Forces 17 181 17 [1,3,0,15,14,10,16,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step139106 : Forces 17 181 17 [1,3,0,15,14,10,0,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139107 : Forces 17 181 17 [1,3,0,15,14,10,0,8,0,9,16,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a0b94730939441c834618830c2)] ?_
  decide +kernel

theorem step139108 : Forces 17 181 17 [1,3,0,15,14,10,0,8,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110139 : Forces 17 181 16 [1,3,0,15,14,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139105⟩, True.intro⟩, step139106⟩, True.intro⟩, step139107⟩, True.intro⟩, step139108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139109 : Forces 17 181 17 [1,3,0,0,14,10,15,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step162820 : Forces 17 181 18 [1,3,16,0,14,10,15,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step162821 : Forces 17 181 18 [1,3,16,17,14,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step162822 : Forces 17 181 18 [1,3,16,0,14,10,15,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step174120 : Forces 17 181 19 [1,3,16,0,14,10,15,8,0,9,17,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step174121 : Forces 17 181 19 [1,3,16,18,14,10,15,8,0,9,17,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174122 : Forces 17 181 19 [1,3,16,0,14,10,15,8,18,9,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174123 : Forces 17 181 19 [1,3,16,0,14,10,15,8,0,9,17,12,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step162823 : Forces 17 181 18 [1,3,16,0,14,10,15,8,0,9,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162824 : Forces 17 181 18 [1,3,16,0,14,10,15,8,0,9,0,12,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step139110 : Forces 17 181 17 [1,3,16,0,14,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162822⟩, True.intro⟩, step162823⟩, True.intro⟩, step162824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162825 : Forces 17 181 18 [1,3,0,16,14,10,15,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162826 : Forces 17 181 18 [1,3,17,16,14,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step162827 : Forces 17 181 18 [1,3,0,16,14,10,15,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step162828 : Forces 17 181 18 [1,3,0,16,14,10,15,8,0,9,17,12,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(371,p 0x42835841ab1ad519312814938a4984a4a34618830c2)] ?_
  decide +kernel

theorem step162829 : Forces 17 181 18 [1,3,0,16,14,10,15,8,0,9,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139111 : Forces 17 181 17 [1,3,0,16,14,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162827⟩, True.intro⟩, step162828⟩, True.intro⟩, step162829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139112 : Forces 17 181 17 [1,3,0,0,14,10,15,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step139113 : Forces 17 181 17 [1,3,0,0,14,10,15,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step139114 : Forces 17 181 17 [1,3,0,0,14,10,15,8,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 4 7 11 15 39 ?_
  decide +kernel

theorem step110140 : Forces 17 181 16 [1,3,0,0,14,10,15,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139110⟩, step139111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139112⟩, True.intro⟩, step139113⟩, True.intro⟩, step139114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110141 : Forces 17 181 16 [1,3,0,0,14,10,0,8,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step110142 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step110143 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step88701 : Forces 17 181 15 [1,3,0,0,14,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110138⟩, step110139⟩, True.intro⟩, True.intro⟩, step110140⟩, True.intro⟩, step110141⟩, True.intro⟩, step110142⟩, True.intro⟩, step110143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110144 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step110145 : Forces 17 181 16 [1,3,15,0,0,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step139115 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139116 : Forces 17 181 17 [1,3,16,15,0,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0c98b51529281a2948),(1,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step162830 : Forces 17 181 18 [1,3,0,15,16,10,14,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162831 : Forces 17 181 18 [1,3,17,15,16,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 32 ?_
  decide +kernel

theorem step162832 : Forces 17 181 18 [1,3,0,15,16,10,14,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162833 : Forces 17 181 18 [1,3,0,15,16,10,14,8,0,9,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162834 : Forces 17 181 18 [1,3,0,15,16,10,14,8,0,9,0,12,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 40 ?_
  decide +kernel

theorem step139117 : Forces 17 181 17 [1,3,0,15,16,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162832⟩, True.intro⟩, step162833⟩, True.intro⟩, step162834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139118 : Forces 17 181 17 [1,3,0,15,0,10,14,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step162835 : Forces 17 181 18 [1,3,0,15,0,10,14,8,0,9,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162836 : Forces 17 181 18 [1,3,17,15,0,10,14,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 32 ?_
  decide +kernel

theorem step162837 : Forces 17 181 18 [1,3,0,15,17,10,14,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step162838 : Forces 17 181 18 [1,3,0,15,0,10,14,8,17,9,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step162839 : Forces 17 181 18 [1,3,0,15,0,10,14,8,0,9,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step139119 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,9,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162836⟩, True.intro⟩, step162837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139120 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step110146 : Forces 17 181 16 [1,3,0,15,0,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139116⟩, True.intro⟩, step139117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139118⟩, True.intro⟩, step139119⟩, True.intro⟩, step139120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139121 : Forces 17 181 17 [1,3,0,0,15,10,14,8,0,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step162840 : Forces 17 181 18 [1,3,16,0,15,10,14,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step162841 : Forces 17 181 18 [1,3,16,17,15,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step162842 : Forces 17 181 18 [1,3,16,0,15,10,14,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step174124 : Forces 17 181 19 [1,3,16,0,15,10,14,8,0,9,17,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step174125 : Forces 17 181 19 [1,3,16,18,15,10,14,8,0,9,17,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174126 : Forces 17 181 19 [1,3,16,0,15,10,14,8,18,9,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174127 : Forces 17 181 19 [1,3,16,0,15,10,14,8,0,9,17,12,18,6,5,2] [] Required := by
  refine collision 10 12 12 15 29 ?_
  decide +kernel

theorem step162843 : Forces 17 181 18 [1,3,16,0,15,10,14,8,0,9,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162844 : Forces 17 181 18 [1,3,16,0,15,10,14,8,0,9,0,12,17,6,5,2] [] Required := by
  refine priced 10003 [(136,p 0x21356a3262502d2714930949478c41862083102),(137,p 0x109ab5192d2816938a49878c41862083102),(409,p 0xe9ab5192d2814938949878c41852082902),(273,p 0x64c5a8b94940949c58841842082102),(136,p 0xc96b50a4a42108),(454,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step139122 : Forces 17 181 17 [1,3,16,0,15,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162842⟩, True.intro⟩, step162843⟩, True.intro⟩, step162844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162845 : Forces 17 181 18 [1,3,0,16,15,10,14,8,0,9,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162846 : Forces 17 181 18 [1,3,17,16,15,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d454a4a04a4e),(1666,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step162847 : Forces 17 181 18 [1,3,0,16,15,10,14,8,17,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step162848 : Forces 17 181 18 [1,3,0,16,15,10,14,8,0,9,17,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x42835841ab1cd519312816938a4984a4a34618830c2)] ?_
  decide +kernel

theorem step162849 : Forces 17 181 18 [1,3,0,16,15,10,14,8,0,9,0,12,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab519312816938a4984a4a34618830c2),(4,p 0x84d5a8c96940b49c524c34618830c2),(12,p 0x74d5a8c96940a49c4a4c34518828c2),(8,p 0x3262d45ca4a04a4e24418820c2),(4,p 0x64b5a852521c318818c2),(2,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step139123 : Forces 17 181 17 [1,3,0,16,15,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162847⟩, True.intro⟩, step162848⟩, True.intro⟩, step162849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139124 : Forces 17 181 17 [1,3,0,0,15,10,14,8,16,9,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step139125 : Forces 17 181 17 [1,3,0,0,15,10,14,8,0,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139126 : Forces 17 181 17 [1,3,0,0,15,10,14,8,0,9,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step110147 : Forces 17 181 16 [1,3,0,0,15,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139122⟩, step139123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139124⟩, True.intro⟩, step139125⟩, True.intro⟩, step139126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110148 : Forces 17 181 16 [1,3,0,0,0,10,14,8,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step110149 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110150 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88702 : Forces 17 181 15 [1,3,0,0,0,10,14,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110145⟩, step110146⟩, step110147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110148⟩, True.intro⟩, step110149⟩, True.intro⟩, step110150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110151 : Forces 17 181 16 [1,3,0,0,0,10,0,8,14,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step110152 : Forces 17 181 16 [1,3,15,0,0,10,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step110153 : Forces 17 181 16 [1,3,0,15,0,10,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(227,p 0x2141ac4272d4316918b41728e626414834618830c2),(455,p 0x2141ac3662d4316916b41524e62231482c518828c2),(454,p 0x109cd619316a16b49320e61a314824418820c2),(455,p 0x2d6b0e738529418c6),(227,p 0xb5ac294a)] ?_
  decide +kernel

theorem step139127 : Forces 17 181 17 [1,3,0,0,15,10,0,8,14,9,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step139128 : Forces 17 181 17 [1,3,16,0,15,10,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step139129 : Forces 17 181 17 [1,3,0,16,15,10,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 7 10 31 ?_
  decide +kernel

theorem step139130 : Forces 17 181 17 [1,3,0,0,15,10,16,8,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step139131 : Forces 17 181 17 [1,3,0,0,15,10,0,8,14,9,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step139132 : Forces 17 181 17 [1,3,0,0,15,10,0,8,14,9,0,12,16,6,5,2] [] Required := by
  refine collision 7 9 12 14 22 ?_
  decide +kernel

theorem step110154 : Forces 17 181 16 [1,3,0,0,15,10,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139128⟩, step139129⟩, True.intro⟩, True.intro⟩, step139130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139131⟩, True.intro⟩, step139132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110155 : Forces 17 181 16 [1,3,0,0,0,10,15,8,14,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step139133 : Forces 17 181 17 [1,3,0,0,0,10,0,8,14,9,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa2e51cc4cf34618830c2),(4,p 0x8506b0835635aa2e51cc44f34618830c2),(12,p 0x8506b0735635aa2a49cc44f34518828c2),(8,p 0x2135ac2641cc3cb24418820c2),(4,p 0x35ad2239cc3491c318818c2),(2,p 0xd6b439ce2c91c318818c2)] ?_
  decide +kernel

theorem step139134 : Forces 17 181 17 [1,3,16,0,0,10,0,8,14,9,15,12,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835841ab1cd51728e62678c41862083102),(294,p 0x109cd61320e61a58841842082102),(883,p 0x1ce7162108)] ?_
  decide +kernel

theorem step139135 : Forces 17 181 17 [1,3,0,16,0,10,0,8,14,9,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(435,p 0x42835841ab1cd51728e626414834618830c2),(652,p 0x109cd61320e61a314824418820c2),(652,p 0xe738529418c6),(218,p 0x529418c6)] ?_
  decide +kernel

theorem step139136 : Forces 17 181 17 [1,3,0,0,16,10,0,8,14,9,15,12,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x42835841ab1cd51728e612728f34618830c2),(172,p 0xd6b488e73091c318818c2),(345,p 0x1218c6)] ?_
  decide +kernel

theorem step139137 : Forces 17 181 17 [1,3,0,0,0,10,16,8,14,9,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step139138 : Forces 17 181 17 [1,3,0,0,0,10,0,8,14,9,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step110156 : Forces 17 181 16 [1,3,0,0,0,10,0,8,14,9,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139134⟩, step139135⟩, step139136⟩, True.intro⟩, step139137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110157 : Forces 17 181 16 [1,3,0,0,0,10,0,8,14,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d231682e51cc4cf34618830c2),(4,p 0x84d5a862d22d682e51cc44f34618830c2),(12,p 0x74d5a862d22d682a49cc44f34518828c2),(8,p 0x3262d42d692641cc3cb24418820c2),(4,p 0x192d6a2239cc3491c318818c2),(2,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step88703 : Forces 17 181 15 [1,3,0,0,0,10,0,8,14,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110152⟩, step110153⟩, step110154⟩, True.intro⟩, step110155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110156⟩, True.intro⟩, step110157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110158 : Forces 17 181 16 [1,3,0,0,0,10,0,8,0,9,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step110159 : Forces 17 181 16 [1,3,15,0,0,10,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step139139 : Forces 17 181 17 [1,3,0,15,0,10,0,8,0,9,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step139140 : Forces 17 181 17 [1,3,16,15,0,10,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step139141 : Forces 17 181 17 [1,3,0,15,16,10,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step139142 : Forces 17 181 17 [1,3,0,15,0,10,16,8,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step139143 : Forces 17 181 17 [1,3,0,15,0,10,0,8,16,9,14,12,0,6,5,2] [] Required := by
  refine priced 10003 [(435,p 0x42835841ab1cd51728e626414834618830c2),(652,p 0x109cd61320e61a314824418820c2),(652,p 0xe738529418c6),(218,p 0x529418c6)] ?_
  decide +kernel

theorem step139144 : Forces 17 181 17 [1,3,0,15,0,10,0,8,0,9,14,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98941728e626394834618830c2),(4,p 0xc96941728e622394834618830c2),(12,p 0xc96941524e622394834518828c2),(8,p 0xb94941320e61e294824418820c2),(4,p 0x5252447398314a1c318818c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step110160 : Forces 17 181 16 [1,3,0,15,0,10,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139140⟩, True.intro⟩, step139141⟩, True.intro⟩, step139142⟩, True.intro⟩, step139143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110161 : Forces 17 181 16 [1,3,0,0,15,10,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step110162 : Forces 17 181 16 [1,3,0,0,0,10,15,8,0,9,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step110163 : Forces 17 181 16 [1,3,0,0,0,10,0,8,15,9,14,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step110164 : Forces 17 181 16 [1,3,0,0,0,10,0,8,0,9,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88704 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,9,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110159⟩, step110160⟩, step110161⟩, True.intro⟩, step110162⟩, True.intro⟩, step110163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88705 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,9,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71466 : Forces 17 181 14 [1,3,0,0,0,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88699⟩, step88700⟩, step88701⟩, True.intro⟩, step88702⟩, True.intro⟩, step88703⟩, True.intro⟩, step88704⟩, True.intro⟩, step88705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52890 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71466
  decide +kernel

theorem step52891 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,0,0,12,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4309ab5192d282a51cc4cf34618830c2),(2,p 0x3ac96b51729282641cc3cd24418820c2),(3,p 0x3ac96b51525282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure17L181
