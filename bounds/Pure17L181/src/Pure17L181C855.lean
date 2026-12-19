import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27893 : Forces 17 181 12 [1,3,0,0,0,10,0,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50859 : Forces 17 181 13 [1,3,11,0,0,10,0,8,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step50860 : Forces 17 181 13 [1,3,11,12,0,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step50861 : Forces 17 181 13 [1,3,11,0,12,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x86141ac4272d464c4a0b94730939478c41862083102),(193,p 0x86141ac4272d464c4a0a94730939478c41862083102),(192,p 0x86141ac426ad464c4a0a94730939478c41862083102),(192,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step70208 : Forces 17 181 14 [1,3,11,0,0,10,12,8,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70209 : Forces 17 181 14 [1,3,11,13,0,10,12,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70210 : Forces 17 181 14 [1,3,11,0,13,10,12,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70211 : Forces 17 181 14 [1,3,11,0,0,10,12,8,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step70212 : Forces 17 181 14 [1,3,11,0,0,10,12,8,0,9,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step70213 : Forces 17 181 14 [1,3,11,0,0,10,12,8,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step70214 : Forces 17 181 14 [1,3,11,0,0,10,12,8,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step50862 : Forces 17 181 13 [1,3,11,0,0,10,12,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70209⟩, step70210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70211⟩, True.intro⟩, step70212⟩, True.intro⟩, step70213⟩, step70214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50863 : Forces 17 181 13 [1,3,11,0,0,10,0,8,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 99 [(4,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(5,p 0x86141ac366ad4316916b41528e62268a41852082902),(1,p 0x2174d6b0c98b5111ce61a48841842082102),(2,p 0x84d6b4c96b5111ce61a2108),(4,p 0x739c)] ?_
  decide +kernel

theorem step50864 : Forces 17 181 13 [1,3,11,0,0,10,0,8,0,9,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(370,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step50865 : Forces 17 181 13 [1,3,11,0,0,10,0,8,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x850734839874d5a8c96941524e62278c41852082902),(1,p 0x850734839874d5a8c96941524e62268a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step70215 : Forces 17 181 14 [1,3,11,0,0,10,0,8,0,9,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step70216 : Forces 17 181 14 [1,3,11,13,0,10,0,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0xd9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step70217 : Forces 17 181 14 [1,3,11,0,13,10,0,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a94730939478c41862083102),(1,p 0x39ce)] ?_
  decide +kernel

theorem step134002 : Forces 17 181 17 [1,3,11,0,0,10,13,8,0,9,0,6,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134003 : Forces 17 181 17 [1,3,11,16,0,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step172852 : Forces 17 181 19 [1,3,11,0,16,10,13,8,0,9,0,6,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step172853 : Forces 17 181 19 [1,3,11,18,16,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x42835874d5a8c96940a49c4a4c),(715,p 0xe9ad619316a2a5250)] ?_
  decide +kernel

theorem step172854 : Forces 17 181 19 [1,3,11,0,16,10,13,8,18,9,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step172855 : Forces 17 181 19 [1,3,11,0,16,10,13,8,0,9,18,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step172856 : Forces 17 181 19 [1,3,11,0,16,10,13,8,0,9,0,6,18,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step158972 : Forces 17 181 18 [1,3,11,0,16,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step172852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172854⟩, True.intro⟩, step172855⟩, True.intro⟩, step172856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134004 : Forces 17 181 17 [1,3,11,0,16,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step158972
  decide +kernel

theorem step134005 : Forces 17 181 17 [1,3,11,0,0,10,13,8,16,9,0,6,0,12,5,2] [] Required := by
  refine priced 10001 [(286,p 0x42835874d5a862d231682278c41862083102),(571,p 0x4283586cd5a862d22d682268a41852082902),(572,p 0x366b5864b5a86922106)] ?_
  decide +kernel

theorem step134006 : Forces 17 181 17 [1,3,11,0,0,10,13,8,0,9,16,6,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step134007 : Forces 17 181 17 [1,3,11,0,0,10,13,8,0,9,0,6,16,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b316a2a525025271e58841842082102)] ?_
  decide +kernel

theorem step106408 : Forces 17 181 16 [1,3,11,0,0,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step134002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134003⟩, step134004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134005⟩, True.intro⟩, step134006⟩, True.intro⟩, step134007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86095 : Forces 17 181 15 [1,3,11,0,0,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step106408
  decide +kernel

theorem step70218 : Forces 17 181 14 [1,3,11,0,0,10,13,8,0,9,0,6,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step86095
  decide +kernel

theorem step70219 : Forces 17 181 14 [1,3,11,0,0,10,0,8,13,9,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2141ac3a6ad4316918b41528e62268c41862083102),(323,p 0x109cd619316a16b49320e61a58841842082102),(322,p 0x6cd6b0c96b5111ce61a2108),(323,p 0x35ad16b5911ce61a2108)] ?_
  decide +kernel

theorem step70220 : Forces 17 181 14 [1,3,11,0,0,10,0,8,0,9,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70221 : Forces 17 181 14 [1,3,11,0,0,10,0,8,0,9,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50866 : Forces 17 181 13 [1,3,11,0,0,10,0,8,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70216⟩, step70217⟩, True.intro⟩, step70218⟩, True.intro⟩, step70219⟩, True.intro⟩, step70220⟩, True.intro⟩, step70221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27894 : Forces 17 181 12 [1,3,11,0,0,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50860⟩, step50861⟩, True.intro⟩, step50862⟩, True.intro⟩, step50863⟩, True.intro⟩, step50864⟩, True.intro⟩, step50865⟩, step50866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27895 : Forces 17 181 12 [1,3,0,11,0,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(46,p 0x10c2835884e5a8c98941728e622414834618830c2),(139,p 0x10c2835884d5a8c98941528e622414834618830c2),(46,p 0x10c2835884d5a8c98941528e622394834618830c2),(417,p 0x10c283587cd5a8c98941528e622394834618830c2),(139,p 0x10c283586cc5a8c94941524e61e314824418820c2),(232,p 0x10ba6b5864c5a8a94941120e61a294824418820c2),(416,p 0xe73839ce)] ?_
  decide +kernel

theorem step27896 : Forces 17 181 12 [1,3,0,0,11,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10c2835884d5a8c98941528e612728f34618830c2),(1,p 0x1ce70739c18c6)] ?_
  decide +kernel

theorem step50867 : Forces 17 181 13 [1,3,0,0,0,10,11,8,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70222 : Forces 17 181 14 [1,3,12,0,0,10,11,8,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70223 : Forces 17 181 14 [1,3,12,13,0,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step70224 : Forces 17 181 14 [1,3,12,0,13,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70225 : Forces 17 181 14 [1,3,12,0,0,10,11,8,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step70226 : Forces 17 181 14 [1,3,12,0,0,10,11,8,0,9,13,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step70227 : Forces 17 181 14 [1,3,12,0,0,10,11,8,0,9,0,6,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step86096 : Forces 17 181 15 [1,3,12,0,0,10,11,8,0,9,0,6,0,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step86097 : Forces 17 181 15 [1,3,12,14,0,10,11,8,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step86098 : Forces 17 181 15 [1,3,12,0,14,10,11,8,0,9,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step86099 : Forces 17 181 15 [1,3,12,0,0,10,11,8,14,9,0,6,0,13,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac366ad431692268a41852082902),(556,p 0xd9ad619316a1a48841842082102),(278,p 0xd9ad6192d6a162108),(277,p 0xb5ac294a),(834,p 0x294a)] ?_
  decide +kernel

theorem step86100 : Forces 17 181 15 [1,3,12,0,0,10,11,8,0,9,14,6,0,13,5,2] [] Required := by
  refine collision 10 12 13 16 20 ?_
  decide +kernel

theorem step86101 : Forces 17 181 15 [1,3,12,0,0,10,11,8,0,9,0,6,14,13,5,2] [] Required := by
  refine collision 11 13 13 16 20 ?_
  decide +kernel

theorem step70228 : Forces 17 181 14 [1,3,12,0,0,10,11,8,0,9,0,6,0,13,5,2] [] Required := by
  refine splitGap ?_ step86096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86097⟩, step86098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86099⟩, True.intro⟩, step86100⟩, True.intro⟩, step86101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50868 : Forces 17 181 13 [1,3,12,0,0,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70223⟩, step70224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70225⟩, True.intro⟩, step70226⟩, True.intro⟩, step70227⟩, step70228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50869 : Forces 17 181 13 [1,3,0,12,0,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50870 : Forces 17 181 13 [1,3,0,0,12,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50871 : Forces 17 181 13 [1,3,0,0,0,10,11,8,12,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step50872 : Forces 17 181 13 [1,3,0,0,0,10,11,8,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step50873 : Forces 17 181 13 [1,3,0,0,0,10,11,8,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 10006 [(15,p 0x85073483988505a8d9a940c49c5a4c4d134618830c2),(29,p 0x850734839884d5a8c98940b49c524c4cf34618830c2),(780,p 0x850734839874d5a8c96940a49c4a4c44f34518828c2),(147,p 0x85073483986cd5a8c94940a49c4a4c3cb24418820c2),(103,p 0x839c64b5a852523491c318818c2)] ?_
  decide +kernel

theorem step50874 : Forces 17 181 13 [1,3,0,0,0,10,11,8,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step27897 : Forces 17 181 12 [1,3,0,0,0,10,11,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50868⟩, step50869⟩, step50870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50871⟩, True.intro⟩, step50872⟩, True.intro⟩, step50873⟩, step50874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27898 : Forces 17 181 12 [1,3,0,0,0,10,0,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(321,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(36,p 0x10c283586cc5a862d231682a51cc4cd34518828c2),(72,p 0x10c283586cc5a862d22d682a51cc4cd2c518828c2),(35,p 0x10c283586cc5a862d22d682a51cc3cd2c518828c2),(465,p 0x10c283586cc5a862d22d682a49cc3cd2c518828c2),(35,p 0x86139ac3262d42d692641cc34b24418820c2),(143,p 0x109ad6992d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27899 : Forces 17 181 12 [1,3,0,0,0,10,0,8,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10004 [(95,p 0x10c2835841ab20d51b31283261cc4d13c718838c2),(48,p 0x10c2835841ab20d51b31282e51cc4cf34618830c2),(238,p 0x10c2835841ab1ad51931282e51cc4cf34618830c2),(48,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(238,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(190,p 0x42e9ad61525282241cc34924418820c2),(191,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step27900 : Forces 17 181 12 [1,3,0,0,0,10,0,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10000 [(229,p 0x10a0e69073109ab51931282e51cc4cf34618830c2),(571,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(57,p 0x10a0e690730d9ab51729282a49cc44b24418820c2),(57,p 0x10a0e690730d9ab51729282641cc34924418820c2),(57,p 0x10a0e690730d98b51529282641cc34924418820c2)] ?_
  decide +kernel

theorem step50875 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,0,6,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step50876 : Forces 17 181 13 [1,3,12,0,0,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step50877 : Forces 17 181 13 [1,3,0,12,0,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835884e5a8c98941728e622414834618830c2),(428,p 0x4283587cd5a8c98941528e622394834618830c2),(143,p 0x42835874d5a8c98941528e622394834518828c2),(143,p 0x42735864c5a8a94941320e61a294824418820c2),(143,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step50878 : Forces 17 181 13 [1,3,0,0,12,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835884d5a8c98941528e612728f34618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step70229 : Forces 17 181 14 [1,3,0,0,0,10,12,8,0,9,0,6,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70230 : Forces 17 181 14 [1,3,13,0,0,10,12,8,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step70231 : Forces 17 181 14 [1,3,0,13,0,10,12,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(417,p 0x2141ac426ad464c4a05a4e292622414834618830c2),(208,p 0x2141ac3e6ad464c4a0524e292622414834618830c2),(278,p 0x109cd619316a2a525025271a294824418820c2),(139,p 0xe9ad619316a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step70232 : Forces 17 181 14 [1,3,0,0,13,10,12,8,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 9997 [(196,p 0x2141ac4272d464c4a05a4e29261492913c618830c2),(392,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(131,p 0x10a0d61b316a2e5250292712930d2c518828c2),(65,p 0x10a0d61b316a2e5250292712930d24418820c2)] ?_
  decide +kernel

theorem step70233 : Forces 17 181 14 [1,3,0,0,0,10,12,8,13,9,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step70234 : Forces 17 181 14 [1,3,0,0,0,10,12,8,0,9,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step70235 : Forces 17 181 14 [1,3,0,0,0,10,12,8,0,9,0,6,13,11,5,2] [] Required := by
  refine collision 5 8 11 14 30 ?_
  decide +kernel

theorem step50879 : Forces 17 181 13 [1,3,0,0,0,10,12,8,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step70229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70230⟩, step70231⟩, step70232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70233⟩, True.intro⟩, step70234⟩, True.intro⟩, step70235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50880 : Forces 17 181 13 [1,3,0,0,0,10,0,8,12,9,0,6,0,11,5,2] [] Required := by
  refine priced 9998 [(266,p 0x42835884d5a862d231682e51cc4cf34618830c2),(160,p 0x42835874d5a862d231682a51cc44f34618830c2),(53,p 0x4283586cc5a862d231682a51cc44d2c518828c2),(212,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(266,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(213,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step50881 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,12,6,0,11,5,2] [] Required := by
  refine collision 10 12 13 16 18 ?_
  decide +kernel

theorem step50882 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,9,0,6,12,11,5,2] [] Required := by
  refine collision 11 13 13 16 18 ?_
  decide +kernel

theorem step27901 : Forces 17 181 12 [1,3,0,0,0,10,0,8,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step50875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50876⟩, step50877⟩, step50878⟩, True.intro⟩, step50879⟩, True.intro⟩, step50880⟩, True.intro⟩, step50881⟩, True.intro⟩, step50882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11207 : Forces 17 181 11 [1,3,0,0,0,10,0,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27894⟩, step27895⟩, step27896⟩, True.intro⟩, step27897⟩, True.intro⟩, step27898⟩, True.intro⟩, step27899⟩, True.intro⟩, step27900⟩, step27901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27902 : Forces 17 181 12 [1,3,0,0,0,0,10,8,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931281693954cf34618830c2),(4,p 0x218506b109ab5192d2816939544f34618830c2),(12,p 0x218506b0e9ab5192d2814939344f34518828c2),(8,p 0x2184d6b0c98b51729281293913cb24418820c2),(4,p 0x109ad6992d6a14948f3491c318818c2),(2,p 0x426b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step50883 : Forces 17 181 13 [1,3,11,0,0,0,10,8,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step50884 : Forces 17 181 13 [1,3,11,12,0,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step50885 : Forces 17 181 13 [1,3,11,0,12,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9994 [(80,p 0x86141ac4282d46cc4a0624e5ca31489041882084102),(119,p 0x86141ac4282d46cc4a0624e54a31489041872083902),(625,p 0x86141ac366ad464b4a0524e4c831468a41852082902),(40,p 0x86141ac3662d45ca4a0524e44831468a41852082902),(266,p 0x41ce16b5863182108),(226,p 0xe738318c)] ?_
  decide +kernel

theorem step70236 : Forces 17 181 14 [1,3,11,0,0,12,10,8,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70237 : Forces 17 181 14 [1,3,11,13,0,12,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step70238 : Forces 17 181 14 [1,3,11,0,13,12,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70239 : Forces 17 181 14 [1,3,11,0,0,12,10,8,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step70240 : Forces 17 181 14 [1,3,11,0,0,12,10,8,0,9,13,6,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step70241 : Forces 17 181 14 [1,3,11,0,0,12,10,8,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step70242 : Forces 17 181 14 [1,3,11,0,0,12,10,8,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 15 18 ?_
  decide +kernel

theorem step50886 : Forces 17 181 13 [1,3,11,0,0,12,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70237⟩, step70238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70239⟩, True.intro⟩, step70240⟩, True.intro⟩, step70241⟩, step70242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50887 : Forces 17 181 13 [1,3,11,0,0,0,10,8,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0x86141ac426ad4316918b40b59caa678c41862083102),(244,p 0x86141ac3a6ad4316918b40b59caa268a41852082902),(182,p 0x218506b0d98b50c5a4aa268a41852082902),(243,p 0x218506b0d98b50c5a49a258a41852082902),(365,p 0x10ba6b5864c5a889e58841842082102),(30,p 0x426b5a64b5a879a2108),(152,p 0x294a)] ?_
  decide +kernel

theorem step50888 : Forces 17 181 13 [1,3,11,0,0,0,10,8,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50889 : Forces 17 181 13 [1,3,11,0,0,0,10,8,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step50890 : Forces 17 181 13 [1,3,11,0,0,0,10,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step27903 : Forces 17 181 12 [1,3,11,0,0,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50884⟩, step50885⟩, step50886⟩, True.intro⟩, True.intro⟩, step50887⟩, True.intro⟩, step50888⟩, True.intro⟩, step50889⟩, step50890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27904 : Forces 17 181 12 [1,3,0,11,0,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(42,p 0x10c2835884e5a8c98940c49caa241483c618830c2),(126,p 0x10c2835884e5a8c98940b49caa241483c618830c2),(42,p 0x10c2835884e5a8c98940b49caa2414834618830c2),(378,p 0x10c2835874d5a8c96940a49c9a239482c518828c2),(210,p 0x10c283586cc5a8c96940a49c9a239482c518828c2),(336,p 0x10ba6b5864c5a8a92940949c89a294824418820c2),(253,p 0xe738318c)] ?_
  decide +kernel

theorem step27905 : Forces 17 181 12 [1,3,0,0,11,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(119,p 0x10c283588505a8d98940c49cb94629144818840c2),(238,p 0x10c2835884e5a8c98940b49ca92629134618830c2),(357,p 0x10c283586cd5a8c96940a49c990628d2c518828c2),(119,p 0x10c283586cc5a8c94940a49c890628d2c518828c2),(715,p 0xe73818c6)] ?_
  decide +kernel

theorem step50891 : Forces 17 181 13 [1,3,0,0,0,11,10,8,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70243 : Forces 17 181 14 [1,3,12,0,0,11,10,8,0,9,0,6,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step70244 : Forces 17 181 14 [1,3,12,13,0,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step70245 : Forces 17 181 14 [1,3,12,0,13,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9997 [(52,p 0x430a0d621416a366250312716930a49489041882084102),(210,p 0x430a0d621416a366250312716930a49489041872083902),(52,p 0x430a0d621416a326250312716930a49489041872083902),(79,p 0x430a0d61b356a325250292714930949468a41852082902),(392,p 0x218506b0d9ab519292814938949868a41852082902),(1047,p 0x739c)] ?_
  decide +kernel

theorem step70246 : Forces 17 181 14 [1,3,12,0,0,11,10,8,13,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step70247 : Forces 17 181 14 [1,3,12,0,0,11,10,8,0,9,13,6,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x430a0d6106ac83546cc4a0624e2d262688e41872083902),(303,p 0x430a0d6106ac73546cc4a05a4e29262278c41862083102),(23,p 0x430a0d60e6ac6b5464c4a0524e25262278c41862083102),(186,p 0x42d9ad61525281a58841842082102),(117,p 0x426b5a29291a2108),(361,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step70248 : Forces 17 181 14 [1,3,12,0,0,11,10,8,0,9,0,6,13,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x42839a41cc4282d46cc4a0624e2d262a88e41872083902),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(5,p 0x42839a41cc366ad45ca4a0524e25262268841842082102),(1,p 0x3dce18b5894a42108),(3,p 0x39ce16b5894a42108)] ?_
  decide +kernel

theorem step70249 : Forces 17 181 14 [1,3,12,0,0,11,10,8,0,9,0,6,0,13,5,2] [] Required := by
  refine collision 6 8 13 15 18 ?_
  decide +kernel

theorem step50892 : Forces 17 181 13 [1,3,12,0,0,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step70243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70244⟩, step70245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70246⟩, True.intro⟩, step70247⟩, True.intro⟩, step70248⟩, step70249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50893 : Forces 17 181 13 [1,3,0,12,0,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x86141ac426ad464c4a05a4e292622414834618830c2),(334,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(222,p 0x86141ac3a6ad464b4a0524e29262239482c518828c2),(333,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step50894 : Forces 17 181 13 [1,3,0,0,12,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(432,p 0x86141ac427ad46cc4a05a4e29261492913c718838c2),(109,p 0x86141ac3a6ad464b4a0524e292612928f34618830c2),(108,p 0x430a0d61b316a2e5250292712930d2c418820c2),(216,p 0x10ba6b5864b5a8a9294091c318818c2),(270,p 0x426b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step50895 : Forces 17 181 13 [1,3,0,0,0,11,10,8,12,9,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step50896 : Forces 17 181 13 [1,3,0,0,0,11,10,8,0,9,12,6,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50897 : Forces 17 181 13 [1,3,0,0,0,11,10,8,0,9,0,6,12,0,5,2] [] Required := by
  refine collision 6 8 11 13 18 ?_
  decide +kernel

theorem step70250 : Forces 17 181 14 [1,3,0,0,0,11,10,8,0,9,0,6,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step70251 : Forces 17 181 14 [1,3,13,0,0,11,10,8,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step70252 : Forces 17 181 14 [1,3,0,13,0,11,10,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 9998 [(526,p 0x2141ac426ad464c4a05a4e292622414834618830c2),(88,p 0x2141ac3662d464b4a0524e25262239482c518828c2),(307,p 0x109cd619316a2a525025271e294824418820c2),(110,p 0xe9ad619316a2a525025271a294824418820c2),(65,p 0x74d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step70253 : Forces 17 181 14 [1,3,0,0,13,11,10,8,0,9,0,6,0,12,5,2] [] Required := by
  refine priced 9997 [(196,p 0x2141ac4272d464c4a05a4e29261492913c618830c2),(392,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(131,p 0x10a0d61b316a2e5250292712930d2c518828c2),(65,p 0x10a0d61b316a2e5250292712930d24418820c2)] ?_
  decide +kernel

theorem step70254 : Forces 17 181 14 [1,3,0,0,0,11,10,8,13,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step70255 : Forces 17 181 14 [1,3,0,0,0,11,10,8,0,9,13,6,0,12,5,2] [] Required := by
  refine collision 10 12 13 16 19 ?_
  decide +kernel

theorem step70256 : Forces 17 181 14 [1,3,0,0,0,11,10,8,0,9,0,6,13,12,5,2] [] Required := by
  refine collision 11 13 13 16 19 ?_
  decide +kernel

theorem step50898 : Forces 17 181 13 [1,3,0,0,0,11,10,8,0,9,0,6,0,12,5,2] [] Required := by
  refine splitGap ?_ step70250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70251⟩, step70252⟩, step70253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70254⟩, True.intro⟩, step70255⟩, True.intro⟩, step70256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27906 : Forces 17 181 12 [1,3,0,0,0,11,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step50891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50892⟩, step50893⟩, step50894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50895⟩, True.intro⟩, step50896⟩, True.intro⟩, step50897⟩, step50898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27907 : Forces 17 181 12 [1,3,0,0,0,0,10,8,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(140,p 0x10c2835874d5a862d2316818b3954cf34518828c2),(140,p 0x10c2835874d5a862d2316816b3954cf34518828c2),(70,p 0x10c2835874d5a862d2316816b3954cf2c518828c2),(140,p 0x86141ac3662d4316916b41544f2c518828c2),(139,p 0x86141ac3662d4316916b41344f2c518828c2),(210,p 0x86141ac3662d4316916b41344b2c518828c2),(350,p 0x4309ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step27908 : Forces 17 181 12 [1,3,0,0,0,0,10,8,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10000 [(132,p 0x10c2835841ab20d51b35281893994d13c718838c2),(45,p 0x10c2835841ab20d51b31281893974d13c618830c2),(132,p 0x10c2835841ab1ad51931281693954cf34618830c2),(44,p 0x10c2835841ab1ad519312816939544f34618830c2),(353,p 0x10c2835839ab1ad5192d2814939344f34518828c2),(45,p 0x85d35ac1ad59729281293912cb24418820c2),(507,p 0x2135ad12948d2c91c318818c2)] ?_
  decide +kernel

theorem step27909 : Forces 17 181 12 [1,3,0,0,0,0,10,8,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x10a0e6907310a0b51b35281893955513c618830c2),(72,p 0x10a0e690730f9ab5192d2814939344f34518828c2),(686,p 0x10a0e690730e9ab5192d2814939344f34518828c2),(72,p 0x10a0e690730e9ab5192d2814939344b24418820c2),(19,p 0x10a0e690730d98b517292814939344b24418820c2),(72,p 0x10a0e690730d98b51729281493933cb24418820c2)] ?_
  decide +kernel

theorem step27910 : Forces 17 181 12 [1,3,0,0,0,0,10,8,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step11208 : Forces 17 181 11 [1,3,0,0,0,0,10,8,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step27902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27903⟩, step27904⟩, step27905⟩, step27906⟩, True.intro⟩, True.intro⟩, step27907⟩, True.intro⟩, step27908⟩, True.intro⟩, step27909⟩, step27910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11209 : Forces 17 181 11 [1,3,0,0,0,0,0,8,10,9,0,6,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x218506b0d98b50c5a462d05553cd2c518828c2)] ?_
  decide +kernel

theorem step11210 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,9,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(217,p 0x218506b0835641aa3662506574d13c618830c2),(144,p 0x218506b0835641aa3662506574513c618830c2),(217,p 0x218506b0835635aa3262505d544f34618830c2),(36,p 0x218506b0735635aa3262505d33cd2c518828c2),(108,p 0x85b35ac2a4a5044f34b24418820c2),(36,p 0x84d6b44a5244f34b24418820c2),(108,p 0x84d6b44a5244f2c924418820c2),(289,p 0x84d6b44a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11211 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,9,0,6,10,0,5,2] [] Required := by
  refine priced 10002 [(71,p 0x2141cd20e621416a366a505d544f34518828c2),(95,p 0x2141cd20e61d356a325a5055544f34518828c2),(642,p 0x2141cd20e61d356a325a5055344f34518828c2),(71,p 0x2141cd20e61d356a325a5055344d2c518828c2),(95,p 0x2141cd20e61b316a2e525055344b24418820c2),(522,p 0x631818c6)] ?_
  decide +kernel

end Pure17L181
