import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90066 : Forces 17 181 15 [1,3,0,0,0,10,0,12,0,8,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90067 : Forces 17 181 15 [1,3,14,0,0,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step113035 : Forces 17 181 16 [1,3,0,14,0,10,0,12,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step113036 : Forces 17 181 16 [1,3,15,14,0,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step113037 : Forces 17 181 16 [1,3,0,14,15,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac4272d464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step143099 : Forces 17 181 17 [1,3,0,14,0,10,15,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143100 : Forces 17 181 17 [1,3,16,14,0,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step165989 : Forces 17 181 18 [1,3,0,14,16,10,15,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step165990 : Forces 17 181 18 [1,3,17,14,16,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x42835884e5a8c98940a49c524c),(667,p 0x2141ac3262d45ca4a04a4e),(2000,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step165991 : Forces 17 181 18 [1,3,0,14,16,10,15,12,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step165992 : Forces 17 181 18 [1,3,0,14,16,10,15,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step165993 : Forces 17 181 18 [1,3,0,14,16,10,15,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143101 : Forces 17 181 17 [1,3,0,14,16,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165991⟩, True.intro⟩, step165992⟩, True.intro⟩, step165993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165994 : Forces 17 181 18 [1,3,0,14,0,10,15,12,16,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step165995 : Forces 17 181 18 [1,3,17,14,0,10,15,12,16,8,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d691e3148),(2857,p 0xb5ac294a)] ?_
  decide +kernel

theorem step165996 : Forces 17 181 18 [1,3,0,14,17,10,15,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step165997 : Forces 17 181 18 [1,3,0,14,0,10,15,12,16,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step165998 : Forces 17 181 18 [1,3,0,14,0,10,15,12,16,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step143102 : Forces 17 181 17 [1,3,0,14,0,10,15,12,16,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165995⟩, True.intro⟩, step165996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165997⟩, True.intro⟩, step165998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143103 : Forces 17 181 17 [1,3,0,14,0,10,15,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143104 : Forces 17 181 17 [1,3,0,14,0,10,15,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113038 : Forces 17 181 16 [1,3,0,14,0,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143100⟩, True.intro⟩, step143101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143102⟩, True.intro⟩, step143103⟩, True.intro⟩, step143104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143105 : Forces 17 181 17 [1,3,0,14,0,10,0,12,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step143106 : Forces 17 181 17 [1,3,16,14,0,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a16b49120e61e3148),(1666,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step165999 : Forces 17 181 18 [1,3,0,14,16,10,0,12,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step166000 : Forces 17 181 18 [1,3,17,14,16,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step166001 : Forces 17 181 18 [1,3,0,14,16,10,17,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step166002 : Forces 17 181 18 [1,3,0,14,16,10,0,12,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step166003 : Forces 17 181 18 [1,3,0,14,16,10,0,12,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143107 : Forces 17 181 17 [1,3,0,14,16,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step165999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166002⟩, True.intro⟩, step166003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166004 : Forces 17 181 18 [1,3,0,14,0,10,16,12,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166005 : Forces 17 181 18 [1,3,17,14,0,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step166006 : Forces 17 181 18 [1,3,0,14,17,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step166007 : Forces 17 181 18 [1,3,0,14,0,10,16,12,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166008 : Forces 17 181 18 [1,3,0,14,0,10,16,12,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143108 : Forces 17 181 17 [1,3,0,14,0,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166005⟩, True.intro⟩, step166006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166007⟩, True.intro⟩, step166008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143109 : Forces 17 181 17 [1,3,0,14,0,10,0,12,15,8,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51728e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step143110 : Forces 17 181 17 [1,3,0,14,0,10,0,12,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113039 : Forces 17 181 16 [1,3,0,14,0,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143106⟩, True.intro⟩, step143107⟩, True.intro⟩, step143108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143109⟩, True.intro⟩, step143110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113040 : Forces 17 181 16 [1,3,0,14,0,10,0,12,0,8,15,9,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d58f6a8c98941728e622414834618830c2),(277,p 0x84e6b0b94941120e61a294824418820c2),(139,p 0x12948739c294a1c318818c2),(1250,p 0x25290e738529418c6)] ?_
  decide +kernel

theorem step113041 : Forces 17 181 16 [1,3,0,14,0,10,0,12,0,8,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step90068 : Forces 17 181 15 [1,3,0,14,0,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113036⟩, True.intro⟩, step113037⟩, True.intro⟩, step113038⟩, True.intro⟩, step113039⟩, True.intro⟩, step113040⟩, True.intro⟩, step113041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113042 : Forces 17 181 16 [1,3,0,0,14,10,0,12,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step113043 : Forces 17 181 16 [1,3,15,0,14,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step113044 : Forces 17 181 16 [1,3,0,15,14,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac4272d464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step143111 : Forces 17 181 17 [1,3,0,0,14,10,15,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143112 : Forces 17 181 17 [1,3,16,0,14,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x10a0d621416a3262502d2714930949488c41862083102),(3,p 0x42835864c5a8b94940949c68841842082102),(8,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166009 : Forces 17 181 18 [1,3,0,16,14,10,15,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166010 : Forces 17 181 18 [1,3,17,16,14,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166011 : Forces 17 181 18 [1,3,0,16,14,10,15,12,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step166012 : Forces 17 181 18 [1,3,0,16,14,10,15,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step166013 : Forces 17 181 18 [1,3,0,16,14,10,15,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143113 : Forces 17 181 17 [1,3,0,16,14,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166011⟩, True.intro⟩, step166012⟩, True.intro⟩, step166013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143114 : Forces 17 181 17 [1,3,0,0,14,10,15,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step143115 : Forces 17 181 17 [1,3,0,0,14,10,15,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143116 : Forces 17 181 17 [1,3,0,0,14,10,15,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113045 : Forces 17 181 16 [1,3,0,0,14,10,15,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143112⟩, step143113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143114⟩, True.intro⟩, step143115⟩, True.intro⟩, step143116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143117 : Forces 17 181 17 [1,3,0,0,14,10,0,12,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step143118 : Forces 17 181 17 [1,3,16,0,14,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(179,p 0x10a0d621396a18b48c5a0a94730839478c41862083102),(892,p 0x8506b0c98b50b5a4990730739468841842082102),(358,p 0x35ad325ad43c73982108),(1964,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step166014 : Forces 17 181 18 [1,3,0,16,14,10,0,12,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step166015 : Forces 17 181 18 [1,3,17,16,14,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d621396a18b48c5a0a94730839439c8)] ?_
  decide +kernel

theorem step166016 : Forces 17 181 18 [1,3,0,16,14,10,17,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step166017 : Forces 17 181 18 [1,3,0,16,14,10,0,12,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 40 ?_
  decide +kernel

theorem step166018 : Forces 17 181 18 [1,3,0,16,14,10,0,12,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step143119 : Forces 17 181 17 [1,3,0,16,14,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166017⟩, True.intro⟩, step166018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166019 : Forces 17 181 18 [1,3,0,0,14,10,16,12,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step175377 : Forces 17 181 19 [1,3,17,0,14,10,16,12,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step175378 : Forces 17 181 19 [1,3,17,18,14,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 35 ?_
  decide +kernel

theorem step175379 : Forces 17 181 19 [1,3,17,0,14,10,16,12,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step175380 : Forces 17 181 19 [1,3,17,0,14,10,16,12,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step166020 : Forces 17 181 18 [1,3,17,0,14,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175379⟩, True.intro⟩, step175380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175381 : Forces 17 181 19 [1,3,0,17,14,10,16,12,15,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175382 : Forces 17 181 19 [1,3,18,17,14,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 35 ?_
  decide +kernel

theorem step175383 : Forces 17 181 19 [1,3,0,17,14,10,16,12,15,8,18,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step175384 : Forces 17 181 19 [1,3,0,17,14,10,16,12,15,8,0,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166021 : Forces 17 181 18 [1,3,0,17,14,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175383⟩, True.intro⟩, step175384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166022 : Forces 17 181 18 [1,3,0,0,14,10,16,12,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step166023 : Forces 17 181 18 [1,3,0,0,14,10,16,12,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step143120 : Forces 17 181 17 [1,3,0,0,14,10,16,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166020⟩, step166021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166022⟩, True.intro⟩, step166023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143121 : Forces 17 181 17 [1,3,0,0,14,10,0,12,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step143122 : Forces 17 181 17 [1,3,0,0,14,10,0,12,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113046 : Forces 17 181 16 [1,3,0,0,14,10,0,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143118⟩, step143119⟩, True.intro⟩, True.intro⟩, step143120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143121⟩, True.intro⟩, step143122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113047 : Forces 17 181 16 [1,3,0,0,14,10,0,12,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step113048 : Forces 17 181 16 [1,3,0,0,14,10,0,12,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 4 6 11 13 24 ?_
  decide +kernel

theorem step90069 : Forces 17 181 15 [1,3,0,0,14,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113043⟩, step113044⟩, True.intro⟩, True.intro⟩, step113045⟩, True.intro⟩, step113046⟩, True.intro⟩, step113047⟩, True.intro⟩, step113048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113049 : Forces 17 181 16 [1,3,0,0,0,10,14,12,0,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step113050 : Forces 17 181 16 [1,3,15,0,0,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step143123 : Forces 17 181 17 [1,3,0,15,0,10,14,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step143124 : Forces 17 181 17 [1,3,16,15,0,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(294,p 0x8506b0c98b517292814938f18a40a51852882942),(294,p 0x10a0d619316a2e525025271e3148),(883,p 0x84e6b0c98b51525281a2948),(3529,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step143125 : Forces 17 181 17 [1,3,0,15,16,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step143126 : Forces 17 181 17 [1,3,0,15,0,10,14,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143127 : Forces 17 181 17 [1,3,0,15,0,10,14,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143128 : Forces 17 181 17 [1,3,0,15,0,10,14,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step113051 : Forces 17 181 16 [1,3,0,15,0,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143124⟩, True.intro⟩, step143125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143126⟩, True.intro⟩, step143127⟩, True.intro⟩, step143128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143129 : Forces 17 181 17 [1,3,0,0,15,10,14,12,0,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step143130 : Forces 17 181 17 [1,3,16,0,15,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step166024 : Forces 17 181 18 [1,3,0,16,15,10,14,12,0,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step166025 : Forces 17 181 18 [1,3,17,16,15,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step166026 : Forces 17 181 18 [1,3,0,16,15,10,14,12,17,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step166027 : Forces 17 181 18 [1,3,0,16,15,10,14,12,0,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step166028 : Forces 17 181 18 [1,3,0,16,15,10,14,12,0,8,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 39 ?_
  decide +kernel

theorem step143131 : Forces 17 181 17 [1,3,0,16,15,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166026⟩, True.intro⟩, step166027⟩, True.intro⟩, step166028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143132 : Forces 17 181 17 [1,3,0,0,15,10,14,12,16,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step143133 : Forces 17 181 17 [1,3,0,0,15,10,14,12,0,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step143134 : Forces 17 181 17 [1,3,0,0,15,10,14,12,0,8,0,9,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step113052 : Forces 17 181 16 [1,3,0,0,15,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143130⟩, step143131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143132⟩, True.intro⟩, step143133⟩, True.intro⟩, step143134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143135 : Forces 17 181 17 [1,3,0,0,0,10,14,12,15,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step143136 : Forces 17 181 17 [1,3,16,0,0,10,14,12,15,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x213dac3262d42d691e68841842082102),(667,p 0x1ad6992d6a1a2108),(1333,p 0x2d6b162108)] ?_
  decide +kernel

theorem step166029 : Forces 17 181 18 [1,3,0,16,0,10,14,12,15,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166030 : Forces 17 181 18 [1,3,17,16,0,10,14,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step166031 : Forces 17 181 18 [1,3,0,16,17,10,14,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step166032 : Forces 17 181 18 [1,3,0,16,0,10,14,12,15,8,17,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step166033 : Forces 17 181 18 [1,3,0,16,0,10,14,12,15,8,0,9,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step143137 : Forces 17 181 17 [1,3,0,16,0,10,14,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166030⟩, True.intro⟩, step166031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166032⟩, True.intro⟩, step166033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143138 : Forces 17 181 17 [1,3,0,0,16,10,14,12,15,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step143139 : Forces 17 181 17 [1,3,0,0,0,10,14,12,15,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step143140 : Forces 17 181 17 [1,3,0,0,0,10,14,12,15,8,0,9,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step113053 : Forces 17 181 16 [1,3,0,0,0,10,14,12,15,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143136⟩, step143137⟩, step143138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143139⟩, True.intro⟩, step143140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113054 : Forces 17 181 16 [1,3,0,0,0,10,14,12,0,8,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step113055 : Forces 17 181 16 [1,3,0,0,0,10,14,12,0,8,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step90070 : Forces 17 181 15 [1,3,0,0,0,10,14,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113050⟩, step113051⟩, step113052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113053⟩, True.intro⟩, step113054⟩, True.intro⟩, step113055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113056 : Forces 17 181 16 [1,3,0,0,0,10,0,12,14,8,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step113057 : Forces 17 181 16 [1,3,15,0,0,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step143141 : Forces 17 181 17 [1,3,0,15,0,10,0,12,14,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step143142 : Forces 17 181 17 [1,3,16,15,0,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step143143 : Forces 17 181 17 [1,3,0,15,16,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143144 : Forces 17 181 17 [1,3,0,15,0,10,16,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step143145 : Forces 17 181 17 [1,3,0,15,0,10,0,12,14,8,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51728e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step143146 : Forces 17 181 17 [1,3,0,15,0,10,0,12,14,8,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113058 : Forces 17 181 16 [1,3,0,15,0,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143142⟩, True.intro⟩, step143143⟩, True.intro⟩, step143144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143145⟩, True.intro⟩, step143146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143147 : Forces 17 181 17 [1,3,0,0,15,10,0,12,14,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step143148 : Forces 17 181 17 [1,3,16,0,15,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(179,p 0x10a0d621396a18b48c5a0a94730839478c41862083102),(892,p 0x8506b0c98b50b5a4990730739468841842082102),(358,p 0x35ad325ad43c73982108),(1964,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step166034 : Forces 17 181 18 [1,3,0,16,15,10,0,12,14,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step175385 : Forces 17 181 19 [1,3,17,16,15,10,0,12,14,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c8),(4,p 0x10a0d621356a18b48b5a0b94730839439c8),(12,p 0x10a0d61d356a18b48b5a0a92730839439c8),(8,p 0x426b5864c5a85ad24c839839ca),(4,p 0x1ad6992d6a2239cc),(2,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step175386 : Forces 17 181 19 [1,3,17,16,15,10,18,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step175387 : Forces 17 181 19 [1,3,17,16,15,10,0,12,14,8,18,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step175388 : Forces 17 181 19 [1,3,17,16,15,10,0,12,14,8,0,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166035 : Forces 17 181 18 [1,3,17,16,15,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175387⟩, True.intro⟩, step175388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175389 : Forces 17 181 19 [1,3,0,16,15,10,17,12,14,8,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step175390 : Forces 17 181 19 [1,3,18,16,15,10,17,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step175391 : Forces 17 181 19 [1,3,0,16,15,10,17,12,14,8,18,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step175392 : Forces 17 181 19 [1,3,0,16,15,10,17,12,14,8,0,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step166036 : Forces 17 181 18 [1,3,0,16,15,10,17,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step175389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175391⟩, True.intro⟩, step175392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166037 : Forces 17 181 18 [1,3,0,16,15,10,0,12,14,8,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step166038 : Forces 17 181 18 [1,3,0,16,15,10,0,12,14,8,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step143149 : Forces 17 181 17 [1,3,0,16,15,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166037⟩, True.intro⟩, step166038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143150 : Forces 17 181 17 [1,3,0,0,15,10,16,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step143151 : Forces 17 181 17 [1,3,0,0,15,10,0,12,14,8,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step143152 : Forces 17 181 17 [1,3,0,0,15,10,0,12,14,8,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113059 : Forces 17 181 16 [1,3,0,0,15,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143148⟩, step143149⟩, True.intro⟩, True.intro⟩, step143150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143151⟩, True.intro⟩, step143152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143153 : Forces 17 181 17 [1,3,0,0,0,10,15,12,14,8,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step143154 : Forces 17 181 17 [1,3,16,0,0,10,15,12,14,8,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x213dac3262d42d691e68841842082102),(667,p 0x1ad6992d6a1a2108),(1333,p 0x2d6b162108)] ?_
  decide +kernel

theorem step166039 : Forces 17 181 18 [1,3,0,16,0,10,15,12,14,8,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step166040 : Forces 17 181 18 [1,3,17,16,0,10,15,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step166041 : Forces 17 181 18 [1,3,0,16,17,10,15,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step166042 : Forces 17 181 18 [1,3,0,16,0,10,15,12,14,8,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step166043 : Forces 17 181 18 [1,3,0,16,0,10,15,12,14,8,0,9,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 37 ?_
  decide +kernel

theorem step143155 : Forces 17 181 17 [1,3,0,16,0,10,15,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step166039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166040⟩, True.intro⟩, step166041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166042⟩, True.intro⟩, step166043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143156 : Forces 17 181 17 [1,3,0,0,16,10,15,12,14,8,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step143157 : Forces 17 181 17 [1,3,0,0,0,10,15,12,14,8,16,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step143158 : Forces 17 181 17 [1,3,0,0,0,10,15,12,14,8,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step113060 : Forces 17 181 16 [1,3,0,0,0,10,15,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step143153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143154⟩, step143155⟩, step143156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143157⟩, True.intro⟩, step143158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113061 : Forces 17 181 16 [1,3,0,0,0,10,0,12,14,8,15,9,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x8506b083563daa2e51cc44f34618830c2),(323,p 0x35ad2239cc3491c318818c2),(967,p 0x739c59218c6),(323,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step113062 : Forces 17 181 16 [1,3,0,0,0,10,0,12,14,8,0,9,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step90071 : Forces 17 181 15 [1,3,0,0,0,10,0,12,14,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step113056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113057⟩, step113058⟩, step113059⟩, True.intro⟩, step113060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113061⟩, True.intro⟩, step113062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90072 : Forces 17 181 15 [1,3,0,0,0,10,0,12,0,8,14,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1ed51931282e51cc44f34618830c2),(333,p 0x94a439ce2c91c318818c2),(1000,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step90073 : Forces 17 181 15 [1,3,0,0,0,10,0,12,0,8,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71637 : Forces 17 181 14 [1,3,0,0,0,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step90066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90067⟩, step90068⟩, step90069⟩, True.intro⟩, step90070⟩, True.intro⟩, step90071⟩, True.intro⟩, step90072⟩, True.intro⟩, step90073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53464 : Forces 17 181 13 [1,3,0,0,0,10,0,12,0,8,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71637
  decide +kernel

end Pure17L181
