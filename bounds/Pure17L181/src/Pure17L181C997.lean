import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88770 : Forces 17 181 15 [1,3,0,0,0,12,0,8,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88771 : Forces 17 181 15 [1,3,14,0,0,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step110270 : Forces 17 181 16 [1,3,0,14,0,12,0,8,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step110271 : Forces 17 181 16 [1,3,15,14,0,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step139283 : Forces 17 181 17 [1,3,0,14,15,12,0,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step139284 : Forces 17 181 17 [1,3,16,14,15,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step162960 : Forces 17 181 18 [1,3,0,14,15,12,16,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step174139 : Forces 17 181 19 [1,3,17,14,15,12,16,8,0,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step174140 : Forces 17 181 19 [1,3,17,14,15,12,16,8,18,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step174141 : Forces 17 181 19 [1,3,17,14,15,12,16,8,0,9,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step174142 : Forces 17 181 19 [1,3,17,14,15,12,16,8,0,9,0,10,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step162961 : Forces 17 181 18 [1,3,17,14,15,12,16,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174140⟩, True.intro⟩, step174141⟩, True.intro⟩, step174142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162962 : Forces 17 181 18 [1,3,0,14,15,12,16,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step162963 : Forces 17 181 18 [1,3,0,14,15,12,16,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162964 : Forces 17 181 18 [1,3,0,14,15,12,16,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step139285 : Forces 17 181 17 [1,3,0,14,15,12,16,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162962⟩, True.intro⟩, step162963⟩, True.intro⟩, step162964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139286 : Forces 17 181 17 [1,3,0,14,15,12,0,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad054939841ca2c518828c2)] ?_
  decide +kernel

theorem step139287 : Forces 17 181 17 [1,3,0,14,15,12,0,8,0,9,16,10,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac735464c4a0b94730839441c834618830c2),(715,p 0x4a521ce70e18c4)] ?_
  decide +kernel

theorem step139288 : Forces 17 181 17 [1,3,0,14,15,12,0,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110272 : Forces 17 181 16 [1,3,0,14,15,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139285⟩, True.intro⟩, step139286⟩, True.intro⟩, step139287⟩, True.intro⟩, step139288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139289 : Forces 17 181 17 [1,3,0,14,0,12,15,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139290 : Forces 17 181 17 [1,3,16,14,0,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x84e6b0c98b51529281a2948),(3333,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step162965 : Forces 17 181 18 [1,3,0,14,16,12,15,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162966 : Forces 17 181 18 [1,3,17,14,16,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step162967 : Forces 17 181 18 [1,3,0,14,16,12,15,8,17,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad02c518828c2)] ?_
  decide +kernel

theorem step162968 : Forces 17 181 18 [1,3,0,14,16,12,15,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step162969 : Forces 17 181 18 [1,3,0,14,16,12,15,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139291 : Forces 17 181 17 [1,3,0,14,16,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162967⟩, True.intro⟩, step162968⟩, True.intro⟩, step162969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139292 : Forces 17 181 17 [1,3,0,14,0,12,15,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d682231482c518828c2)] ?_
  decide +kernel

theorem step139293 : Forces 17 181 17 [1,3,0,14,0,12,15,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step139294 : Forces 17 181 17 [1,3,0,14,0,12,15,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step110273 : Forces 17 181 16 [1,3,0,14,0,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139290⟩, True.intro⟩, step139291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139292⟩, True.intro⟩, step139293⟩, True.intro⟩, step139294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110274 : Forces 17 181 16 [1,3,0,14,0,12,0,8,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(227,p 0x2141ac4272d4316918b41728e626414834618830c2),(455,p 0x2141ac3662d4316916b41524e62231482c518828c2),(454,p 0x109cd619316a16b49320e61a314824418820c2),(455,p 0x2d6b0e738529418c6),(227,p 0xb5ac294a)] ?_
  decide +kernel

theorem step110275 : Forces 17 181 16 [1,3,0,14,0,12,0,8,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10002 [(678,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(85,p 0x84e6b0a94941120e61a294824418820c2),(254,p 0x12948739c294a1c318818c2),(593,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step110276 : Forces 17 181 16 [1,3,0,14,0,12,0,8,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step88772 : Forces 17 181 15 [1,3,0,14,0,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110271⟩, True.intro⟩, step110272⟩, True.intro⟩, step110273⟩, True.intro⟩, step110274⟩, True.intro⟩, step110275⟩, True.intro⟩, step110276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110277 : Forces 17 181 16 [1,3,0,0,14,12,0,8,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step110278 : Forces 17 181 16 [1,3,15,0,14,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step139295 : Forces 17 181 17 [1,3,0,15,14,12,0,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step139296 : Forces 17 181 17 [1,3,16,15,14,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step162970 : Forces 17 181 18 [1,3,0,15,14,12,16,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step162971 : Forces 17 181 18 [1,3,17,15,14,12,16,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 36 ?_
  decide +kernel

theorem step162972 : Forces 17 181 18 [1,3,0,15,14,12,16,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162973 : Forces 17 181 18 [1,3,0,15,14,12,16,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step162974 : Forces 17 181 18 [1,3,0,15,14,12,16,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step139297 : Forces 17 181 17 [1,3,0,15,14,12,16,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162972⟩, True.intro⟩, step162973⟩, True.intro⟩, step162974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139298 : Forces 17 181 17 [1,3,0,15,14,12,0,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad054939841ca2c518828c2)] ?_
  decide +kernel

theorem step139299 : Forces 17 181 17 [1,3,0,15,14,12,0,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step139300 : Forces 17 181 17 [1,3,0,15,14,12,0,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110279 : Forces 17 181 16 [1,3,0,15,14,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139297⟩, True.intro⟩, step139298⟩, True.intro⟩, step139299⟩, True.intro⟩, step139300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139301 : Forces 17 181 17 [1,3,0,0,14,12,15,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step162975 : Forces 17 181 18 [1,3,16,0,14,12,15,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step162976 : Forces 17 181 18 [1,3,16,17,14,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d45ca4a0524e),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step162977 : Forces 17 181 18 [1,3,16,0,14,12,15,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162978 : Forces 17 181 18 [1,3,16,0,14,12,15,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step162979 : Forces 17 181 18 [1,3,16,0,14,12,15,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step139302 : Forces 17 181 17 [1,3,16,0,14,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162977⟩, True.intro⟩, step162978⟩, True.intro⟩, step162979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162980 : Forces 17 181 18 [1,3,0,16,14,12,15,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step174143 : Forces 17 181 19 [1,3,17,16,14,12,15,8,0,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step174144 : Forces 17 181 19 [1,3,17,16,14,12,15,8,18,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step174145 : Forces 17 181 19 [1,3,17,16,14,12,15,8,0,9,18,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step174146 : Forces 17 181 19 [1,3,17,16,14,12,15,8,0,9,0,10,18,6,5,2] [] Required := by
  refine collision 4 7 11 16 41 ?_
  decide +kernel

theorem step162981 : Forces 17 181 18 [1,3,17,16,14,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174144⟩, True.intro⟩, step174145⟩, True.intro⟩, step174146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162982 : Forces 17 181 18 [1,3,0,16,14,12,15,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162983 : Forces 17 181 18 [1,3,0,16,14,12,15,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step162984 : Forces 17 181 18 [1,3,0,16,14,12,15,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139303 : Forces 17 181 17 [1,3,0,16,14,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162982⟩, True.intro⟩, step162983⟩, True.intro⟩, step162984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139304 : Forces 17 181 17 [1,3,0,0,14,12,15,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step139305 : Forces 17 181 17 [1,3,0,0,14,12,15,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step139306 : Forces 17 181 17 [1,3,0,0,14,12,15,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step110280 : Forces 17 181 16 [1,3,0,0,14,12,15,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139302⟩, step139303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139304⟩, True.intro⟩, step139305⟩, True.intro⟩, step139306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110281 : Forces 17 181 16 [1,3,0,0,14,12,0,8,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(370,p 0x2141ac426ad4316918b41728e612728f34618830c2),(186,p 0x2141ac3a62d4316916b41524e610728d2c518828c2),(370,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(185,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step110282 : Forces 17 181 16 [1,3,0,0,14,12,0,8,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step110283 : Forces 17 181 16 [1,3,0,0,14,12,0,8,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88773 : Forces 17 181 15 [1,3,0,0,14,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110278⟩, step110279⟩, True.intro⟩, True.intro⟩, step110280⟩, True.intro⟩, step110281⟩, True.intro⟩, step110282⟩, True.intro⟩, step110283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110284 : Forces 17 181 16 [1,3,0,0,0,12,14,8,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step110285 : Forces 17 181 16 [1,3,15,0,0,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step139307 : Forces 17 181 17 [1,3,0,15,0,12,14,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139308 : Forces 17 181 17 [1,3,16,15,0,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 34 ?_
  decide +kernel

theorem step162985 : Forces 17 181 18 [1,3,0,15,16,12,14,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step174147 : Forces 17 181 19 [1,3,17,15,16,12,14,8,0,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step174148 : Forces 17 181 19 [1,3,17,15,16,12,14,8,18,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step174149 : Forces 17 181 19 [1,3,17,15,16,12,14,8,0,9,18,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step174150 : Forces 17 181 19 [1,3,17,15,16,12,14,8,0,9,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162986 : Forces 17 181 18 [1,3,17,15,16,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174148⟩, True.intro⟩, step174149⟩, True.intro⟩, step174150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162987 : Forces 17 181 18 [1,3,0,15,16,12,14,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step162988 : Forces 17 181 18 [1,3,0,15,16,12,14,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step162989 : Forces 17 181 18 [1,3,0,15,16,12,14,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step139309 : Forces 17 181 17 [1,3,0,15,16,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162987⟩, True.intro⟩, step162988⟩, True.intro⟩, step162989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139310 : Forces 17 181 17 [1,3,0,15,0,12,14,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d682231482c518828c2)] ?_
  decide +kernel

theorem step139311 : Forces 17 181 17 [1,3,0,15,0,12,14,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step139312 : Forces 17 181 17 [1,3,0,15,0,12,14,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step110286 : Forces 17 181 16 [1,3,0,15,0,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139308⟩, True.intro⟩, step139309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139310⟩, True.intro⟩, step139311⟩, True.intro⟩, step139312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139313 : Forces 17 181 17 [1,3,0,0,15,12,14,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step162990 : Forces 17 181 18 [1,3,16,0,15,12,14,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step162991 : Forces 17 181 18 [1,3,16,17,15,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d45ca4a0524e),(2,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step162992 : Forces 17 181 18 [1,3,16,0,15,12,14,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step162993 : Forces 17 181 18 [1,3,16,0,15,12,14,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162994 : Forces 17 181 18 [1,3,16,0,15,12,14,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step139314 : Forces 17 181 17 [1,3,16,0,15,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162992⟩, True.intro⟩, step162993⟩, True.intro⟩, step162994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162995 : Forces 17 181 18 [1,3,0,16,15,12,14,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step174151 : Forces 17 181 19 [1,3,17,16,15,12,14,8,0,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step174152 : Forces 17 181 19 [1,3,17,16,15,12,14,8,18,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step174153 : Forces 17 181 19 [1,3,17,16,15,12,14,8,0,9,18,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step174154 : Forces 17 181 19 [1,3,17,16,15,12,14,8,0,9,0,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step162996 : Forces 17 181 18 [1,3,17,16,15,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174152⟩, True.intro⟩, step174153⟩, True.intro⟩, step174154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162997 : Forces 17 181 18 [1,3,0,16,15,12,14,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step162998 : Forces 17 181 18 [1,3,0,16,15,12,14,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step162999 : Forces 17 181 18 [1,3,0,16,15,12,14,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step139315 : Forces 17 181 17 [1,3,0,16,15,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step162995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162997⟩, True.intro⟩, step162998⟩, True.intro⟩, step162999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139316 : Forces 17 181 17 [1,3,0,0,15,12,14,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step139317 : Forces 17 181 17 [1,3,0,0,15,12,14,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step139318 : Forces 17 181 17 [1,3,0,0,15,12,14,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step110287 : Forces 17 181 16 [1,3,0,0,15,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139314⟩, step139315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139316⟩, True.intro⟩, step139317⟩, True.intro⟩, step139318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110288 : Forces 17 181 16 [1,3,0,0,0,12,14,8,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad044d2c518828c2)] ?_
  decide +kernel

theorem step110289 : Forces 17 181 16 [1,3,0,0,0,12,14,8,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step110290 : Forces 17 181 16 [1,3,0,0,0,12,14,8,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step88774 : Forces 17 181 15 [1,3,0,0,0,12,14,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110285⟩, step110286⟩, step110287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110288⟩, True.intro⟩, step110289⟩, True.intro⟩, step110290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88775 : Forces 17 181 15 [1,3,0,0,0,12,0,8,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(526,p 0x42835874c5a862d231682a49cc44d2c518828c2),(527,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(526,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step88776 : Forces 17 181 15 [1,3,0,0,0,12,0,8,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51931282e51cc45134618830c2),(1,p 0x1ad69525282239cc2c91c318818c2),(1,p 0x94a439ce2c91c318818c2),(3,p 0x12948739c59218c6)] ?_
  decide +kernel

theorem step88777 : Forces 17 181 15 [1,3,0,0,0,12,0,8,0,9,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71475 : Forces 17 181 14 [1,3,0,0,0,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88771⟩, step88772⟩, step88773⟩, True.intro⟩, step88774⟩, True.intro⟩, step88775⟩, True.intro⟩, step88776⟩, True.intro⟩, step88777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52914 : Forces 17 181 13 [1,3,0,0,0,12,0,8,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71475
  decide +kernel

theorem step88778 : Forces 17 181 15 [1,3,0,0,0,0,12,8,0,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step88779 : Forces 17 181 15 [1,3,14,0,0,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step110291 : Forces 17 181 16 [1,3,0,14,0,0,12,8,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step110292 : Forces 17 181 16 [1,3,15,14,0,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step110293 : Forces 17 181 16 [1,3,0,14,15,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x2141ac4272d464c4a05a4e548314418834618830c2),(488,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(244,p 0x2141ac3662d45cb4a0524e44831431882c518828c2),(487,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step139319 : Forces 17 181 17 [1,3,0,14,0,15,12,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139320 : Forces 17 181 17 [1,3,16,14,0,15,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step139321 : Forces 17 181 17 [1,3,0,14,16,15,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c96940a49c4a4c2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step139322 : Forces 17 181 17 [1,3,0,14,0,15,12,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d682231482c518828c2)] ?_
  decide +kernel

theorem step139323 : Forces 17 181 17 [1,3,0,14,0,15,12,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step139324 : Forces 17 181 17 [1,3,0,14,0,15,12,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step110294 : Forces 17 181 16 [1,3,0,14,0,15,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139320⟩, True.intro⟩, step139321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139322⟩, True.intro⟩, step139323⟩, True.intro⟩, step139324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110295 : Forces 17 181 16 [1,3,0,14,0,0,12,8,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(889,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(222,p 0x8506b0d98b50b5a489e294824418820c2),(222,p 0x2d6b1a294a1c318818c2),(667,p 0xb5ac318c)] ?_
  decide +kernel

theorem step110296 : Forces 17 181 16 [1,3,0,14,0,0,12,8,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc96940a49c9a231482c518828c2),(1,p 0x34529418c6)] ?_
  decide +kernel

theorem step110297 : Forces 17 181 16 [1,3,0,14,0,0,12,8,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step88780 : Forces 17 181 15 [1,3,0,14,0,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110292⟩, True.intro⟩, step110293⟩, step110294⟩, True.intro⟩, True.intro⟩, step110295⟩, True.intro⟩, step110296⟩, True.intro⟩, step110297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110298 : Forces 17 181 16 [1,3,0,0,14,0,12,8,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step110299 : Forces 17 181 16 [1,3,15,0,14,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step110300 : Forces 17 181 16 [1,3,0,15,14,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x2141ac4272d464c4a05a4e548314418834618830c2),(488,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(244,p 0x2141ac3662d45cb4a0524e44831431882c518828c2),(487,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step139325 : Forces 17 181 17 [1,3,0,0,14,15,12,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step139326 : Forces 17 181 17 [1,3,16,0,14,15,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step139327 : Forces 17 181 17 [1,3,0,16,14,15,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c96940a49c4a4c2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step139328 : Forces 17 181 17 [1,3,0,0,14,15,12,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step139329 : Forces 17 181 17 [1,3,0,0,14,15,12,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step139330 : Forces 17 181 17 [1,3,0,0,14,15,12,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step110301 : Forces 17 181 16 [1,3,0,0,14,15,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139326⟩, step139327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139328⟩, True.intro⟩, step139329⟩, True.intro⟩, step139330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110302 : Forces 17 181 16 [1,3,0,0,14,0,12,8,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a18b48b5a0990628f2c518828c2),(1,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(2,p 0x16b58631818c6)] ?_
  decide +kernel

theorem step110303 : Forces 17 181 16 [1,3,0,0,14,0,12,8,0,9,15,10,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc96940a49c990628d2c518828c2),(1,p 0x18c61218c6)] ?_
  decide +kernel

theorem step110304 : Forces 17 181 16 [1,3,0,0,14,0,12,8,0,9,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49ca92628f34618830c2),(4,p 0x84d5a8c96940b49ca90628f34618830c2),(12,p 0x74d5a8c96940a49c990628f34518828c2),(8,p 0x64c5a8b94940949c88e628b24418820c2),(4,p 0xc96b50a4a478c62891c318818c2),(2,p 0x5ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step88781 : Forces 17 181 15 [1,3,0,0,14,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110299⟩, step110300⟩, True.intro⟩, step110301⟩, True.intro⟩, True.intro⟩, step110302⟩, True.intro⟩, step110303⟩, True.intro⟩, step110304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110305 : Forces 17 181 16 [1,3,0,0,0,14,12,8,0,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step110306 : Forces 17 181 16 [1,3,15,0,0,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step139331 : Forces 17 181 17 [1,3,0,15,0,14,12,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139332 : Forces 17 181 17 [1,3,16,15,0,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step163000 : Forces 17 181 18 [1,3,0,15,16,14,12,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step163001 : Forces 17 181 18 [1,3,17,15,16,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step163002 : Forces 17 181 18 [1,3,0,15,16,14,12,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step163003 : Forces 17 181 18 [1,3,0,15,16,14,12,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step163004 : Forces 17 181 18 [1,3,0,15,16,14,12,8,0,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step139333 : Forces 17 181 17 [1,3,0,15,16,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163002⟩, True.intro⟩, step163003⟩, True.intro⟩, step163004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139334 : Forces 17 181 17 [1,3,0,15,0,14,12,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d22d682231482c518828c2)] ?_
  decide +kernel

theorem step139335 : Forces 17 181 17 [1,3,0,15,0,14,12,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step139336 : Forces 17 181 17 [1,3,0,15,0,14,12,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step110307 : Forces 17 181 16 [1,3,0,15,0,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139332⟩, True.intro⟩, step139333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139334⟩, True.intro⟩, step139335⟩, True.intro⟩, step139336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139337 : Forces 17 181 17 [1,3,0,0,15,14,12,8,0,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step139338 : Forces 17 181 17 [1,3,16,0,15,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step163005 : Forces 17 181 18 [1,3,0,16,15,14,12,8,0,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step163006 : Forces 17 181 18 [1,3,17,16,15,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step163007 : Forces 17 181 18 [1,3,0,16,15,14,12,8,17,9,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step163008 : Forces 17 181 18 [1,3,0,16,15,14,12,8,0,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step163009 : Forces 17 181 18 [1,3,0,16,15,14,12,8,0,9,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab519312816938a4984a4a34618830c2),(4,p 0x84d5a8c96940b49c524c34618830c2),(12,p 0x74d5a8c96940a49c4a4c34518828c2),(8,p 0x3262d45ca4a04a4e24418820c2),(4,p 0x64b5a852521c318818c2),(2,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step139339 : Forces 17 181 17 [1,3,0,16,15,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163007⟩, True.intro⟩, step163008⟩, True.intro⟩, step163009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139340 : Forces 17 181 17 [1,3,0,0,15,14,12,8,16,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d4316916b40d2c518828c2)] ?_
  decide +kernel

theorem step139341 : Forces 17 181 17 [1,3,0,0,15,14,12,8,0,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step139342 : Forces 17 181 17 [1,3,0,0,15,14,12,8,0,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step110308 : Forces 17 181 16 [1,3,0,0,15,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139338⟩, step139339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139340⟩, True.intro⟩, step139341⟩, True.intro⟩, step139342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110309 : Forces 17 181 16 [1,3,0,0,0,14,12,8,15,9,0,10,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b50c5a45ad044d2c518828c2)] ?_
  decide +kernel

theorem step110310 : Forces 17 181 16 [1,3,0,0,0,14,12,8,0,9,15,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step110311 : Forces 17 181 16 [1,3,0,0,0,14,12,8,0,9,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step88782 : Forces 17 181 15 [1,3,0,0,0,14,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110306⟩, step110307⟩, step110308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110309⟩, True.intro⟩, step110310⟩, True.intro⟩, step110311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88783 : Forces 17 181 15 [1,3,0,0,0,0,12,8,14,9,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(155,p 0x42835884e5a862d2316816b3954cf2c518828c2),(388,p 0x2141ac3662d4316916b41344f2c518828c2),(542,p 0x10a0d619316a16b4913cb24418820c2),(1861,p 0x2d6b1a59218c6),(232,p 0x1a294a)] ?_
  decide +kernel

theorem step88784 : Forces 17 181 15 [1,3,0,0,0,0,12,8,0,9,14,10,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d51931281893954d134618830c2),(858,p 0x35ad12948d2c91c318818c2),(571,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step88785 : Forces 17 181 15 [1,3,0,0,0,0,12,8,0,9,0,10,14,6,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step71476 : Forces 17 181 14 [1,3,0,0,0,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step88778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88779⟩, step88780⟩, step88781⟩, step88782⟩, True.intro⟩, True.intro⟩, step88783⟩, True.intro⟩, step88784⟩, True.intro⟩, step88785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52915 : Forces 17 181 13 [1,3,0,0,0,0,12,8,0,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71476
  decide +kernel

theorem step52916 : Forces 17 181 13 [1,3,0,0,0,0,0,8,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 147 [(5,p 0x8506b109ab50c5a462d05d54cf34618830c2),(1,p 0x8506b0d98b50c5a45ad055544f2c518828c2),(6,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(1,p 0x8506b0c98b50c5a45ad05533cd2c518828c2),(1,p 0x42835864c5a85ad255134d24418820c2),(3,p 0x35ad325ad444f3491c318818c2)] ?_
  decide +kernel

theorem step52917 : Forces 17 181 13 [1,3,0,0,0,0,0,8,0,9,12,10,0,6,5,2] [] Required := by
  refine priced 10005 [(412,p 0x8506b0835641aa3262505d545134618830c2),(207,p 0x8506b0835639aa3262505d344f2c518828c2),(206,p 0xd6b44a5244d2c91c318818c2),(309,p 0xd6b44a523cd2c91c318818c2),(1650,p 0x94a479a59218c6)] ?_
  decide +kernel

theorem step52918 : Forces 17 181 13 [1,3,0,0,0,0,0,8,0,9,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11832 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,9,0,0,10,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x861416a3262505d54cf34618830c2),(51,p 0x861356a325a505d544f34618830c2),(100,p 0x85f316a325a505d344f34518828c2),(244,p 0x85d316a325a5055344f34518828c2),(99,p 0x85d316a325a5055344f2c518828c2),(300,p 0x759316a2e52504d13cd24418820c2),(191,p 0x6592d6a2a4a5044f34b24318818c2),(4,p 0x6592d6a2a4a5044f34b1c318818c2),(4,p 0x1964b5a8525244f34b1c318818c2),(144,p 0x1964b5a8525244f3491c318818c2),(78,p 0x64b5ac4a523cd2c91c318818c2),(27,p 0xc96b5894a479a59218c6)] ?_
  decide +kernel

theorem step11833 : Forces 17 181 11 [1,3,0,0,0,0,0,8,0,0,9,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb262505d54cf34618830c2),(4,p 0x2185062cdb25a505d544f34618830c2),(12,p 0x2184e62cdb25a5055344f34518828c2),(8,p 0x216cc62ccae52504d13cb24418820c2),(4,p 0x6d9318b2e525244f3491c318818c2),(2,p 0x1b318c2a4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11834 : Forces 17 181 11 [1,3,10,0,0,0,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

end Pure17L181
