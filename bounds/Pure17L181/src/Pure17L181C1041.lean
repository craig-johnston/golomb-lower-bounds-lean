import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89546 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,8,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step89547 : Forces 17 181 15 [1,3,14,0,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step111782 : Forces 17 181 16 [1,3,0,14,0,9,0,10,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step111783 : Forces 17 181 16 [1,3,15,14,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step141203 : Forces 17 181 17 [1,3,0,14,15,9,0,10,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c834618830c2),(4,p 0x2141ac426ad464b4a0b94730839439c834618830c2),(12,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(8,p 0x109ad619316a2e52504c839839ca24418820c2),(4,p 0x35ad325ad429292239cc1c318818c2),(2,p 0x35ad16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step141204 : Forces 17 181 17 [1,3,16,14,15,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3a6ad464b4a0a92730839439c8),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step164384 : Forces 17 181 18 [1,3,0,14,15,9,16,10,0,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164385 : Forces 17 181 18 [1,3,17,14,15,9,16,10,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step164386 : Forces 17 181 18 [1,3,0,14,15,9,16,10,17,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step164387 : Forces 17 181 18 [1,3,0,14,15,9,16,10,0,8,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step164388 : Forces 17 181 18 [1,3,0,14,15,9,16,10,0,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 40 ?_
  decide +kernel

theorem step141205 : Forces 17 181 17 [1,3,0,14,15,9,16,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164386⟩, True.intro⟩, step164387⟩, True.intro⟩, step164388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141206 : Forces 17 181 17 [1,3,0,14,15,9,0,10,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141207 : Forces 17 181 17 [1,3,0,14,15,9,0,10,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141208 : Forces 17 181 17 [1,3,0,14,15,9,0,10,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111784 : Forces 17 181 16 [1,3,0,14,15,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141205⟩, True.intro⟩, step141206⟩, True.intro⟩, step141207⟩, True.intro⟩, step141208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141209 : Forces 17 181 17 [1,3,0,14,0,9,15,10,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141210 : Forces 17 181 17 [1,3,16,14,0,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 34 ?_
  decide +kernel

theorem step141211 : Forces 17 181 17 [1,3,0,14,16,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step141212 : Forces 17 181 17 [1,3,0,14,0,9,15,10,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141213 : Forces 17 181 17 [1,3,0,14,0,9,15,10,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141214 : Forces 17 181 17 [1,3,0,14,0,9,15,10,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step111785 : Forces 17 181 16 [1,3,0,14,0,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141210⟩, True.intro⟩, step141211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141212⟩, True.intro⟩, step141213⟩, True.intro⟩, step141214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141215 : Forces 17 181 17 [1,3,0,14,0,9,0,10,15,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step141216 : Forces 17 181 17 [1,3,16,14,0,9,0,10,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step141217 : Forces 17 181 17 [1,3,0,14,16,9,0,10,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step141218 : Forces 17 181 17 [1,3,0,14,0,9,16,10,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step164389 : Forces 17 181 18 [1,3,0,14,0,9,0,10,15,8,16,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step164390 : Forces 17 181 18 [1,3,17,14,0,9,0,10,15,8,16,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd61320e61a3148),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step174614 : Forces 17 181 19 [1,3,0,14,17,9,0,10,15,8,16,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8b94730939439c834618830c2),(4,p 0x2141ac20d58d6a8b94730839439c834618830c2),(12,p 0x2141ac1cd58d6a8a92730839439c834518828c2),(8,p 0x426b584c839839ca24418820c2),(4,p 0x35ad2239cc1c318818c2),(2,p 0xd6b439ce1c318818c2)] ?_
  decide +kernel

theorem step174615 : Forces 17 181 19 [1,3,18,14,17,9,0,10,15,8,16,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step174616 : Forces 17 181 19 [1,3,0,14,17,9,18,10,15,8,16,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174617 : Forces 17 181 19 [1,3,0,14,17,9,0,10,15,8,16,12,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164391 : Forces 17 181 18 [1,3,0,14,17,9,0,10,15,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164392 : Forces 17 181 18 [1,3,0,14,0,9,17,10,15,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step164393 : Forces 17 181 18 [1,3,0,14,0,9,0,10,15,8,16,12,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step141219 : Forces 17 181 17 [1,3,0,14,0,9,0,10,15,8,16,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164390⟩, True.intro⟩, step164391⟩, True.intro⟩, step164392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141220 : Forces 17 181 17 [1,3,0,14,0,9,0,10,15,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e626394834618830c2),(4,p 0x426ad4316916b41728e622394834618830c2),(12,p 0x3a6ad4316916b41524e622394834518828c2),(8,p 0x19316a16b49320e61e294824418820c2),(4,p 0x325ad4447398314a1c318818c2),(2,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step111786 : Forces 17 181 16 [1,3,0,14,0,9,0,10,15,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141216⟩, True.intro⟩, step141217⟩, True.intro⟩, step141218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141219⟩, True.intro⟩, step141220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141221 : Forces 17 181 17 [1,3,0,14,0,9,0,10,0,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step141222 : Forces 17 181 17 [1,3,16,14,0,9,0,10,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 9999 [(526,p 0x10a0d6106ac735464c4a0b94731120a40c51862883142),(527,p 0x84d6b0b94941120e61a3148),(526,p 0x12948739c294a)] ?_
  decide +kernel

theorem step141223 : Forces 17 181 17 [1,3,0,14,16,9,0,10,0,8,15,12,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step141224 : Forces 17 181 17 [1,3,0,14,0,9,16,10,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164394 : Forces 17 181 18 [1,3,0,14,0,9,0,10,16,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step164395 : Forces 17 181 18 [1,3,17,14,0,9,0,10,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step164396 : Forces 17 181 18 [1,3,0,14,17,9,0,10,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step164397 : Forces 17 181 18 [1,3,0,14,0,9,17,10,16,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164398 : Forces 17 181 18 [1,3,0,14,0,9,0,10,16,8,15,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step141225 : Forces 17 181 17 [1,3,0,14,0,9,0,10,16,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164395⟩, True.intro⟩, step164396⟩, True.intro⟩, step164397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141226 : Forces 17 181 17 [1,3,0,14,0,9,0,10,0,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step111787 : Forces 17 181 16 [1,3,0,14,0,9,0,10,0,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141222⟩, True.intro⟩, step141223⟩, True.intro⟩, step141224⟩, True.intro⟩, step141225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111788 : Forces 17 181 16 [1,3,0,14,0,9,0,10,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step89548 : Forces 17 181 15 [1,3,0,14,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111783⟩, True.intro⟩, step111784⟩, True.intro⟩, step111785⟩, True.intro⟩, step111786⟩, True.intro⟩, step111787⟩, True.intro⟩, step111788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111789 : Forces 17 181 16 [1,3,0,0,14,9,0,10,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111790 : Forces 17 181 16 [1,3,15,0,14,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step111791 : Forces 17 181 16 [1,3,0,15,14,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(1,p 0x2141ac3a6ad464b4a0a94730839439c834618830c2),(1,p 0x2d6b12948739c18c6)] ?_
  decide +kernel

theorem step141227 : Forces 17 181 17 [1,3,0,0,14,9,15,10,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step164399 : Forces 17 181 18 [1,3,16,0,14,9,15,10,0,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164400 : Forces 17 181 18 [1,3,16,17,14,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d454a4a04a4e),(1666,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step164401 : Forces 17 181 18 [1,3,16,0,14,9,15,10,17,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164402 : Forces 17 181 18 [1,3,16,0,14,9,15,10,0,8,17,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step164403 : Forces 17 181 18 [1,3,16,0,14,9,15,10,0,8,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141228 : Forces 17 181 17 [1,3,16,0,14,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164401⟩, True.intro⟩, step164402⟩, True.intro⟩, step164403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164404 : Forces 17 181 18 [1,3,0,16,14,9,15,10,0,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step174618 : Forces 17 181 19 [1,3,17,16,14,9,15,10,0,8,0,12,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step174619 : Forces 17 181 19 [1,3,17,16,14,9,15,10,18,8,0,12,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 36 ?_
  decide +kernel

theorem step174620 : Forces 17 181 19 [1,3,17,16,14,9,15,10,0,8,18,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 30 ?_
  decide +kernel

theorem step174621 : Forces 17 181 19 [1,3,17,16,14,9,15,10,0,8,0,12,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164405 : Forces 17 181 18 [1,3,17,16,14,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step174618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174619⟩, True.intro⟩, step174620⟩, True.intro⟩, step174621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164406 : Forces 17 181 18 [1,3,0,16,14,9,15,10,17,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step164407 : Forces 17 181 18 [1,3,0,16,14,9,15,10,0,8,17,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step164408 : Forces 17 181 18 [1,3,0,16,14,9,15,10,0,8,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141229 : Forces 17 181 17 [1,3,0,16,14,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164406⟩, True.intro⟩, step164407⟩, True.intro⟩, step164408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141230 : Forces 17 181 17 [1,3,0,0,14,9,15,10,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141231 : Forces 17 181 17 [1,3,0,0,14,9,15,10,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141232 : Forces 17 181 17 [1,3,0,0,14,9,15,10,0,8,0,12,16,6,5,2] [] Required := by
  refine collision 5 8 11 14 34 ?_
  decide +kernel

theorem step111792 : Forces 17 181 16 [1,3,0,0,14,9,15,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141228⟩, step141229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141230⟩, True.intro⟩, step141231⟩, True.intro⟩, step141232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111793 : Forces 17 181 16 [1,3,0,0,14,9,0,10,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111794 : Forces 17 181 16 [1,3,0,0,14,9,0,10,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111795 : Forces 17 181 16 [1,3,0,0,14,9,0,10,0,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89549 : Forces 17 181 15 [1,3,0,0,14,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111790⟩, step111791⟩, True.intro⟩, True.intro⟩, step111792⟩, True.intro⟩, step111793⟩, True.intro⟩, step111794⟩, True.intro⟩, step111795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111796 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step111797 : Forces 17 181 16 [1,3,15,0,0,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step141233 : Forces 17 181 17 [1,3,0,15,0,9,14,10,0,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141234 : Forces 17 181 17 [1,3,16,15,0,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x109cd619316a2e525025271e3148)] ?_
  decide +kernel

theorem step164409 : Forces 17 181 18 [1,3,0,15,16,9,14,10,0,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164410 : Forces 17 181 18 [1,3,17,15,16,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d454a4a04a4e),(1666,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step164411 : Forces 17 181 18 [1,3,0,15,16,9,14,10,17,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164412 : Forces 17 181 18 [1,3,0,15,16,9,14,10,0,8,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164413 : Forces 17 181 18 [1,3,0,15,16,9,14,10,0,8,0,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141235 : Forces 17 181 17 [1,3,0,15,16,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164411⟩, True.intro⟩, step164412⟩, True.intro⟩, step164413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141236 : Forces 17 181 17 [1,3,0,15,0,9,14,10,16,8,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141237 : Forces 17 181 17 [1,3,0,15,0,9,14,10,0,8,16,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step141238 : Forces 17 181 17 [1,3,0,15,0,9,14,10,0,8,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step111798 : Forces 17 181 16 [1,3,0,15,0,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141234⟩, True.intro⟩, step141235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141236⟩, True.intro⟩, step141237⟩, True.intro⟩, step141238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111799 : Forces 17 181 16 [1,3,0,0,15,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step111800 : Forces 17 181 16 [1,3,0,0,0,9,14,10,15,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step111801 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step111802 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,8,0,12,15,6,5,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step89550 : Forces 17 181 15 [1,3,0,0,0,9,14,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111797⟩, step111798⟩, step111799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111800⟩, True.intro⟩, step111801⟩, True.intro⟩, step111802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111803 : Forces 17 181 16 [1,3,0,0,0,9,0,10,14,8,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step111804 : Forces 17 181 16 [1,3,15,0,0,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step141239 : Forces 17 181 17 [1,3,0,15,0,9,0,10,14,8,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step141240 : Forces 17 181 17 [1,3,16,15,0,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x109ad619316a16b49320e61a3148)] ?_
  decide +kernel

theorem step164414 : Forces 17 181 18 [1,3,0,15,16,9,0,10,14,8,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164415 : Forces 17 181 18 [1,3,17,15,16,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 32 ?_
  decide +kernel

theorem step164416 : Forces 17 181 18 [1,3,0,15,16,9,17,10,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x42735864c5a85ad224418820c2)] ?_
  decide +kernel

theorem step164417 : Forces 17 181 18 [1,3,0,15,16,9,0,10,14,8,17,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164418 : Forces 17 181 18 [1,3,0,15,16,9,0,10,14,8,0,12,17,6,5,2] [] Required := by
  refine collision 3 6 11 15 40 ?_
  decide +kernel

theorem step141241 : Forces 17 181 17 [1,3,0,15,16,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164417⟩, True.intro⟩, step164418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141242 : Forces 17 181 17 [1,3,0,15,0,9,16,10,14,8,0,12,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step141243 : Forces 17 181 17 [1,3,0,15,0,9,0,10,14,8,16,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step141244 : Forces 17 181 17 [1,3,0,15,0,9,0,10,14,8,0,12,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111805 : Forces 17 181 16 [1,3,0,15,0,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141240⟩, True.intro⟩, step141241⟩, True.intro⟩, step141242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141243⟩, True.intro⟩, step141244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111806 : Forces 17 181 16 [1,3,0,0,15,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step111807 : Forces 17 181 16 [1,3,0,0,0,9,15,10,14,8,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step141245 : Forces 17 181 17 [1,3,0,0,0,9,0,10,14,8,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa2e51cc4cf34618830c2),(4,p 0x8506b0835635aa2e51cc44f34618830c2),(12,p 0x8506b0735635aa2a49cc44f34518828c2),(8,p 0x2135ac2641cc3cb24418820c2),(4,p 0x35ad2239cc3491c318818c2),(2,p 0xd6b439ce2c91c318818c2)] ?_
  decide +kernel

theorem step141246 : Forces 17 181 17 [1,3,16,0,0,9,0,10,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a1ce7162108)] ?_
  decide +kernel

theorem step164419 : Forces 17 181 18 [1,3,0,16,0,9,0,10,14,8,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step164420 : Forces 17 181 18 [1,3,17,16,0,9,0,10,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step164421 : Forces 17 181 18 [1,3,0,16,17,9,0,10,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8b94730939439c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step164422 : Forces 17 181 18 [1,3,0,16,0,9,17,10,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164423 : Forces 17 181 18 [1,3,0,16,0,9,0,10,14,8,15,12,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step141247 : Forces 17 181 17 [1,3,0,16,0,9,0,10,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step164419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164420⟩, True.intro⟩, step164421⟩, True.intro⟩, step164422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141248 : Forces 17 181 17 [1,3,0,0,16,9,0,10,14,8,15,12,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x42835841ab1cd51728e612728f34618830c2),(172,p 0xd6b488e73091c318818c2),(345,p 0x1218c6)] ?_
  decide +kernel

theorem step141249 : Forces 17 181 17 [1,3,0,0,0,9,16,10,14,8,15,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step141250 : Forces 17 181 17 [1,3,0,0,0,9,0,10,14,8,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step111808 : Forces 17 181 16 [1,3,0,0,0,9,0,10,14,8,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141246⟩, step141247⟩, step141248⟩, True.intro⟩, step141249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111809 : Forces 17 181 16 [1,3,0,0,0,9,0,10,14,8,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d231682e51cc4cf34618830c2),(4,p 0x84d5a862d22d682e51cc44f34618830c2),(12,p 0x74d5a862d22d682a49cc44f34518828c2),(8,p 0x3262d42d692641cc3cb24418820c2),(4,p 0x192d6a2239cc3491c318818c2),(2,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step89551 : Forces 17 181 15 [1,3,0,0,0,9,0,10,14,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111804⟩, step111805⟩, step111806⟩, True.intro⟩, step111807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111808⟩, True.intro⟩, step111809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111810 : Forces 17 181 16 [1,3,0,0,0,9,0,10,0,8,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step111811 : Forces 17 181 16 [1,3,15,0,0,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step141251 : Forces 17 181 17 [1,3,0,15,0,9,0,10,0,8,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step141252 : Forces 17 181 17 [1,3,16,15,0,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step141253 : Forces 17 181 17 [1,3,0,15,16,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0a94730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step141254 : Forces 17 181 17 [1,3,0,15,0,9,16,10,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141255 : Forces 17 181 17 [1,3,0,15,0,9,0,10,16,8,14,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141256 : Forces 17 181 17 [1,3,0,15,0,9,0,10,0,8,14,12,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step111812 : Forces 17 181 16 [1,3,0,15,0,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step141251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141252⟩, True.intro⟩, step141253⟩, True.intro⟩, step141254⟩, True.intro⟩, step141255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111813 : Forces 17 181 16 [1,3,0,0,15,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step111814 : Forces 17 181 16 [1,3,0,0,0,9,15,10,0,8,14,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 34 ?_
  decide +kernel

theorem step111815 : Forces 17 181 16 [1,3,0,0,0,9,0,10,15,8,14,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x8506b0835639aa2e51cc44f34618830c2),(666,p 0x35ad2239cc3491c318818c2)] ?_
  decide +kernel

theorem step111816 : Forces 17 181 16 [1,3,0,0,0,9,0,10,0,8,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step89552 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,8,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111811⟩, step111812⟩, step111813⟩, True.intro⟩, step111814⟩, True.intro⟩, step111815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89553 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,8,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71572 : Forces 17 181 14 [1,3,0,0,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89547⟩, step89548⟩, step89549⟩, True.intro⟩, step89550⟩, True.intro⟩, step89551⟩, True.intro⟩, step89552⟩, True.intro⟩, step89553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53259 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,8,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71572
  decide +kernel

theorem step53260 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,8,0,0,12,6,5,2] [] Required := by
  refine priced 10004 [(159,p 0x430a0b51b31282e51cc4d134618830c2),(274,p 0x4309cb5192d282a51cc44f34618830c2),(173,p 0x42c98b5172d282641cc3cd2c418820c2),(318,p 0x3ac96b51729282641cc3cd24418820c2),(57,p 0x3ac96b51729282241cc34d24418820c2),(145,p 0x32c96b51525282241cc34b1c318818c2),(101,p 0x32b96b51525282241cc34b1c318818c2),(57,p 0x32b96b51525282239cc34b1c318818c2),(145,p 0xcae5ad429292239cc3491c318818c2)] ?_
  decide +kernel

theorem step53261 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4cae51cc4cf34618830c2),(4,p 0x10c309ab50c5a4bae51cc44f34618830c2),(12,p 0x10c2e9ab50c5a4baa49cc44f34518828c2),(8,p 0x10b6c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6d964b5a88a239cc3491c318818c2),(2,p 0x6d92d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53262 : Forces 17 181 13 [1,3,12,0,0,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad644739c2108)] ?_
  decide +kernel

theorem step53263 : Forces 17 181 13 [1,3,0,12,0,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(833,p 0x85d64c5a85ad255320e61e314824418820c2),(834,p 0x85d64c5a85ad25511ce61e314824418820c2),(1666,p 0x325ad644739c294a)] ?_
  decide +kernel

theorem step89554 : Forces 17 181 15 [1,3,0,0,12,9,0,0,10,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d265728e612728f34618830c2),(4,p 0x86184d5a862d25d728e610728f34618830c2),(12,p 0x86174d5a862d25d524e610728f34518828c2),(8,p 0x85b64c5a85ad255320e60e728b24418820c2),(4,p 0x1b6592d6a2288e73091c318818c2),(2,p 0x1b64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89555 : Forces 17 181 15 [1,3,14,0,12,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89556 : Forces 17 181 15 [1,3,0,14,12,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 99 [(1,p 0x430c282d4396932b96730a39441c83c718838c2),(2,p 0x430c272d4316932b94730939441c834618830c2),(4,p 0x430ba6ad431692ea94730839439c834618830c2),(1,p 0x216d9316a16b49544739839ca24418820c2),(2,p 0x7595cb5a899e39cc1c318818c2)] ?_
  decide +kernel

theorem step111817 : Forces 17 181 16 [1,3,0,0,12,9,14,0,10,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111818 : Forces 17 181 16 [1,3,15,0,12,9,14,0,10,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step111819 : Forces 17 181 16 [1,3,0,15,12,9,14,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(139,p 0x21861416a1cb4992d0716830a4144a083c718838c2),(555,p 0x10c2f9ab50c5a4b94838a4184a0a34618830c2),(417,p 0x7595cb5a84a101c318818c2),(278,p 0x325ad6)] ?_
  decide +kernel

theorem step111820 : Forces 17 181 16 [1,3,0,0,12,9,14,15,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(227,p 0x10c30a0b50d5a462d02d6716b31134618830c2),(114,p 0x430ba6ad4316916b40f34518828c2),(341,p 0x430b662d4316916b40f34518828c2),(909,p 0xeb2b96b50b1c318818c2)] ?_
  decide +kernel

theorem step111821 : Forces 17 181 16 [1,3,0,0,12,9,14,0,10,8,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step141257 : Forces 17 181 17 [1,3,0,0,12,9,14,0,10,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141258 : Forces 17 181 17 [1,3,16,0,12,9,14,0,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step164424 : Forces 17 181 18 [1,3,0,16,12,9,14,0,10,8,0,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164425 : Forces 17 181 18 [1,3,17,16,12,9,14,0,10,8,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164426 : Forces 17 181 18 [1,3,0,16,12,9,14,17,10,8,0,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step164427 : Forces 17 181 18 [1,3,0,16,12,9,14,0,10,8,17,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step164428 : Forces 17 181 18 [1,3,0,16,12,9,14,0,10,8,0,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step141259 : Forces 17 181 17 [1,3,0,16,12,9,14,0,10,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step164424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164426⟩, True.intro⟩, True.intro⟩, step164427⟩, True.intro⟩, step164428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141260 : Forces 17 181 17 [1,3,0,0,12,9,14,16,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42835884e5a862d2316816b39134618830c2),(392,p 0x2141ac3662d4316916b40f2c518828c2),(392,p 0xe6b4b96b5091c318818c2),(197,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step141261 : Forces 17 181 17 [1,3,0,0,12,9,14,0,10,8,16,15,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(513,p 0x35ad10840b1c318818c2),(256,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step141262 : Forces 17 181 17 [1,3,0,0,12,9,14,0,10,8,0,15,16,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step111822 : Forces 17 181 16 [1,3,0,0,12,9,14,0,10,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141258⟩, step141259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141260⟩, True.intro⟩, True.intro⟩, step141261⟩, True.intro⟩, step141262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111823 : Forces 17 181 16 [1,3,0,0,12,9,14,0,10,8,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89557 : Forces 17 181 15 [1,3,0,0,12,9,14,0,10,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111818⟩, step111819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111820⟩, True.intro⟩, True.intro⟩, step111821⟩, step111822⟩, step111823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111824 : Forces 17 181 16 [1,3,0,0,12,9,0,14,10,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad4316918b41728e612728f34618830c2),(4,p 0x430c26ad4316916b41728e610728f34618830c2),(12,p 0x430ba6ad4316916b41524e610728f34518828c2),(8,p 0x216d9316a16b49320e60e728b24418820c2),(4,p 0x6d964b5a888e73091c318818c2),(2,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111825 : Forces 17 181 16 [1,3,15,0,12,9,0,14,10,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step111826 : Forces 17 181 16 [1,3,0,15,12,9,0,14,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x21861396a18b48c5a0b94730939441c834618830c2),(371,p 0x2185d356a18b48b5a0a94730839439c834618830c2),(370,p 0x1d6572d6a1e39cc1c318818c2)] ?_
  decide +kernel

theorem step111827 : Forces 17 181 16 [1,3,0,0,12,9,15,14,10,8,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step111828 : Forces 17 181 16 [1,3,0,0,12,9,0,14,10,8,15,0,0,6,5,2] [] Required := by
  refine priced 10002 [(591,p 0x2185062c7314318918c41728e612729134618830c2),(168,p 0x42d98c59120e60e728d24418820c2),(85,p 0x84c63088e730b1c318818c2),(548,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step141263 : Forces 17 181 17 [1,3,0,0,12,9,0,14,10,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141264 : Forces 17 181 17 [1,3,16,0,12,9,0,14,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step141265 : Forces 17 181 17 [1,3,0,16,12,9,0,14,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step141266 : Forces 17 181 17 [1,3,0,0,12,9,16,14,10,8,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42835884e5a862d2316816b39134618830c2),(392,p 0x2141ac3662d4316916b40f2c518828c2),(392,p 0xe6b4b96b5091c318818c2),(197,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step141267 : Forces 17 181 17 [1,3,0,0,12,9,0,14,10,8,16,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step141268 : Forces 17 181 17 [1,3,0,0,12,9,0,14,10,8,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d4316918b41728e612728f34618830c2),(51,p 0x426ad4316916b41728e610728f34618830c2),(100,p 0x3e62d4316916b41724e610728f34518828c2),(244,p 0x3a62d4316916b41524e610728f34518828c2),(99,p 0x3a62d4316916b41524e610728f2c518828c2),(300,p 0x19316a16b49320e60e728d24418820c2),(191,p 0x64b5a888e730b24318818c2),(8,p 0x64b5a888e730b1c318818c2),(144,p 0x64b5a888e73091c318818c2),(78,p 0x2d6b0e73891c318818c2),(27,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step111829 : Forces 17 181 16 [1,3,0,0,12,9,0,14,10,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141264⟩, step141265⟩, True.intro⟩, True.intro⟩, step141266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141267⟩, True.intro⟩, step141268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111830 : Forces 17 181 16 [1,3,0,0,12,9,0,14,10,8,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89558 : Forces 17 181 15 [1,3,0,0,12,9,0,14,10,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111825⟩, step111826⟩, True.intro⟩, True.intro⟩, step111827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111828⟩, step111829⟩, step111830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89559 : Forces 17 181 15 [1,3,0,0,12,9,0,0,10,8,14,0,0,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x430a0c58e628631265728e612728f34618830c2),(1111,p 0x1d318c2678e730b1c318818c2),(555,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step111831 : Forces 17 181 16 [1,3,0,0,12,9,0,0,10,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111832 : Forces 17 181 16 [1,3,15,0,12,9,0,0,10,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step111833 : Forces 17 181 16 [1,3,0,15,12,9,0,0,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(81,p 0x2141ac4282d4396932b94730a39441c83c718838c2),(163,p 0x2141ac4272d4316932a94730939439c834618830c2),(569,p 0x2141ac3a6ad431692ea94730839439c834618830c2),(325,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step141269 : Forces 17 181 17 [1,3,0,0,12,9,15,0,10,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141270 : Forces 17 181 17 [1,3,16,0,12,9,15,0,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step164429 : Forces 17 181 18 [1,3,0,16,12,9,15,0,10,8,0,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164430 : Forces 17 181 18 [1,3,17,16,12,9,15,0,10,8,0,14,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step164431 : Forces 17 181 18 [1,3,0,16,12,9,15,17,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step164432 : Forces 17 181 18 [1,3,0,16,12,9,15,0,10,8,17,14,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1cd4992d0716830a41442083c718838c2),(769,p 0xd6b442101c318818c2),(513,p 0x4210)] ?_
  decide +kernel

theorem step164433 : Forces 17 181 18 [1,3,0,16,12,9,15,0,10,8,0,14,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step141271 : Forces 17 181 17 [1,3,0,16,12,9,15,0,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164431⟩, True.intro⟩, True.intro⟩, step164432⟩, True.intro⟩, step164433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164434 : Forces 17 181 18 [1,3,0,0,12,9,15,16,10,8,0,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164435 : Forces 17 181 18 [1,3,17,0,12,9,15,16,10,8,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164436 : Forces 17 181 18 [1,3,0,17,12,9,15,16,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step164437 : Forces 17 181 18 [1,3,0,0,12,9,15,16,10,8,17,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 31 ?_
  decide +kernel

theorem step164438 : Forces 17 181 18 [1,3,0,0,12,9,15,16,10,8,0,14,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 31 ?_
  decide +kernel

theorem step141272 : Forces 17 181 17 [1,3,0,0,12,9,15,16,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step164434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164435⟩, step164436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164437⟩, True.intro⟩, step164438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141273 : Forces 17 181 17 [1,3,0,0,12,9,15,0,10,8,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141274 : Forces 17 181 17 [1,3,0,0,12,9,15,0,10,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 7 11 14 36 ?_
  decide +kernel

theorem step111834 : Forces 17 181 16 [1,3,0,0,12,9,15,0,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141270⟩, step141271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141272⟩, True.intro⟩, True.intro⟩, step141273⟩, True.intro⟩, step141274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141275 : Forces 17 181 17 [1,3,0,0,12,9,0,15,10,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141276 : Forces 17 181 17 [1,3,16,0,12,9,0,15,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step141277 : Forces 17 181 17 [1,3,0,16,12,9,0,15,10,8,0,14,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step141278 : Forces 17 181 17 [1,3,0,0,12,9,16,15,10,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step141279 : Forces 17 181 17 [1,3,0,0,12,9,0,15,10,8,16,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835841ab1ad51728e612728f34618830c2),(370,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step141280 : Forces 17 181 17 [1,3,0,0,12,9,0,15,10,8,0,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e612728f34618830c2),(4,p 0x426ad4316916b41728e610728f34618830c2),(12,p 0x3a6ad4316916b41524e610728f34518828c2),(8,p 0x19316a16b49320e60e728b24418820c2),(4,p 0x64b5a888e73091c318818c2),(2,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111835 : Forces 17 181 16 [1,3,0,0,12,9,0,15,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141276⟩, step141277⟩, True.intro⟩, True.intro⟩, step141278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141279⟩, True.intro⟩, step141280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111836 : Forces 17 181 16 [1,3,0,0,12,9,0,0,10,8,15,14,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a86b5265728e612728f34618830c2),(323,p 0xd6b488e73891c318818c2),(645,p 0x111ce71218c6),(645,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step111837 : Forces 17 181 16 [1,3,0,0,12,9,0,0,10,8,0,14,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89560 : Forces 17 181 15 [1,3,0,0,12,9,0,0,10,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111832⟩, step111833⟩, True.intro⟩, True.intro⟩, step111834⟩, step111835⟩, True.intro⟩, True.intro⟩, step111836⟩, True.intro⟩, step111837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89561 : Forces 17 181 15 [1,3,0,0,12,9,0,0,10,8,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a862d25d524e610728f34518828c2),(1,p 0x6572d6a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71573 : Forces 17 181 14 [1,3,0,0,12,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89555⟩, step89556⟩, True.intro⟩, True.intro⟩, step89557⟩, step89558⟩, True.intro⟩, True.intro⟩, step89559⟩, step89560⟩, step89561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53264 : Forces 17 181 13 [1,3,0,0,12,9,0,0,10,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71573
  decide +kernel

theorem step53265 : Forces 17 181 13 [1,3,0,0,0,9,12,0,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(175,p 0x8618505a87ad264c41c5a0c5533c718838c2),(1053,p 0x85d64c5a85ad254941c420c3cd24418820c2),(351,p 0x6d95cb5a842103491c318818c2),(175,p 0x192d6b162108),(351,p 0xc630294a),(176,p 0x6318)] ?_
  decide +kernel

theorem step53266 : Forces 17 181 13 [1,3,0,0,0,9,0,12,10,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(182,p 0x86184e5a862d231682e51cc4cf34618830c2),(182,p 0x86184d5a862d231682e51cc4cf34618830c2),(181,p 0x8616cc5a862d22d682a49cc44d2c518828c2),(546,p 0x42eb262d42d692641cc3cd24418820c2),(182,p 0x6d95cb5a839ce3491c318818c2),(182,p 0xc96b58739c59218c6)] ?_
  decide +kernel

end Pure17L181
