import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56481 : Forces 17 181 13 [1,6,0,0,0,0,0,9,0,4,0,10,0,8,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step56482 : Forces 17 181 13 [1,6,12,0,0,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 9998 [(588,p 0x8506b0d9ab5192d282a8a268a41852082902),(588,p 0x84f6b0c98b51729282289a58841842082102),(1765,p 0x5ad625291e6962108),(1177,p 0x79a294a)] ?_
  decide +kernel

theorem step56483 : Forces 17 181 13 [1,6,0,12,0,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 9999 [(105,p 0x8506b10a0b51931282eaa641483c618830c2),(70,p 0x8506b109eb51931282eaa641483c618830c2),(106,p 0x8506b109eb51931282eaa2414834618830c2),(70,p 0x8506b0e9ab51931282eaa2414834618830c2),(175,p 0x8506b0d9ab51931282aaa2394834518828c2),(351,p 0x8506b0d98b5192d282a89e31482c518828c2),(702,p 0x3c631818c6)] ?_
  decide +kernel

theorem step56484 : Forces 17 181 13 [1,6,0,0,12,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 10002 [(286,p 0x8506b10a0b51b312832a9462913c618830c2),(571,p 0x8506b0d98b5192d282a890628d34518828c2),(572,p 0x3c631818c6)] ?_
  decide +kernel

theorem step93000 : Forces 17 181 15 [1,6,0,0,0,12,0,9,0,4,0,10,0,8,3,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step117564 : Forces 17 181 16 [1,6,14,0,0,12,0,9,0,4,0,10,0,8,3,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step148772 : Forces 17 181 17 [1,6,14,15,0,12,0,9,0,4,0,10,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b9473131ca40c51862883142),(4,p 0x2141ac426ad464b4a0b9473111ca40c51862883142),(12,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(8,p 0x426b5864c5a8b94941320e61e2948),(4,p 0x6b5a64b5a85252447398314a),(2,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step169960 : Forces 17 181 18 [1,6,14,15,16,12,0,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step169961 : Forces 17 181 18 [1,6,14,15,16,12,17,9,0,4,0,10,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 29 ?_
  decide +kernel

theorem step169962 : Forces 17 181 18 [1,6,14,15,16,12,0,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step169963 : Forces 17 181 18 [1,6,14,15,16,12,0,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 31 ?_
  decide +kernel

theorem step169964 : Forces 17 181 18 [1,6,14,15,16,12,0,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step148773 : Forces 17 181 17 [1,6,14,15,16,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169961⟩, True.intro⟩, step169962⟩, True.intro⟩, step169963⟩, True.intro⟩, step169964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148774 : Forces 17 181 17 [1,6,14,15,0,12,16,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0c98b51729281a2948)] ?_
  decide +kernel

theorem step148775 : Forces 17 181 17 [1,6,14,15,0,12,0,9,16,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step148776 : Forces 17 181 17 [1,6,14,15,0,12,0,9,0,4,16,10,0,8,3,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step148777 : Forces 17 181 17 [1,6,14,15,0,12,0,9,0,4,0,10,16,8,3,2] [] Required := by
  refine collision 2 4 12 16 29 ?_
  decide +kernel

theorem step117565 : Forces 17 181 16 [1,6,14,15,0,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step148772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148773⟩, True.intro⟩, step148774⟩, True.intro⟩, step148775⟩, True.intro⟩, step148776⟩, True.intro⟩, step148777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148778 : Forces 17 181 17 [1,6,14,0,15,12,0,9,0,4,0,10,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step169965 : Forces 17 181 18 [1,6,14,16,15,12,0,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step176574 : Forces 17 181 19 [1,6,14,16,15,12,17,9,0,4,0,10,0,8,3,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176575 : Forces 17 181 19 [1,6,14,16,15,12,17,9,18,4,0,10,0,8,3,2] [] Required := by
  refine collision 3 5 7 10 31 ?_
  decide +kernel

theorem step177627 : Forces 17 181 20 [1,6,14,16,15,12,17,9,0,4,18,10,0,8,3,2] [19] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad519312816938a4984a4a),(4,p 0x2141ac20d58d6a8c96940b49c524c),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c),(8,p 0x426b585ca4a04a4e),(4,p 0xd6b45252),(2,p 0xd6b44a52)] ?_
  decide +kernel

theorem step177628 : Forces 17 181 20 [1,6,14,16,15,12,17,9,19,4,18,10,0,8,3,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step177629 : Forces 17 181 20 [1,6,14,16,15,12,17,9,0,4,18,10,19,8,3,2] [] Required := by
  refine collision 9 12 12 16 32 ?_
  decide +kernel

theorem step176576 : Forces 17 181 19 [1,6,14,16,15,12,17,9,0,4,18,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step177627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176577 : Forces 17 181 19 [1,6,14,16,15,12,17,9,0,4,0,10,18,8,3,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step169966 : Forces 17 181 18 [1,6,14,16,15,12,17,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step176574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176575⟩, True.intro⟩, step176576⟩, True.intro⟩, step176577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169967 : Forces 17 181 18 [1,6,14,16,15,12,0,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step169968 : Forces 17 181 18 [1,6,14,16,15,12,0,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step169969 : Forces 17 181 18 [1,6,14,16,15,12,0,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 2 4 12 16 30 ?_
  decide +kernel

theorem step148779 : Forces 17 181 17 [1,6,14,16,15,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169966⟩, True.intro⟩, step169967⟩, True.intro⟩, step169968⟩, True.intro⟩, step169969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169970 : Forces 17 181 18 [1,6,14,0,15,12,16,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step169971 : Forces 17 181 18 [1,6,14,17,15,12,16,9,0,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 4 5 8 37 ?_
  decide +kernel

theorem step169972 : Forces 17 181 18 [1,6,14,0,15,12,16,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step169973 : Forces 17 181 18 [1,6,14,0,15,12,16,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step169974 : Forces 17 181 18 [1,6,14,0,15,12,16,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step148780 : Forces 17 181 17 [1,6,14,0,15,12,16,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169972⟩, True.intro⟩, step169973⟩, True.intro⟩, step169974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148781 : Forces 17 181 17 [1,6,14,0,15,12,0,9,16,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step148782 : Forces 17 181 17 [1,6,14,0,15,12,0,9,0,4,16,10,0,8,3,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step148783 : Forces 17 181 17 [1,6,14,0,15,12,0,9,0,4,0,10,16,8,3,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step117566 : Forces 17 181 16 [1,6,14,0,15,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step148778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148779⟩, True.intro⟩, True.intro⟩, step148780⟩, True.intro⟩, step148781⟩, True.intro⟩, step148782⟩, True.intro⟩, step148783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148784 : Forces 17 181 17 [1,6,14,0,0,12,15,9,0,4,0,10,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step148785 : Forces 17 181 17 [1,6,14,16,0,12,15,9,0,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step169975 : Forces 17 181 18 [1,6,14,0,16,12,15,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176578 : Forces 17 181 19 [1,6,14,17,16,12,15,9,0,4,0,10,0,8,3,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176579 : Forces 17 181 19 [1,6,14,17,16,12,15,9,18,4,0,10,0,8,3,2] [] Required := by
  refine collision 2 4 7 10 31 ?_
  decide +kernel

theorem step176580 : Forces 17 181 19 [1,6,14,17,16,12,15,9,0,4,18,10,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step176581 : Forces 17 181 19 [1,6,14,17,16,12,15,9,0,4,0,10,18,8,3,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step169976 : Forces 17 181 18 [1,6,14,17,16,12,15,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step176578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176579⟩, True.intro⟩, step176580⟩, True.intro⟩, step176581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169977 : Forces 17 181 18 [1,6,14,0,16,12,15,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step169978 : Forces 17 181 18 [1,6,14,0,16,12,15,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step169979 : Forces 17 181 18 [1,6,14,0,16,12,15,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step148786 : Forces 17 181 17 [1,6,14,0,16,12,15,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169977⟩, True.intro⟩, step169978⟩, True.intro⟩, step169979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148787 : Forces 17 181 17 [1,6,14,0,0,12,15,9,16,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step148788 : Forces 17 181 17 [1,6,14,0,0,12,15,9,0,4,16,10,0,8,3,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step148789 : Forces 17 181 17 [1,6,14,0,0,12,15,9,0,4,0,10,16,8,3,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step117567 : Forces 17 181 16 [1,6,14,0,0,12,15,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step148784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148785⟩, step148786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148787⟩, True.intro⟩, step148788⟩, True.intro⟩, step148789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117568 : Forces 17 181 16 [1,6,14,0,0,12,0,9,15,4,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(769,p 0x2141ac3662d4316916b41520e61e68a41842082102),(385,p 0x10a0d619316a16b49520e61e68a41842082102),(1923,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step117569 : Forces 17 181 16 [1,6,14,0,0,12,0,9,0,4,15,10,0,8,3,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d5906a8c98941728e62288c41862083102),(588,p 0x35ad14948f1ce6162108),(1177,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step117570 : Forces 17 181 16 [1,6,14,0,0,12,0,9,0,4,0,10,15,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step93001 : Forces 17 181 15 [1,6,14,0,0,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step117564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117565⟩, step117566⟩, True.intro⟩, step117567⟩, True.intro⟩, step117568⟩, True.intro⟩, step117569⟩, True.intro⟩, step117570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117571 : Forces 17 181 16 [1,6,0,14,0,12,0,9,0,4,0,10,0,8,3,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step148790 : Forces 17 181 17 [1,6,15,14,0,12,0,9,0,4,0,10,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b9473131ca40c51862883142),(4,p 0x2141ac426ad464b4a0b9473111ca40c51862883142),(12,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(8,p 0x426b5864c5a8b94941320e61e2948),(4,p 0x6b5a64b5a85252447398314a),(2,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step148791 : Forces 17 181 17 [1,6,15,14,16,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac427ad464c4a0b94730839441c8),(714,p 0x10a0d61b316a325a5054839841ca),(477,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step169980 : Forces 17 181 18 [1,6,15,14,0,12,16,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step169981 : Forces 17 181 18 [1,6,15,14,17,12,16,9,0,4,0,10,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step169982 : Forces 17 181 18 [1,6,15,14,0,12,16,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step169983 : Forces 17 181 18 [1,6,15,14,0,12,16,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step169984 : Forces 17 181 18 [1,6,15,14,0,12,16,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 5 7 12 15 28 ?_
  decide +kernel

theorem step148792 : Forces 17 181 17 [1,6,15,14,0,12,16,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169982⟩, True.intro⟩, step169983⟩, True.intro⟩, step169984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148793 : Forces 17 181 17 [1,6,15,14,0,12,0,9,16,4,0,10,0,8,3,2] [] Required := by
  refine collision 2 4 7 10 29 ?_
  decide +kernel

theorem step148794 : Forces 17 181 17 [1,6,15,14,0,12,0,9,0,4,16,10,0,8,3,2] [] Required := by
  refine priced 10001 [(625,p 0x10a0d6106ac835464c4a0b9473111ca40c51862883142),(938,p 0x14948739c294a)] ?_
  decide +kernel

theorem step148795 : Forces 17 181 17 [1,6,15,14,0,12,0,9,0,4,0,10,16,8,3,2] [] Required := by
  refine collision 2 4 12 16 29 ?_
  decide +kernel

theorem step117572 : Forces 17 181 16 [1,6,15,14,0,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step148790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148791⟩, True.intro⟩, step148792⟩, True.intro⟩, step148793⟩, True.intro⟩, step148794⟩, True.intro⟩, step148795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117573 : Forces 17 181 16 [1,6,0,14,15,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 10002 [(270,p 0x2141ac4282d464c4a0b94730a39441c83c618830c2),(271,p 0x2141ac3a6ad464c4a0a94730839439c834618830c2),(270,p 0x2141ac366ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step117574 : Forces 17 181 16 [1,6,0,14,0,12,15,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(341,p 0x2141ac427ad464c4a05a4e292622414834618830c2),(398,p 0x2141ac366ad464c4a0524e292622394834518828c2),(113,p 0x10a0d619316a2e525029271e31482c418820c2),(171,p 0x529418c6)] ?_
  decide +kernel

theorem step117575 : Forces 17 181 16 [1,6,0,14,0,12,0,9,15,4,0,10,0,8,3,2] [] Required := by
  refine priced 10002 [(103,p 0x2141ac4272d4316918b41728e622394834618830c2),(619,p 0x2141ac366ad4316918b41528e622394834518828c2),(103,p 0x2141ac3262d4316916b41520e61e31482c418820c2),(309,p 0x109ad619316a16b49120e61a314824418820c2)] ?_
  decide +kernel

theorem step117576 : Forces 17 181 16 [1,6,0,14,0,12,0,9,0,4,15,10,0,8,3,2] [] Required := by
  refine priced 10001 [(625,p 0x2141ac20d5906a8c98941728e622414834618830c2),(313,p 0x14948739c294a1c318818c2),(625,p 0x29290e738529418c6),(937,p 0x739c18c6)] ?_
  decide +kernel

theorem step117577 : Forces 17 181 16 [1,6,0,14,0,12,0,9,0,4,0,10,15,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step93002 : Forces 17 181 15 [1,6,0,14,0,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step117571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117572⟩, True.intro⟩, step117573⟩, True.intro⟩, step117574⟩, True.intro⟩, step117575⟩, True.intro⟩, step117576⟩, True.intro⟩, step117577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93003 : Forces 17 181 15 [1,6,0,0,14,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 9996 [(333,p 0x4283588505a8c98941728e612729134618830c2),(167,p 0x4283586cd5a8c98941528e610728f34518828c2),(333,p 0x4283586cc5a8c96941524e610728d2c518828c2),(500,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step117578 : Forces 17 181 16 [1,6,0,0,0,12,14,9,0,4,0,10,0,8,3,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step148796 : Forces 17 181 17 [1,6,15,0,0,12,14,9,0,4,0,10,0,8,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step169985 : Forces 17 181 18 [1,6,15,16,0,12,14,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step176582 : Forces 17 181 19 [1,6,15,16,17,12,14,9,0,4,0,10,0,8,3,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176583 : Forces 17 181 19 [1,6,15,16,17,12,14,9,18,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step176584 : Forces 17 181 19 [1,6,15,16,17,12,14,9,0,4,18,10,0,8,3,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step176585 : Forces 17 181 19 [1,6,15,16,17,12,14,9,0,4,0,10,18,8,3,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step169986 : Forces 17 181 18 [1,6,15,16,17,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step176582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176583⟩, True.intro⟩, step176584⟩, True.intro⟩, step176585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169987 : Forces 17 181 18 [1,6,15,16,0,12,14,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step169988 : Forces 17 181 18 [1,6,15,16,0,12,14,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 31 ?_
  decide +kernel

theorem step169989 : Forces 17 181 18 [1,6,15,16,0,12,14,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 0 4 11 15 38 ?_
  decide +kernel

theorem step148797 : Forces 17 181 17 [1,6,15,16,0,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169987⟩, True.intro⟩, step169988⟩, True.intro⟩, step169989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169990 : Forces 17 181 18 [1,6,15,0,16,12,14,9,0,4,0,10,0,8,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176586 : Forces 17 181 19 [1,6,15,17,16,12,14,9,0,4,0,10,0,8,3,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176587 : Forces 17 181 19 [1,6,15,17,16,12,14,9,18,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step176588 : Forces 17 181 19 [1,6,15,17,16,12,14,9,0,4,18,10,0,8,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step176589 : Forces 17 181 19 [1,6,15,17,16,12,14,9,0,4,0,10,18,8,3,2] [] Required := by
  refine collision 5 7 12 14 26 ?_
  decide +kernel

theorem step169991 : Forces 17 181 18 [1,6,15,17,16,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step176586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176587⟩, True.intro⟩, step176588⟩, True.intro⟩, step176589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169992 : Forces 17 181 18 [1,6,15,0,16,12,14,9,17,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step169993 : Forces 17 181 18 [1,6,15,0,16,12,14,9,0,4,17,10,0,8,3,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step169994 : Forces 17 181 18 [1,6,15,0,16,12,14,9,0,4,0,10,17,8,3,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step148798 : Forces 17 181 17 [1,6,15,0,16,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step169990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169992⟩, True.intro⟩, step169993⟩, True.intro⟩, step169994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148799 : Forces 17 181 17 [1,6,15,0,0,12,14,9,16,4,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(184,p 0x10a0d621416a1ab48c5a062ce2d662a88e41862083102),(429,p 0x4283586cd5a862d22d682278c41852082902),(369,p 0x213dac3262d42d691e68841842082102),(306,p 0x172d6a162108)] ?_
  decide +kernel

theorem step148800 : Forces 17 181 17 [1,6,15,0,0,12,14,9,0,4,16,10,0,8,3,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step148801 : Forces 17 181 17 [1,6,15,0,0,12,14,9,0,4,0,10,16,8,3,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step117579 : Forces 17 181 16 [1,6,15,0,0,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step148796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148797⟩, step148798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148799⟩, True.intro⟩, step148800⟩, True.intro⟩, step148801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117580 : Forces 17 181 16 [1,6,0,15,0,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(341,p 0x2141ac427ad464c4a05a4e292622414834618830c2),(398,p 0x2141ac366ad464c4a0524e292622394834518828c2),(113,p 0x10a0d619316a2e525029271e31482c418820c2),(171,p 0x529418c6)] ?_
  decide +kernel

theorem step117581 : Forces 17 181 16 [1,6,0,0,15,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(449,p 0x2141ac4282d464c4a05a4e29261492913c618830c2),(256,p 0x10a0d61b316a325a50292714930f34518828c2),(64,p 0x8506b0c98b517292814938d2c418820c2)] ?_
  decide +kernel

theorem step117582 : Forces 17 181 16 [1,6,0,0,0,12,14,9,15,4,0,10,0,8,3,2] [] Required := by
  refine priced 50 [(1,p 0x2141ac4282d4356918b40c59c5acc5513c618830c2),(3,p 0x8506b0e9ab50c5a45ad044f34518828c2)] ?_
  decide +kernel

theorem step117583 : Forces 17 181 16 [1,6,0,0,0,12,14,9,0,4,15,10,0,8,3,2] [] Required := by
  refine priced 33 [(1,p 0x2141ac20d5906a8d98940c49c5a4c5513c618830c2),(1,p 0x2141ac20d5906a8c98940b49c5a4c4d13c618830c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step117584 : Forces 17 181 16 [1,6,0,0,0,12,14,9,0,4,0,10,15,8,3,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step93004 : Forces 17 181 15 [1,6,0,0,0,12,14,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step117578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117579⟩, step117580⟩, step117581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117582⟩, True.intro⟩, step117583⟩, True.intro⟩, step117584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93005 : Forces 17 181 15 [1,6,0,0,0,12,0,9,14,4,0,10,0,8,3,2] [] Required := by
  refine priced 10003 [(260,p 0x4283588505a86ad231682e51cc55134618830c2),(649,p 0x42835864c5a862d22d682a41cc3cd2c418820c2),(390,p 0x6b5a5cb5a839ce3491c318818c2),(1169,p 0x739c59218c6)] ?_
  decide +kernel

theorem step93006 : Forces 17 181 15 [1,6,0,0,0,12,0,9,0,4,14,10,0,8,3,2] [] Required := by
  refine priced 33 [(2,p 0x42835841ab20d51931282e51cc45134618830c2),(1,p 0x6b5a29292239cc2c91c318818c2),(1,p 0x94a439ce2c91c318818c2),(3,p 0x739c59218c6)] ?_
  decide +kernel

theorem step93007 : Forces 17 181 15 [1,6,0,0,0,12,0,9,0,4,0,10,14,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step73587 : Forces 17 181 14 [1,6,0,0,0,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step93000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93001⟩, step93002⟩, step93003⟩, True.intro⟩, step93004⟩, True.intro⟩, step93005⟩, True.intro⟩, step93006⟩, True.intro⟩, step93007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56485 : Forces 17 181 13 [1,6,0,0,0,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 13 16 ?_ step73587
  decide +kernel

theorem step56486 : Forces 17 181 13 [1,6,0,0,0,0,12,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 9997 [(238,p 0x8506b10a0b51931281893954d134618830c2),(476,p 0x8506b0d98b5192d2814939344d2c518828c2),(238,p 0x8506b0c98b51729281493913cd2c418820c2),(715,p 0x2d6b1a59218c6),(476,p 0x631818c6)] ?_
  decide +kernel

theorem step56487 : Forces 17 181 13 [1,6,0,0,0,0,0,9,12,4,0,10,0,8,3,2] [] Required := by
  refine priced 9999 [(222,p 0x8506b10a0b50f5a46ad065755134618830c2),(667,p 0x8506b0c98b50c5a45ad055134d2c418820c2),(222,p 0xd6b45ad63cd2c91c318818c2),(2000,p 0x79a59218c6)] ?_
  decide +kernel

theorem step56488 : Forces 17 181 13 [1,6,0,0,0,0,0,9,0,4,12,10,0,8,3,2] [] Required := by
  refine priced 33 [(2,p 0x8506b0835641aa32625065545134618830c2),(1,p 0xd6b44a5244d2c91c318818c2),(1,p 0x4a5244d2c91c318818c2),(1,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step56489 : Forces 17 181 13 [1,6,0,0,0,0,0,9,0,4,0,10,12,8,3,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step31025 : Forces 17 181 12 [1,6,0,0,0,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step56481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56482⟩, step56483⟩, step56484⟩, step56485⟩, step56486⟩, True.intro⟩, step56487⟩, True.intro⟩, step56488⟩, True.intro⟩, step56489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13662 : Forces 17 181 11 [1,6,0,0,0,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 13 15 ?_ step31025
  decide +kernel

theorem step13663 : Forces 17 181 11 [1,6,0,0,0,0,0,9,0,4,0,0,10,8,3,2] [] Required := by
  refine priced 10001 [(261,p 0x861416a3262505d54d134618830c2),(32,p 0x85d356a2e5a5055344d34518828c2),(456,p 0x85b316a2e5a5055144d2c518828c2),(358,p 0x6d9316a2e52504d13cb24418820c2),(33,p 0x6592d6a2a525044f34b1c318818c2),(33,p 0x1964b5a8525244f3491c318818c2),(32,p 0x195cb5a8525244d3491c318818c2)] ?_
  decide +kernel

theorem step4772 : Forces 17 181 10 [1,6,0,0,0,0,0,0,9,4,0,0,0,8,3,2] [] Required := by
  refine collision 8 10 13 16 13 ?_
  decide +kernel

theorem step4773 : Forces 17 181 10 [1,6,0,0,0,0,0,0,0,4,9,0,0,8,3,2] [] Required := by
  refine collision 9 11 13 16 13 ?_
  decide +kernel

theorem step13664 : Forces 17 181 11 [1,6,0,0,0,0,0,0,0,4,0,9,0,8,3,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46595d54cf34618830c2),(4,p 0x2141ac426ad46575d544f34618830c2),(12,p 0x2141ac3a6ad465755344f34518828c2),(8,p 0x2135ac3262d45d54d13cb24418820c2),(4,p 0x35ad325ad455144f3491c318818c2),(2,p 0xd6b45ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step13665 : Forces 17 181 11 [1,6,10,0,0,0,0,0,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2689e6962108)] ?_
  decide +kernel

theorem step13666 : Forces 17 181 11 [1,6,0,10,0,0,0,0,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10000 [(267,p 0x10a0d621416a32caeaa241483c618830c2),(133,p 0x10a0d61b356a32baa9a2394834518828c2),(133,p 0x10a0d61b316a32baa89e394834518828c2),(400,p 0x10a0d619316a32aaa89e31482c418820c2),(800,p 0x16b59344f34529418c6),(267,p 0x113c631818c6)] ?_
  decide +kernel

theorem step13667 : Forces 17 181 11 [1,6,0,0,10,0,0,0,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10004 [(59,p 0x10a0d621416a36cb2a9462913c718838c2),(68,p 0x10a0d621416a36cb2a9462913c618830c2),(136,p 0x10a0d621416a32caea9462913c618830c2),(68,p 0x10a0d621416a32caea9262913c618830c2),(119,p 0x10a0d61b316a32baa890628d34518828c2),(390,p 0x10a0d61b316a32aaa890628d2c518828c2),(17,p 0x172d6a2a8a268c62891c318818c2),(186,p 0x172d6a2a89e68c62891c318818c2),(17,p 0x5cb5a8aa278c63091c318818c2),(221,p 0x4d13c631818c6)] ?_
  decide +kernel

end Pure17L181
