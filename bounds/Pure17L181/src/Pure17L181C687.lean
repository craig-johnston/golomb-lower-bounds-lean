import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25250 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step46568 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step46569 : Forces 17 181 13 [1,3,11,12,0,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x86141ac3a6ad464c4a0a94731118a40c51862883142),(666,p 0x10be6b5864c5a8a92941120e61a2948)] ?_
  decide +kernel

theorem step46570 : Forces 17 181 13 [1,3,11,0,12,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x86141ac4272d464c4a0a94730939478c41862083102),(371,p 0x86141ac3a6ad464b4a0a94730839478c41862083102),(370,p 0x42d9ad6192d6a2a4a504473982108),(370,p 0xe73839ce)] ?_
  decide +kernel

theorem step67106 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67107 : Forces 17 181 14 [1,3,11,13,0,9,12,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67108 : Forces 17 181 14 [1,3,11,0,13,9,12,10,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step67109 : Forces 17 181 14 [1,3,11,0,0,9,12,10,13,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d22d682278c41852082902),(769,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step67110 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67111 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step130984 : Forces 17 181 17 [1,3,11,0,0,9,12,10,0,6,0,8,0,13,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130985 : Forces 17 181 17 [1,3,11,16,0,9,12,10,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step157006 : Forces 17 181 18 [1,3,11,0,16,9,12,10,0,6,0,8,0,13,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step157007 : Forces 17 181 18 [1,3,11,17,16,9,12,10,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step157008 : Forces 17 181 18 [1,3,11,0,16,9,12,10,17,6,0,8,0,13,5,2] [] Required := by
  refine priced 10001 [(286,p 0x10a0d61d356a18b48c5a078c41862083102),(571,p 0x10a0d61b356a18b48b5a068c41852082902),(572,p 0x366b5864b5a82108)] ?_
  decide +kernel

theorem step157009 : Forces 17 181 18 [1,3,11,0,16,9,12,10,0,6,17,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step157010 : Forces 17 181 18 [1,3,11,0,16,9,12,10,0,6,0,8,17,13,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step130986 : Forces 17 181 17 [1,3,11,0,16,9,12,10,0,6,0,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step157006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157008⟩, True.intro⟩, step157009⟩, True.intro⟩, step157010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130987 : Forces 17 181 17 [1,3,11,0,0,9,12,10,16,6,0,8,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step130988 : Forces 17 181 17 [1,3,11,0,0,9,12,10,0,6,16,8,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step130989 : Forces 17 181 17 [1,3,11,0,0,9,12,10,0,6,0,8,16,13,5,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad464a4a0524e25262268a41852082902),(666,p 0xc98b51529281e58841842082102),(667,p 0x325ad429291a2108)] ?_
  decide +kernel

theorem step103916 : Forces 17 181 16 [1,3,11,0,0,9,12,10,0,6,0,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step130984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130985⟩, step130986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130987⟩, True.intro⟩, step130988⟩, True.intro⟩, step130989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82794 : Forces 17 181 15 [1,3,11,0,0,9,12,10,0,6,0,8,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step103916
  decide +kernel

theorem step67112 : Forces 17 181 14 [1,3,11,0,0,9,12,10,0,6,0,8,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step82794
  decide +kernel

theorem step46571 : Forces 17 181 13 [1,3,11,0,0,9,12,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67107⟩, step67108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67109⟩, True.intro⟩, step67110⟩, True.intro⟩, step67111⟩, step67112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46572 : Forces 17 181 13 [1,3,11,0,0,9,0,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(62,p 0x86141ac3a6ad4356918b41728e62678c41862083102),(61,p 0x86141ac3a6ad4316918b41528e62278c41862083102),(123,p 0x86141ac366ad4316918b41528e62278c41862083102),(62,p 0x86141ac366ad4316918b41528e62268c41862083102),(554,p 0x86141ac366ad4316918b41528e62268a41852082902),(61,p 0x86141ac366ad4316918b41524e61e68a41852082902),(523,p 0x84d6b45ad61ce7162108),(62,p 0x6b5a)] ?_
  decide +kernel

theorem step46573 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 9997 [(93,p 0x86141ac20d5906a8d9894172ce62688e41872083902),(468,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(93,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(94,p 0x2174d6b0a94941120e61a58841842082102),(93,p 0x2174d6b0a92941120e61a48841842082102),(280,p 0x2135ad1494911ce61a2108)] ?_
  decide +kernel

theorem step46574 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x850734839884e5a8d98941728e62278c41862083102),(162,p 0x850734839884e5a8c98941528e62278c41862083102),(645,p 0x85073483986cd5a8b96941524e62268a41852082902),(484,p 0x39ce)] ?_
  decide +kernel

theorem step67113 : Forces 17 181 14 [1,3,11,0,0,9,0,10,0,6,0,8,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step67114 : Forces 17 181 14 [1,3,11,13,0,9,0,10,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10004 [(48,p 0x2141ac4272d464c4a0a9473111ca40c51862883142),(500,p 0x2141ac3a6ad464b4a0a9473111ca40c51862883142),(333,p 0x42735864c5a8b94941120e61a2948),(24,p 0x3e6b5864c5a8b94941120e61a2948),(333,p 0x3e6b5864c5a8a94941120e61a2948),(405,p 0x6b5a64b5a85252447398314a)] ?_
  decide +kernel

theorem step130990 : Forces 17 181 17 [1,3,11,0,13,9,0,10,0,6,0,8,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step130991 : Forces 17 181 17 [1,3,11,16,13,9,0,10,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step172464 : Forces 17 181 19 [1,3,11,0,13,9,16,10,0,6,0,8,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step172465 : Forces 17 181 19 [1,3,11,18,13,9,16,10,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step177825 : Forces 17 181 21 [1,3,11,0,13,9,16,10,18,6,0,8,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177826 : Forces 17 181 21 [1,3,11,20,13,9,16,10,18,6,0,8,0,12,5,2] [] Required := by
  refine collision 1 4 7 10 34 ?_
  decide +kernel

theorem step177827 : Forces 17 181 21 [1,3,11,0,13,9,16,10,18,6,20,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step177828 : Forces 17 181 21 [1,3,11,0,13,9,16,10,18,6,0,8,20,12,5,2] [] Required := by
  refine collision 7 9 11 13 28 ?_
  decide +kernel

theorem step176968 : Forces 17 181 20 [1,3,11,0,13,9,16,10,18,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step177825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177827⟩, True.intro⟩, step177828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172466 : Forces 17 181 19 [1,3,11,0,13,9,16,10,18,6,0,8,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176968
  decide +kernel

theorem step172467 : Forces 17 181 19 [1,3,11,0,13,9,16,10,0,6,18,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step172468 : Forces 17 181 19 [1,3,11,0,13,9,16,10,0,6,0,8,18,12,5,2] [] Required := by
  refine collision 5 8 12 15 35 ?_
  decide +kernel

theorem step157011 : Forces 17 181 18 [1,3,11,0,13,9,16,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step172464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172466⟩, True.intro⟩, step172467⟩, True.intro⟩, step172468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130992 : Forces 17 181 17 [1,3,11,0,13,9,16,10,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step157011
  decide +kernel

theorem step130993 : Forces 17 181 17 [1,3,11,0,13,9,0,10,16,6,0,8,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step130994 : Forces 17 181 17 [1,3,11,0,13,9,0,10,0,6,16,8,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step130995 : Forces 17 181 17 [1,3,11,0,13,9,0,10,0,6,0,8,16,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad464b4a0a92730839468c41852082902),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step103917 : Forces 17 181 16 [1,3,11,0,13,9,0,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step130990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130991⟩, True.intro⟩, True.intro⟩, step130992⟩, True.intro⟩, step130993⟩, True.intro⟩, step130994⟩, True.intro⟩, step130995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82795 : Forces 17 181 15 [1,3,11,0,13,9,0,10,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step103917
  decide +kernel

theorem step67115 : Forces 17 181 14 [1,3,11,0,13,9,0,10,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step82795
  decide +kernel

theorem step130996 : Forces 17 181 17 [1,3,11,0,0,9,13,10,0,6,0,8,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130997 : Forces 17 181 17 [1,3,11,16,0,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10000 [(341,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(682,p 0x84d6b0c98b51529281a2948),(113,p 0x84d6b0c98b51525281a2948),(682,p 0x74d6b0c96b51525281a2948),(568,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step172469 : Forces 17 181 19 [1,3,11,0,16,9,13,10,0,6,0,8,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step172470 : Forces 17 181 19 [1,3,11,18,16,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 1 4 5 8 32 ?_
  decide +kernel

theorem step172471 : Forces 17 181 19 [1,3,11,0,16,9,13,10,18,6,0,8,0,12,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d61b356a18b48b5a068c41852082902),(1,p 0x6b5a5cb5a82108)] ?_
  decide +kernel

theorem step172472 : Forces 17 181 19 [1,3,11,0,16,9,13,10,0,6,18,8,0,12,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step172473 : Forces 17 181 19 [1,3,11,0,16,9,13,10,0,6,0,8,18,12,5,2] [] Required := by
  refine collision 4 7 11 14 38 ?_
  decide +kernel

theorem step157012 : Forces 17 181 18 [1,3,11,0,16,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step172469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172471⟩, True.intro⟩, step172472⟩, True.intro⟩, step172473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130998 : Forces 17 181 17 [1,3,11,0,16,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step157012
  decide +kernel

theorem step130999 : Forces 17 181 17 [1,3,11,0,0,9,13,10,16,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131000 : Forces 17 181 17 [1,3,11,0,0,9,13,10,0,6,16,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131001 : Forces 17 181 17 [1,3,11,0,0,9,13,10,0,6,0,8,16,12,5,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad464a4a0524e25262268a41852082902),(666,p 0xc98b51529281e58841842082102),(667,p 0x325ad429291a2108)] ?_
  decide +kernel

theorem step103918 : Forces 17 181 16 [1,3,11,0,0,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step130996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130997⟩, step130998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130999⟩, True.intro⟩, step131000⟩, True.intro⟩, step131001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82796 : Forces 17 181 15 [1,3,11,0,0,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step103918
  decide +kernel

theorem step67116 : Forces 17 181 14 [1,3,11,0,0,9,13,10,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step82796
  decide +kernel

theorem step67117 : Forces 17 181 14 [1,3,11,0,0,9,0,10,13,6,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step67118 : Forces 17 181 14 [1,3,11,0,0,9,0,10,0,6,13,8,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step67119 : Forces 17 181 14 [1,3,11,0,0,9,0,10,0,6,0,8,13,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e62678c41862083102),(4,p 0x84d5a8c96941728e62278c41862083102),(12,p 0x74d5a8c96941524e62278c41852082902),(8,p 0x64c5a8b94941320e61e58841842082102),(4,p 0x192d6a1494911ce61a2108),(2,p 0xb5ac4a521ce7162108)] ?_
  decide +kernel

theorem step46575 : Forces 17 181 13 [1,3,11,0,0,9,0,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step67113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67114⟩, step67115⟩, True.intro⟩, step67116⟩, True.intro⟩, step67117⟩, True.intro⟩, step67118⟩, True.intro⟩, step67119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25251 : Forces 17 181 12 [1,3,11,0,0,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46569⟩, step46570⟩, True.intro⟩, step46571⟩, True.intro⟩, step46572⟩, True.intro⟩, step46573⟩, True.intro⟩, step46574⟩, step46575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25252 : Forces 17 181 12 [1,3,0,11,0,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(60,p 0x10c2835884f5a8c98941728e622414834618830c2),(238,p 0x10c2835884e5a8c98941728e622414834618830c2),(59,p 0x10c2835884e5a8c98941528e622414834618830c2),(357,p 0x10c283586cd5a8c96941528e622394834518828c2),(60,p 0x10c2835864c5a8a94941320e61a294824418820c2),(297,p 0x10ba6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step25253 : Forces 17 181 12 [1,3,0,0,11,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(94,p 0x10c283588505a8d98941728e61472913c718838c2),(235,p 0x10c2835884e5a8c98941728e614729134618830c2),(187,p 0x10c2835884e5a8c98941528e612728f34618830c2),(141,p 0x10c2835874d5a8c96941528e612728f34618830c2),(94,p 0x10c283586cd5a8b96941524e610728d2c518828c2),(845,p 0xe73818c6)] ?_
  decide +kernel

theorem step46576 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x10c2835884d5a8c96940b49c524c44f34618830c2),(12,p 0x10c2835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x86135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x426b5a64b5a852523491c318818c2),(2,p 0x109ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67120 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step67121 : Forces 17 181 14 [1,3,12,13,0,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step67122 : Forces 17 181 14 [1,3,12,0,13,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(335,p 0x430a0d621416a366250312716930a49489041872083902),(48,p 0x430a0d61b356a325a50292714930949478c41852082902),(48,p 0x430a0d61b356a325a50292714930949468a41852082902),(47,p 0x218506b0d9ab5192d2814938a49868a41852082902),(288,p 0x218506b0d9ab517292814938949868a41852082902)] ?_
  decide +kernel

theorem step67123 : Forces 17 181 14 [1,3,12,0,0,9,11,10,13,6,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step67124 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step67125 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step67126 : Forces 17 181 14 [1,3,12,0,0,9,11,10,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 5 7 13 16 20 ?_
  decide +kernel

theorem step46577 : Forces 17 181 13 [1,3,12,0,0,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step67120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67121⟩, step67122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67123⟩, True.intro⟩, step67124⟩, True.intro⟩, step67125⟩, step67126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46578 : Forces 17 181 13 [1,3,0,12,0,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(120,p 0x86141ac4282d46cc4a0624e2d262641483c718838c2),(603,p 0x86141ac3a6ad464b4a0524e292622394834518828c2),(40,p 0x4309cd61b316a2e525025271e314824418820c2),(40,p 0x4309ad619316a2e525025271e294824418820c2),(281,p 0x2174d6b0c98b51525281a294824418820c2)] ?_
  decide +kernel

theorem step46579 : Forces 17 181 13 [1,3,0,0,12,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step46580 : Forces 17 181 13 [1,3,0,0,0,9,11,10,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step46581 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step46582 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step67127 : Forces 17 181 14 [1,3,0,0,0,9,11,10,0,6,0,8,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67128 : Forces 17 181 14 [1,3,13,0,0,9,11,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step82797 : Forces 17 181 15 [1,3,0,13,0,9,11,10,0,6,0,8,0,12,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82798 : Forces 17 181 15 [1,3,14,13,0,9,11,10,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 1 3 13 15 17 ?_
  decide +kernel

theorem step82799 : Forces 17 181 15 [1,3,0,13,14,9,11,10,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step82800 : Forces 17 181 15 [1,3,0,13,0,9,11,10,14,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step82801 : Forces 17 181 15 [1,3,0,13,0,9,11,10,0,6,14,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step82802 : Forces 17 181 15 [1,3,0,13,0,9,11,10,0,6,0,8,14,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step67129 : Forces 17 181 14 [1,3,0,13,0,9,11,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step82797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82798⟩, True.intro⟩, step82799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82800⟩, True.intro⟩, step82801⟩, True.intro⟩, step82802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67130 : Forces 17 181 14 [1,3,0,0,13,9,11,10,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10000 [(513,p 0x2141ac427ad464c4a05a4e29261492913c618830c2),(256,p 0x10a0d61b316a2e5a50292712930d2c518828c2),(1026,p 0x18c6)] ?_
  decide +kernel

theorem step67131 : Forces 17 181 14 [1,3,0,0,0,9,11,10,13,6,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step67132 : Forces 17 181 14 [1,3,0,0,0,9,11,10,0,6,13,8,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step67133 : Forces 17 181 14 [1,3,0,0,0,9,11,10,0,6,0,8,13,12,5,2] [] Required := by
  refine collision 5 8 12 15 30 ?_
  decide +kernel

theorem step46583 : Forces 17 181 13 [1,3,0,0,0,9,11,10,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step67127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67128⟩, step67129⟩, step67130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67131⟩, True.intro⟩, step67132⟩, True.intro⟩, step67133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25254 : Forces 17 181 12 [1,3,0,0,0,9,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step46576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46577⟩, step46578⟩, step46579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46580⟩, True.intro⟩, step46581⟩, True.intro⟩, step46582⟩, step46583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25255 : Forces 17 181 12 [1,3,0,0,0,9,0,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(86,p 0x10c283588505a872d235683259cc55134618830c2),(29,p 0x10c2835884e5a86ad231682e51cc54f34618830c2),(488,p 0x10c283586cd5a862d231682a51cc44f34618830c2),(115,p 0x10c283586cd5a862d22d682a51cc44d24418820c2),(58,p 0x10c283586cc5a862d22d682a51cc44d24418820c2),(115,p 0x10c283586cc5a862d22d682a41cc34d24418820c2),(345,p 0x109ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step25256 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(34,p 0x10c2835841ab20d51f35283259cc4d13c718838c2),(147,p 0x10c2835841ab20d51b31283259cc4d13c718838c2),(57,p 0x10c2835841ab20d51b31283259cc4513c718838c2),(34,p 0x10c2835841ab20d51b31283259cc44f34618830c2),(182,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(147,p 0x10c2835841ab1ad5192d282e51cc44f34618830c2),(34,p 0x10c2835841ab1ad5192d282e51cc44d34618830c2),(91,p 0x42d9ad61729282241cc34b24418820c2),(374,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25257 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 10003 [(52,p 0x10a0e6907310a0b51b35283261cc5513c718838c2),(144,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(484,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(144,p 0x10a0e690730d9ab5192d282a49cc44d2c518828c2),(183,p 0x10a0e690730d9ab51729282641cc3cb24418820c2),(91,p 0x739c18c6)] ?_
  decide +kernel

theorem step46584 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step46585 : Forces 17 181 13 [1,3,12,0,0,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step46586 : Forces 17 181 13 [1,3,0,12,0,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 28 [(1,p 0x42835884e5a8c98941728e622414834618830c2),(1,p 0x4283586cd5a8c96941528e622394834518828c2),(1,p 0x3e6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step67134 : Forces 17 181 14 [1,3,0,0,12,9,0,10,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step67135 : Forces 17 181 14 [1,3,13,0,12,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step67136 : Forces 17 181 14 [1,3,0,13,12,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10004 [(217,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(218,p 0x2141ac3a6ad464c4a0a92730839441c834618830c2),(217,p 0x2141ac3a6ad464c4a0a92730839439c834618830c2),(218,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step67137 : Forces 17 181 14 [1,3,0,0,12,9,13,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9999 [(96,p 0x2141ac4282d464c4a05a4e29261492913c618830c2),(481,p 0x2141ac4272d464c4a05a4e29261492913c618830c2),(192,p 0x8506b0d98b517292814938d2c418820c2)] ?_
  decide +kernel

theorem step67138 : Forces 17 181 14 [1,3,0,0,12,9,0,10,13,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(500,p 0x2141ac426ad4316918b41728e612728f34618830c2),(167,p 0x2141ac3a6ad4316918b41528e612728f34618830c2),(55,p 0x10a0d619316a16b49524e610728d24418820c2),(111,p 0x10a0d619316a16b49320e60e728d24418820c2),(334,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step67139 : Forces 17 181 14 [1,3,0,0,12,9,0,10,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step67140 : Forces 17 181 14 [1,3,0,0,12,9,0,10,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step46587 : Forces 17 181 13 [1,3,0,0,12,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67135⟩, step67136⟩, True.intro⟩, True.intro⟩, step67137⟩, True.intro⟩, step67138⟩, True.intro⟩, step67139⟩, True.intro⟩, step67140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67141 : Forces 17 181 14 [1,3,0,0,0,9,12,10,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step67142 : Forces 17 181 14 [1,3,13,0,0,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step82803 : Forces 17 181 15 [1,3,0,13,0,9,12,10,0,6,0,8,0,11,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step82804 : Forces 17 181 15 [1,3,14,13,0,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 16 18 ?_
  decide +kernel

theorem step82805 : Forces 17 181 15 [1,3,0,13,14,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 9998 [(167,p 0x10a0d621396a326250312716930a4944a4844818840c2),(166,p 0x42835884d5a8c96940b49c524c34618830c2),(500,p 0x42835874d5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step82806 : Forces 17 181 15 [1,3,0,13,0,9,12,10,14,6,0,8,0,11,5,2] [] Required := by
  refine priced 10002 [(69,p 0x8506b0e9ab50c5a462d02d6722414834618830c2),(345,p 0x42835874d5a862d2316822394834518828c2),(69,p 0x42835874d5a862d22d6822394834518828c2),(69,p 0x4283586cd5a862d22d6822394834518828c2),(276,p 0x4283586cd5a862d22d681e39482c518828c2),(69,p 0x4283586cc5a862d22d681e39482c518828c2),(206,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step82807 : Forces 17 181 15 [1,3,0,13,0,9,12,10,0,6,14,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step82808 : Forces 17 181 15 [1,3,0,13,0,9,12,10,0,6,0,8,14,11,5,2] [] Required := by
  refine collision 6 8 11 13 22 ?_
  decide +kernel

theorem step67143 : Forces 17 181 14 [1,3,0,13,0,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step82803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82804⟩, True.intro⟩, step82805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82806⟩, True.intro⟩, step82807⟩, True.intro⟩, step82808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67144 : Forces 17 181 14 [1,3,0,0,13,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step67145 : Forces 17 181 14 [1,3,0,0,0,9,12,10,13,6,0,8,0,11,5,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step67146 : Forces 17 181 14 [1,3,0,0,0,9,12,10,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step67147 : Forces 17 181 14 [1,3,0,0,0,9,12,10,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step46588 : Forces 17 181 13 [1,3,0,0,0,9,12,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step67141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67142⟩, step67143⟩, step67144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67145⟩, True.intro⟩, step67146⟩, True.intro⟩, step67147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46589 : Forces 17 181 13 [1,3,0,0,0,9,0,10,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step46590 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step46591 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step25258 : Forces 17 181 12 [1,3,0,0,0,9,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step46584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46585⟩, step46586⟩, step46587⟩, True.intro⟩, step46588⟩, True.intro⟩, step46589⟩, True.intro⟩, step46590⟩, True.intro⟩, step46591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10298 : Forces 17 181 11 [1,3,0,0,0,9,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25251⟩, step25252⟩, step25253⟩, True.intro⟩, step25254⟩, True.intro⟩, step25255⟩, True.intro⟩, step25256⟩, True.intro⟩, step25257⟩, step25258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25259 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,6,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step25260 : Forces 17 181 12 [1,3,11,0,0,9,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(31,p 0x10c283588505a872d26592ce62a88e41872083902),(61,p 0x10c2835884e5a86ad265728e62678e41862083102),(400,p 0x10c2835874d5a86ad265528e62278c41862083102),(185,p 0x10c283586cd5a862d25d528e62268a41852082902),(123,p 0x10c283586cd5a862d25d524e61e68a41852082902),(77,p 0x2135ad325ad444f1ce6162108),(569,p 0x84d6b45ad644f1ce6162108)] ?_
  decide +kernel

theorem step25261 : Forces 17 181 12 [1,3,0,11,0,9,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(67,p 0x10c283588505a882d26d930e62a41483c718838c2),(85,p 0x10c2835884e5a86ad265728e622394834618830c2),(298,p 0x10c283586cd5a862d25d528e61e394834618830c2),(410,p 0x10c283586cd5a862d25d528e61e39482c518828c2),(118,p 0x10b66b5864c5a85ad25511ce61a294824418820c2),(135,p 0xe73839ce)] ?_
  decide +kernel

theorem step25262 : Forces 17 181 12 [1,3,0,0,11,9,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(123,p 0x10c283588505a872d26d92ce61472913c718838c2),(123,p 0x10c2835884d5a86ad265728e614728f34618830c2),(62,p 0x10c2835874d5a86ad25d528e614728f34618830c2),(123,p 0x10c2835874d5a862d25d528e612728f34618830c2),(307,p 0x10c2835874d5a862d25d524e610728f34518828c2),(462,p 0x109ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step25263 : Forces 17 181 12 [1,3,0,0,0,9,11,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(203,p 0x10c283588505a872d264c41c5a0c5513c718838c2),(102,p 0x10c2835874d5a862d25ca41c520c44f34618830c2),(67,p 0x10c283586cd5a862d25ca41c520c44f2c518828c2),(373,p 0x10c283586cd5a862d25ca41c520c3cf2c518828c2),(33,p 0x10c283586cd5a862d254a41c4a0c3cf2c518828c2),(491,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step25264 : Forces 17 181 12 [1,3,0,0,0,9,0,11,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(86,p 0x10c283588505a872d235683259cc55134618830c2),(29,p 0x10c2835884e5a86ad231682e51cc54f34618830c2),(488,p 0x10c283586cd5a862d231682a51cc44f34618830c2),(115,p 0x10c283586cd5a862d22d682a51cc44d24418820c2),(58,p 0x10c283586cc5a862d22d682a51cc44d24418820c2),(115,p 0x10c283586cc5a862d22d682a41cc34d24418820c2),(345,p 0x109ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step25265 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,6,11,8,0,0,5,2] [] Required := by
  refine priced 147 [(3,p 0x10c2835841ab20d50f6a4db261cc5513c718838c2),(1,p 0x10c2835841ab20d50e6a4cb259cc4cf3c718838c2),(5,p 0x10c2835839ab1ad50d6a4cae51cc3cf34618830c2),(2,p 0x216cd6b09a239cc34b24418820c2),(5,p 0x2135ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step25266 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,6,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(26,p 0x10a0e6907310a0b5105a4db259cc54f3c618830c2),(103,p 0x10a0e690730e9ab50c5a4baa51cc4cf34518828c2),(618,p 0x10a0e690730e9ab50c5a4baa49cc44f34518828c2),(104,p 0x10a0e690730d9ab50c5a4baa49cc44d2c518828c2),(154,p 0x10a0e690730d9ab50c5a4aaa41cc3cb24418820c2),(129,p 0x739c18c6)] ?_
  decide +kernel

theorem step25267 : Forces 17 181 12 [1,3,0,0,0,9,0,0,10,6,0,8,0,11,5,2] [] Required := by
  refine collision 8 10 13 15 16 ?_
  decide +kernel

theorem step10299 : Forces 17 181 11 [1,3,0,0,0,9,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step25259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25260⟩, step25261⟩, step25262⟩, True.intro⟩, step25263⟩, step25264⟩, True.intro⟩, True.intro⟩, step25265⟩, True.intro⟩, step25266⟩, step25267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10300 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 119 [(2,p 0x218506b0835641aa36cb259cc4d13c718838c2),(2,p 0x218506b0835641aa36cb259cc4513c718838c2),(2,p 0x218506b0835635aa32cae51cc44f34618830c2),(2,p 0x218506b06b5635aa32caa49cc3cd34518828c2),(5,p 0x84d6b49a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step10301 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 10002 [(62,p 0x2141cd20e621416a3adb259cc5513c718838c2),(640,p 0x2141cd20e61d356a32baa49cc44f34518828c2),(207,p 0x2141cd20e61b356a32aaa49cc44d2c418820c2),(83,p 0x2141cd20e61b356a2eaa641cc3cb24418820c2)] ?_
  decide +kernel

end Pure17L181
