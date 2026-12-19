import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28433 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28434 : Forces 17 181 12 [1,3,11,0,0,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step51833 : Forces 17 181 13 [1,3,0,11,0,0,0,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282eaa6394834618830c2),(4,p 0x8506b109ab5192d282eaa2394834618830c2),(12,p 0x8506b0e9ab5192d282a9a2394834518828c2),(8,p 0x84d6b0c98b51729282689e294824418820c2),(4,p 0xd6b4c96b50a4a489e314a1c318818c2),(2,p 0x35ad16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step51834 : Forces 17 181 13 [1,3,12,11,0,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step51835 : Forces 17 181 13 [1,3,0,11,12,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x42835874d5a8c9894174c8314398834618830c2),(454,p 0x42835874d5a8c9694154c8314398834518828c2)] ?_
  decide +kernel

theorem step86779 : Forces 17 181 15 [1,3,0,11,0,12,0,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86780 : Forces 17 181 15 [1,3,14,11,0,12,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a9473111ca40c51862883142),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step86781 : Forces 17 181 15 [1,3,0,11,14,12,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(209,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(208,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(208,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step134465 : Forces 17 181 17 [1,3,0,11,0,12,14,9,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134466 : Forces 17 181 17 [1,3,16,11,0,12,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(526,p 0x10a0d621356a326250292714931120a40c51862883142),(263,p 0x109cd619316a2a525025271a3148),(527,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step134467 : Forces 17 181 17 [1,3,0,11,16,12,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(360,p 0x8506b109ab519312816938a4984a4a3c718830c2),(216,p 0x8506b109ab519312814938a4984a4a34618830c2),(143,p 0x42835884d5a8c96940a49c524c34618830c2),(72,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134468 : Forces 17 181 17 [1,3,0,11,0,12,14,9,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step134469 : Forces 17 181 17 [1,3,0,11,0,12,14,9,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step134470 : Forces 17 181 17 [1,3,0,11,0,12,14,9,0,10,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step106830 : Forces 17 181 16 [1,3,0,11,0,12,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134466⟩, True.intro⟩, step134467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134468⟩, True.intro⟩, step134469⟩, True.intro⟩, step134470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86782 : Forces 17 181 15 [1,3,0,11,0,12,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106830
  decide +kernel

theorem step86783 : Forces 17 181 15 [1,3,0,11,0,12,0,9,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(140,p 0x2141ac4272d4316918b41728e622394834618830c2),(46,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(419,p 0x2141ac3a62d4316918b41528e622394834518828c2),(372,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(232,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step86784 : Forces 17 181 15 [1,3,0,11,0,12,0,9,0,10,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(145,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(435,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(145,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(434,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86785 : Forces 17 181 15 [1,3,0,11,0,12,0,9,0,10,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71156 : Forces 17 181 14 [1,3,0,11,0,12,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86780⟩, True.intro⟩, step86781⟩, True.intro⟩, step86782⟩, True.intro⟩, step86783⟩, True.intro⟩, step86784⟩, True.intro⟩, step86785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51836 : Forces 17 181 13 [1,3,0,11,0,12,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71156
  decide +kernel

theorem step86786 : Forces 17 181 15 [1,3,0,11,0,0,12,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step86787 : Forces 17 181 15 [1,3,14,11,0,0,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3662d464a4a0524e4d118a40a51852882942),(2,p 0xd6b462d625291a294a)] ?_
  decide +kernel

theorem step86788 : Forces 17 181 15 [1,3,0,11,14,0,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134471 : Forces 17 181 17 [1,3,0,11,0,14,12,9,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134472 : Forces 17 181 17 [1,3,16,11,0,14,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(556,p 0x10a0d61b316a32525029271293111ca40a51852882942),(277,p 0x109cd619316a2a525025271a2948),(1111,p 0x74d6b0c98b51525281a2948),(278,p 0x18b5894a4294a)] ?_
  decide +kernel

theorem step134473 : Forces 17 181 17 [1,3,0,11,16,14,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134474 : Forces 17 181 17 [1,3,0,11,0,14,12,9,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step134475 : Forces 17 181 17 [1,3,0,11,0,14,12,9,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step134476 : Forces 17 181 17 [1,3,0,11,0,14,12,9,0,10,0,6,16,8,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step106831 : Forces 17 181 16 [1,3,0,11,0,14,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134472⟩, True.intro⟩, step134473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134474⟩, True.intro⟩, step134475⟩, True.intro⟩, step134476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86789 : Forces 17 181 15 [1,3,0,11,0,14,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106831
  decide +kernel

theorem step86790 : Forces 17 181 15 [1,3,0,11,0,0,12,9,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(926,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(185,p 0x8506b0d98b50c5a489a294824418820c2),(185,p 0x316b1e294a1c318818c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step86791 : Forces 17 181 15 [1,3,0,11,0,0,12,9,0,10,14,6,0,8,5,2] [] Required := by
  refine priced 9999 [(78,p 0x2141ac20d5906a8c98940c49caa2414834618830c2),(348,p 0x2141ac20d58e6a8c98940c49caa2414834618830c2),(78,p 0x2141ac20d58e6a8c98940b49caa2394834618830c2),(232,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(233,p 0x6b5a5494a0796294824418820c2),(233,p 0x631818c6)] ?_
  decide +kernel

theorem step86792 : Forces 17 181 15 [1,3,0,11,0,0,12,9,0,10,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step71157 : Forces 17 181 14 [1,3,0,11,0,0,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86787⟩, True.intro⟩, step86788⟩, step86789⟩, True.intro⟩, True.intro⟩, step86790⟩, True.intro⟩, step86791⟩, True.intro⟩, step86792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51837 : Forces 17 181 13 [1,3,0,11,0,0,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71157
  decide +kernel

theorem step51838 : Forces 17 181 13 [1,3,0,11,0,0,0,9,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(158,p 0x42835884d5a862d231682eaa6394834618830c2),(114,p 0x42835874d5a862d231682aaa2394834618830c2),(58,p 0x42835874d5a862d231682aaa2394834518828c2),(100,p 0x4283586cc5a862d231682aaa2394834518828c2),(401,p 0x4283586cc5a862d231682aa9e31482c518828c2),(14,p 0x4283586cc5a862d231682a99e31482c518828c2),(144,p 0x4283586cc5a862d22d682a99e31482c518828c2),(14,p 0x4283586cc5a862d22d682a89a31482c518828c2)] ?_
  decide +kernel

theorem step51839 : Forces 17 181 13 [1,3,0,11,0,0,0,9,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10002 [(132,p 0x42835841ab20d51b312832aa641483c718838c2),(56,p 0x42835841ab20d51b312832aa6414834618830c2),(207,p 0x42835841ab20d51b312832aa2414834618830c2),(132,p 0x42835841ab20d519312832aa2414834618830c2),(57,p 0x42835841ab1ad51931282eaa2394834618830c2),(433,p 0x1ad69525282279a294824418820c2)] ?_
  decide +kernel

theorem step51840 : Forces 17 181 13 [1,3,0,11,0,0,0,9,0,10,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282eaa6394834618830c2),(4,p 0x109ab5192d282eaa2394834618830c2),(12,p 0xe9ab5192d282a9a2394834518828c2),(8,p 0xc98b51729282689e294824418820c2),(4,p 0xc96b50a4a489e314a1c318818c2),(2,p 0x16b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step28435 : Forces 17 181 12 [1,3,0,11,0,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51834⟩, True.intro⟩, step51835⟩, step51836⟩, step51837⟩, True.intro⟩, step51838⟩, True.intro⟩, step51839⟩, True.intro⟩, step51840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28436 : Forces 17 181 12 [1,3,0,0,11,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9993 [(29,p 0x8506b10a0b51b312832a9462913c718838c2),(413,p 0x8506b109cb51931282ea92629134618830c2),(59,p 0x8506b0d98b5192d282a990628d2c518828c2),(354,p 0x8506b0d98b51929282a890628d2c518828c2),(295,p 0x5ad625291e318c1c318818c2)] ?_
  decide +kernel

theorem step51841 : Forces 17 181 13 [1,3,0,0,0,11,0,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step51842 : Forces 17 181 13 [1,3,12,0,0,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86793 : Forces 17 181 15 [1,3,0,12,0,11,0,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86794 : Forces 17 181 15 [1,3,14,12,0,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac426ad464c4a0a9473111ca40c51862883142),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step86795 : Forces 17 181 15 [1,3,0,12,14,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(208,p 0x2141ac426ad464c4a0b94730939441c834618830c2),(209,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(208,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(208,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step134477 : Forces 17 181 17 [1,3,0,12,0,11,14,9,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134478 : Forces 17 181 17 [1,3,16,12,0,11,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(442,p 0x10a0d621356a326250292714931120a40c51862883142),(89,p 0x10a0d61b316a325a5029271293111ca40a51852882942),(265,p 0x109cd619316a2a525025271a3148),(620,p 0x74d6b0c98b51529281a2948)] ?_
  decide +kernel

theorem step134479 : Forces 17 181 17 [1,3,0,12,16,11,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(360,p 0x8506b109ab519312816938a4984a4a3c718830c2),(216,p 0x8506b109ab519312814938a4984a4a34618830c2),(143,p 0x42835884d5a8c96940a49c524c34618830c2),(72,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134480 : Forces 17 181 17 [1,3,0,12,0,11,14,9,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step134481 : Forces 17 181 17 [1,3,0,12,0,11,14,9,0,10,16,6,0,8,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step134482 : Forces 17 181 17 [1,3,0,12,0,11,14,9,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106832 : Forces 17 181 16 [1,3,0,12,0,11,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134478⟩, True.intro⟩, step134479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134480⟩, True.intro⟩, step134481⟩, True.intro⟩, step134482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86796 : Forces 17 181 15 [1,3,0,12,0,11,14,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106832
  decide +kernel

theorem step86797 : Forces 17 181 15 [1,3,0,12,0,11,0,9,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(140,p 0x2141ac4272d4316918b41728e622394834618830c2),(46,p 0x2141ac3a6ad4316918b41528e622394834618830c2),(419,p 0x2141ac3a62d4316918b41528e622394834518828c2),(372,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(232,p 0x16b58739c18c6)] ?_
  decide +kernel

theorem step86798 : Forces 17 181 15 [1,3,0,12,0,11,0,9,0,10,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(145,p 0x2141ac20d58e6a8c98941728e626394834618830c2),(435,p 0x2141ac20d58e6a8c98941728e622394834618830c2),(145,p 0x2141ac20d58d6a8c98941728e622394834618830c2),(434,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step86799 : Forces 17 181 15 [1,3,0,12,0,11,0,9,0,10,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step71158 : Forces 17 181 14 [1,3,0,12,0,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86794⟩, True.intro⟩, step86795⟩, True.intro⟩, step86796⟩, True.intro⟩, step86797⟩, True.intro⟩, step86798⟩, True.intro⟩, step86799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51843 : Forces 17 181 13 [1,3,0,12,0,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71158
  decide +kernel

theorem step51844 : Forces 17 181 13 [1,3,0,0,12,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10001 [(275,p 0x42835884e5a8c98941728e612729134618830c2),(111,p 0x42835884e5a8c98941528e612729134618830c2),(110,p 0x42835884e5a8c98941528e612728f34618830c2),(110,p 0x4283587cd5a8c98941528e612728f34618830c2),(152,p 0x4283586cc5a8c96941524e610728d2c518828c2),(41,p 0x4283586cc5a8b94941524e610728d2c518828c2),(330,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step86800 : Forces 17 181 15 [1,3,0,0,0,11,12,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86801 : Forces 17 181 15 [1,3,14,0,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134483 : Forces 17 181 17 [1,3,0,14,0,11,12,9,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step159319 : Forces 17 181 18 [1,3,16,14,0,11,12,9,0,10,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d271493131ca40c51862883142),(4,p 0x10a0d621356a325a502d271493111ca40c51862883142),(12,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(8,p 0x109ad619316a2e525025271e2948),(4,p 0xd6b4c96b50a4a4314a),(2,p 0x35ad16b5894a4294a)] ?_
  decide +kernel

theorem step159320 : Forces 17 181 18 [1,3,16,14,17,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835884d5a8c98940a49c524c),(286,p 0x4283586cc5a8b94940a49c4a4c),(857,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step159321 : Forces 17 181 18 [1,3,16,14,0,11,12,9,17,10,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a1e2948),(3333,p 0xb5ac294a)] ?_
  decide +kernel

theorem step159322 : Forces 17 181 18 [1,3,16,14,0,11,12,9,0,10,17,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159323 : Forces 17 181 18 [1,3,16,14,0,11,12,9,0,10,0,6,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step134484 : Forces 17 181 17 [1,3,16,14,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159321⟩, True.intro⟩, step159322⟩, True.intro⟩, step159323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134485 : Forces 17 181 17 [1,3,0,14,16,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(360,p 0x8506b109ab519312816938a4984a4a3c718830c2),(216,p 0x8506b109ab519312814938a4984a4a34618830c2),(143,p 0x42835884d5a8c96940a49c524c34618830c2),(72,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step159324 : Forces 17 181 18 [1,3,0,14,0,11,12,9,16,10,0,6,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step159325 : Forces 17 181 18 [1,3,17,14,0,11,12,9,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step159326 : Forces 17 181 18 [1,3,0,14,17,11,12,9,16,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0x2141ac4282d4356918b40c59c5acc3c718838c2),(111,p 0x8506b0e9ab50c5a45ad034518828c2),(556,p 0x8506b0d98b50c5a45ad034518828c2)] ?_
  decide +kernel

theorem step159327 : Forces 17 181 18 [1,3,0,14,0,11,12,9,16,10,17,6,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step159328 : Forces 17 181 18 [1,3,0,14,0,11,12,9,16,10,0,6,17,8,5,2] [] Required := by
  refine collision 5 8 12 16 32 ?_
  decide +kernel

theorem step134486 : Forces 17 181 17 [1,3,0,14,0,11,12,9,16,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step159324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159325⟩, True.intro⟩, step159326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159327⟩, True.intro⟩, step159328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134487 : Forces 17 181 17 [1,3,0,14,0,11,12,9,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step134488 : Forces 17 181 17 [1,3,0,14,0,11,12,9,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106833 : Forces 17 181 16 [1,3,0,14,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134484⟩, True.intro⟩, step134485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134486⟩, True.intro⟩, step134487⟩, True.intro⟩, step134488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86802 : Forces 17 181 15 [1,3,0,14,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106833
  decide +kernel

theorem step86803 : Forces 17 181 15 [1,3,0,0,14,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step86804 : Forces 17 181 15 [1,3,0,0,0,11,12,9,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step86805 : Forces 17 181 15 [1,3,0,0,0,11,12,9,0,10,14,6,0,8,5,2] [] Required := by
  refine priced 10005 [(99,p 0x2141ac20d5906a8c98940b49c524c4d134618830c2),(98,p 0x2141ac20d58e6a8c98940b49c524c4cf34618830c2),(296,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(98,p 0x2141ac20d58d6a8c98940b49c524c44f34618830c2),(99,p 0x2141ac20d58d6a8c98940a49c524c44f34518828c2),(640,p 0xd6b44a522c91c318818c2),(493,p 0x2108)] ?_
  decide +kernel

theorem step86806 : Forces 17 181 15 [1,3,0,0,0,11,12,9,0,10,0,6,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step71159 : Forces 17 181 14 [1,3,0,0,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86801⟩, step86802⟩, step86803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86804⟩, True.intro⟩, step86805⟩, True.intro⟩, step86806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51845 : Forces 17 181 13 [1,3,0,0,0,11,12,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71159
  decide +kernel

theorem step51846 : Forces 17 181 13 [1,3,0,0,0,11,0,9,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x42835884d5a862d231682e51cc4cf34618830c2),(87,p 0x4283587cd5a862d231682a51cc44f34618830c2),(258,p 0x42835874d5a862d231682a51cc44f34518828c2),(259,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(172,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(259,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step51847 : Forces 17 181 13 [1,3,0,0,0,11,0,9,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10006 [(33,p 0x42835841ab20d51b31283259cc4d134618830c2),(266,p 0x42835841ab1ed51931282e51cc4d134618830c2),(99,p 0x42835841ab1ed51931282e51cc45134618830c2),(299,p 0x42835841ab1ad51931282e51cc44f34618830c2),(82,p 0x6b5a25292239cc2c91c318818c2),(83,p 0x25292239cc2c91c318818c2),(83,p 0x94a439ce2c91c318818c2),(299,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step51848 : Forces 17 181 13 [1,3,0,0,0,11,0,9,0,10,0,6,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28437 : Forces 17 181 12 [1,3,0,0,0,11,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51842⟩, step51843⟩, step51844⟩, True.intro⟩, step51845⟩, True.intro⟩, step51846⟩, True.intro⟩, step51847⟩, True.intro⟩, step51848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51849 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51850 : Forces 17 181 13 [1,3,12,0,0,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step86807 : Forces 17 181 15 [1,3,0,12,0,0,11,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step86808 : Forces 17 181 15 [1,3,14,12,0,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac3662d464a4a0524e4d118a40a51852882942),(2,p 0xd6b462d625291a294a)] ?_
  decide +kernel

theorem step86809 : Forces 17 181 15 [1,3,0,12,14,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(99,p 0x2141ac4272d464c4a0624e54931441883c718838c2),(541,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(296,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(148,p 0x18b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step134489 : Forces 17 181 17 [1,3,0,12,0,14,11,9,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134490 : Forces 17 181 17 [1,3,16,12,0,14,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step134491 : Forces 17 181 17 [1,3,0,12,16,14,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134492 : Forces 17 181 17 [1,3,0,12,0,14,11,9,16,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step134493 : Forces 17 181 17 [1,3,0,12,0,14,11,9,0,10,16,6,0,8,5,2] [] Required := by
  refine priced 9999 [(362,p 0x10a0d6106ac735464c4a0624e292622414834618830c2),(290,p 0x10a0d6106ac735464c4a05a4e292622414834618830c2),(145,p 0x2139ac2a525025271a294824418820c2),(435,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step134494 : Forces 17 181 17 [1,3,0,12,0,14,11,9,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106834 : Forces 17 181 16 [1,3,0,12,0,14,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134490⟩, True.intro⟩, step134491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134492⟩, True.intro⟩, step134493⟩, True.intro⟩, step134494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86810 : Forces 17 181 15 [1,3,0,12,0,14,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106834
  decide +kernel

theorem step86811 : Forces 17 181 15 [1,3,0,12,0,0,11,9,14,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(926,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(185,p 0x8506b0d98b50c5a489a294824418820c2),(185,p 0x316b1e294a1c318818c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step86812 : Forces 17 181 15 [1,3,0,12,0,0,11,9,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step86813 : Forces 17 181 15 [1,3,0,12,0,0,11,9,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step71160 : Forces 17 181 14 [1,3,0,12,0,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86808⟩, True.intro⟩, step86809⟩, step86810⟩, True.intro⟩, True.intro⟩, step86811⟩, True.intro⟩, step86812⟩, True.intro⟩, step86813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51851 : Forces 17 181 13 [1,3,0,12,0,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71160
  decide +kernel

theorem step51852 : Forces 17 181 13 [1,3,0,0,12,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(361,p 0x42835884e5a8c98940b49ca92629134618830c2),(201,p 0x4283587cd5a8c96940a49c990628f2c518828c2),(281,p 0x4283586cc5a8c94940a49c990628d2c518828c2),(402,p 0x5ad625290c63091c318818c2),(120,p 0x631818c6)] ?_
  decide +kernel

theorem step86814 : Forces 17 181 15 [1,3,0,0,0,12,11,9,0,10,0,6,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step86815 : Forces 17 181 15 [1,3,14,0,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step134495 : Forces 17 181 17 [1,3,0,14,0,12,11,9,0,10,0,6,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step134496 : Forces 17 181 17 [1,3,16,14,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step134497 : Forces 17 181 17 [1,3,0,14,16,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(161,p 0x8506b109cb519312816938a4984a4a34618830c2),(323,p 0x8506b109ab519312816938a4984a4a34618830c2),(161,p 0x42835884d5a8c98940a49c524c34618830c2),(161,p 0x4283586cc5a8b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step134498 : Forces 17 181 17 [1,3,0,14,0,12,11,9,16,10,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(385,p 0x42835874d5a862d231682239482c518828c2),(512,p 0x4283586cc5a862d22d682239482c518828c2),(129,p 0x2141ac3662d431691e314824418820c2),(384,p 0xc5ac294a1c318818c2)] ?_
  decide +kernel

theorem step134499 : Forces 17 181 17 [1,3,0,14,0,12,11,9,0,10,16,6,0,8,5,2] [] Required := by
  refine collision 5 8 9 12 32 ?_
  decide +kernel

theorem step134500 : Forces 17 181 17 [1,3,0,14,0,12,11,9,0,10,0,6,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad464c4a05a4e292626394834618830c2),(4,p 0x426ad464b4a05a4e292622394834618830c2),(12,p 0x3a6ad464b4a0524e252622394834518828c2),(8,p 0x19316a2e525025271e294824418820c2),(4,p 0xc96b50a4a4314a1c318818c2),(2,p 0x16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step106835 : Forces 17 181 16 [1,3,0,14,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step134495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134496⟩, True.intro⟩, step134497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134498⟩, True.intro⟩, step134499⟩, True.intro⟩, step134500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86816 : Forces 17 181 15 [1,3,0,14,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step106835
  decide +kernel

theorem step86817 : Forces 17 181 15 [1,3,0,0,14,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10005 [(541,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(270,p 0x10a0d61b316a325250292712930d2c518828c2),(1081,p 0x18c6)] ?_
  decide +kernel

theorem step86818 : Forces 17 181 15 [1,3,0,0,0,12,11,9,14,10,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step86819 : Forces 17 181 15 [1,3,0,0,0,12,11,9,0,10,14,6,0,8,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step86820 : Forces 17 181 15 [1,3,0,0,0,12,11,9,0,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step71161 : Forces 17 181 14 [1,3,0,0,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step86814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step86815⟩, step86816⟩, step86817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86818⟩, True.intro⟩, step86819⟩, True.intro⟩, step86820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51853 : Forces 17 181 13 [1,3,0,0,0,12,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step71161
  decide +kernel

theorem step51854 : Forces 17 181 13 [1,3,0,0,0,0,11,9,12,10,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(94,p 0x42835874d5a862d2316818b3954cf2c518828c2),(282,p 0x42835874d5a862d2316816b3954cf2c518828c2),(93,p 0x2141ac3662d4316916b4154cf2c518828c2),(94,p 0x2141ac3662d4316916b41544f2c518828c2),(282,p 0x2141ac3662d4316916b41344d2c518828c2),(282,p 0x109ad619316a16b4913cb24418820c2),(235,p 0x35ad16b58d2c91c318818c2)] ?_
  decide +kernel

theorem step51855 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 10003 [(222,p 0x42835841ab20d51931281893954d134618830c2),(222,p 0x42835841ab20d519312818939545134618830c2),(223,p 0x42835841ab1ad519312816939544f34618830c2),(666,p 0x12948d2c91c318818c2)] ?_
  decide +kernel

theorem step51856 : Forces 17 181 13 [1,3,0,0,0,0,11,9,0,10,0,6,12,8,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step28438 : Forces 17 181 12 [1,3,0,0,0,0,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step51849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51850⟩, step51851⟩, step51852⟩, step51853⟩, True.intro⟩, True.intro⟩, step51854⟩, True.intro⟩, step51855⟩, True.intro⟩, step51856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28439 : Forces 17 181 12 [1,3,0,0,0,0,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine priced 10002 [(325,p 0x8506b109ab50c5a462d05d54cf34618830c2),(65,p 0x8506b0d98b50c5a462d055544f34518828c2),(86,p 0x8506b0d98b50c5a462d055344d2c518828c2),(347,p 0x8506b0d98b50c5a462d05533cd2c518828c2),(64,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(22,p 0x4283586cc5a85ad25533cb24418820c2),(65,p 0x42835864c5a85ad25533cb24418820c2),(152,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step28440 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(290,p 0x8506b0835641aa3262506554d134618830c2),(72,p 0x8506b0835641aa32625065545134618830c2),(290,p 0x8506b0835635aa3262505d544f34618830c2),(145,p 0x1b35ac2a4a5044f34b24418820c2),(145,p 0xd6b44a5244d2c91c318818c2),(145,p 0x4a5244d2c91c318818c2),(145,p 0x4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28441 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step11380 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step28433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28434⟩, step28435⟩, step28436⟩, step28437⟩, step28438⟩, True.intro⟩, step28439⟩, True.intro⟩, step28440⟩, True.intro⟩, step28441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11381 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 9999 [(183,p 0x10a0d6106aceb262505d54d134618830c2),(19,p 0x10a0d6106aceb262505d345134618830c2),(146,p 0x10a0d6106acdb262505d345134618830c2),(184,p 0x10a0d6106acdb262505d344f34618830c2),(201,p 0x10a0d6106acdb262505d344f2c518828c2),(110,p 0xd6b4ba64a5044f2c91c318818c2),(156,p 0x35ad2e4a5244d2c91c318818c2),(9,p 0x2e4a5244d2c91c318818c2),(110,p 0x2a4a5244d2c91c318818c2),(156,p 0x2a4a523cd2c91c318818c2),(183,p 0x12948f18c61218c6)] ?_
  decide +kernel

theorem step11382 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db262505d54cf34618830c2),(4,p 0x42db25a505d544f34618830c2),(12,p 0x3adb25a5055344f34518828c2),(8,p 0x32cae52504d13cb24418820c2),(4,p 0xcae525244f3491c318818c2),(2,p 0xbaa4a523cd2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
