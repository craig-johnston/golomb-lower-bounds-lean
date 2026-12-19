import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16390 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step16391 : Forces 17 181 12 [1,3,11,0,0,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step16392 : Forces 17 181 12 [1,3,0,11,0,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(370,p 0x8506b109cb51931282eaa2414834618830c2),(371,p 0x8506b0d98b5192d282a9a239482c518828c2),(185,p 0x84d6b0c98b51529282289a294824418820c2),(185,p 0x74d6b0c98b51529282289a294824418820c2)] ?_
  decide +kernel

theorem step33838 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282ea92628f34618830c2),(4,p 0x8506b109ab5192d282ea90628f34618830c2),(12,p 0x8506b0e9ab5192d282a990628f34518828c2),(8,p 0x84d6b0c98b51729282688e628b24418820c2),(4,p 0x35ad325ad429292278c62891c318818c2),(2,p 0x35ad16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step33839 : Forces 17 181 13 [1,3,12,0,11,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step33840 : Forces 17 181 13 [1,3,0,12,11,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(227,p 0x42835874d5a8c989417548314418834618830c2),(682,p 0x42835874d5a8c9694154c8314398834518828c2),(227,p 0x5cb5a84a521ce70e18c4)] ?_
  decide +kernel

theorem step74634 : Forces 17 181 15 [1,3,0,0,11,12,0,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step74635 : Forces 17 181 15 [1,3,14,0,11,12,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(455,p 0x2141ac3e72d464c4a0a94730839478c41862083102),(454,p 0x2141ac3662d464b4a0a90730839468a41852082902),(455,p 0x16b5894a439ce),(909,p 0x39ce)] ?_
  decide +kernel

theorem step74636 : Forces 17 181 15 [1,3,0,14,11,12,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 42 [(1,p 0x2141ac3a6ad464c4a0a94730839441c834618830c2),(2,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(1,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step74637 : Forces 17 181 15 [1,3,0,0,11,12,14,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4282d464c4a05a4e29261492913c618830c2),(1,p 0x10a0d61b316a325a50292712930f2c518828c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step74638 : Forces 17 181 15 [1,3,0,0,11,12,0,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(421,p 0x2141ac426ad4316918b41728e612728f34618830c2),(211,p 0x2141ac3a6ad4316916b41528e610728f34518828c2),(210,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(316,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step74639 : Forces 17 181 15 [1,3,0,0,11,12,0,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step74640 : Forces 17 181 15 [1,3,0,0,11,12,0,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step58015 : Forces 17 181 14 [1,3,0,0,11,12,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74635⟩, step74636⟩, True.intro⟩, True.intro⟩, step74637⟩, True.intro⟩, step74638⟩, True.intro⟩, step74639⟩, True.intro⟩, step74640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33841 : Forces 17 181 13 [1,3,0,0,11,12,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58015
  decide +kernel

theorem step33842 : Forces 17 181 13 [1,3,0,0,11,0,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(196,p 0x4283588505a8c98940c49ca9462913c718838c2),(98,p 0x4283588505a8c98940c49ca94629134618830c2),(588,p 0x4283586cc5a8c96940a49c890628d2c518828c2),(589,p 0x631818c6)] ?_
  decide +kernel

theorem step33843 : Forces 17 181 13 [1,3,0,0,11,0,0,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(331,p 0x42835884d5a862d231682ea92628f34618830c2),(95,p 0x42835874d5a862d231682aa92628f34518828c2),(79,p 0x42835874d5a862d22d682aa92628f34518828c2),(47,p 0x42835874d5a862d22d682a990628f34518828c2),(95,p 0x42835874d5a862d22d682a990628d2c518828c2),(174,p 0x4283586cc5a862d22d682a990628d2c518828c2),(63,p 0x42735864c5a862d22d682a88e628d2c518828c2),(276,p 0x1ad68b5ac78c63091c318818c2)] ?_
  decide +kernel

theorem step33844 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 10002 [(377,p 0x42835841ab1cd519312832a92629134618830c2),(378,p 0x42835839ab1ad5192d282a990628f34518828c2),(566,p 0x1ad6894a478c63091c318818c2)] ?_
  decide +kernel

theorem step33845 : Forces 17 181 13 [1,3,0,0,11,0,0,10,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282ea92628f34618830c2),(4,p 0x109ab5192d282ea90628f34618830c2),(12,p 0xe9ab5192d282a990628f34518828c2),(8,p 0xc98b51729282688e628b24418820c2),(4,p 0x325ad429292278c62891c318818c2),(2,p 0x16b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step16393 : Forces 17 181 12 [1,3,0,0,11,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33839⟩, step33840⟩, True.intro⟩, step33841⟩, step33842⟩, True.intro⟩, step33843⟩, True.intro⟩, step33844⟩, True.intro⟩, step33845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33846 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step33847 : Forces 17 181 13 [1,3,12,0,0,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step33848 : Forces 17 181 13 [1,3,0,12,0,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(451,p 0x4283587ce5a8c98941728e622414834618830c2),(20,p 0x42835874d5a8c98941528e622414834618830c2),(19,p 0x42835874d5a8c96941528e622394834618830c2),(39,p 0x42835874d5a8c96941524e622394834518828c2),(20,p 0x4283586cc5a8c96941524e622394834518828c2),(373,p 0x42735864c5a8b94941320e61e314824418820c2),(215,p 0x3e6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step74641 : Forces 17 181 15 [1,3,0,0,12,11,0,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step118421 : Forces 17 181 17 [1,3,14,0,12,11,0,10,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step118422 : Forces 17 181 17 [1,3,14,16,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step176698 : Forces 17 181 20 [1,3,14,0,12,11,16,10,0,5,0,9,0,7,6,2] [19] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step176699 : Forces 17 181 20 [1,3,14,19,12,11,16,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 37 ?_
  decide +kernel

theorem step177683 : Forces 17 181 21 [1,3,14,0,12,11,16,10,19,5,0,9,0,7,6,2] [20] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step177684 : Forces 17 181 21 [1,3,14,20,12,11,16,10,19,5,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 7 10 34 ?_
  decide +kernel

theorem step177685 : Forces 17 181 21 [1,3,14,0,12,11,16,10,19,5,20,9,0,7,6,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177686 : Forces 17 181 21 [1,3,14,0,12,11,16,10,19,5,0,9,20,7,6,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step176700 : Forces 17 181 20 [1,3,14,0,12,11,16,10,19,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step177683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177685⟩, True.intro⟩, step177686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176701 : Forces 17 181 20 [1,3,14,0,12,11,16,10,0,5,19,9,0,7,6,2] [] Required := by
  refine priced 13 [(1,p 0x4283583dab1cd519312814938a49878c41862083102)] ?_
  decide +kernel

theorem step176702 : Forces 17 181 20 [1,3,14,0,12,11,16,10,0,5,0,9,19,7,6,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step170156 : Forces 17 181 19 [1,3,14,0,12,11,16,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step176698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176700⟩, True.intro⟩, step176701⟩, True.intro⟩, step176702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149238 : Forces 17 181 18 [1,3,14,0,12,11,16,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 0 3 ?_ step170156
  decide +kernel

theorem step118423 : Forces 17 181 17 [1,3,14,0,12,11,16,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 1 3 ?_ step149238
  decide +kernel

theorem step118424 : Forces 17 181 17 [1,3,14,0,12,11,0,10,16,5,0,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step118425 : Forces 17 181 17 [1,3,14,0,12,11,0,10,0,5,16,9,0,7,6,2] [] Required := by
  refine priced 10003 [(741,p 0x10a0d60f6ac735464c4a0a94730839478c41862083102),(370,p 0x35ad2a4a504473982108),(741,p 0x39ce)] ?_
  decide +kernel

theorem step118426 : Forces 17 181 17 [1,3,14,0,12,11,0,10,0,5,0,9,16,7,6,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step93815 : Forces 17 181 16 [1,3,14,0,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118422⟩, True.intro⟩, True.intro⟩, step118423⟩, True.intro⟩, step118424⟩, True.intro⟩, step118425⟩, True.intro⟩, step118426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74642 : Forces 17 181 15 [1,3,14,0,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93815
  decide +kernel

theorem step74643 : Forces 17 181 15 [1,3,0,14,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 42 [(1,p 0x2141ac3a6ad464c4a0a94730839441c834618830c2),(2,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(1,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step74644 : Forces 17 181 15 [1,3,0,0,12,11,14,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4282d464c4a05a4e29261492913c618830c2),(1,p 0x10a0d61b316a325a50292712930f2c518828c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step74645 : Forces 17 181 15 [1,3,0,0,12,11,0,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(421,p 0x2141ac426ad4316918b41728e612728f34618830c2),(211,p 0x2141ac3a6ad4316916b41528e610728f34518828c2),(210,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(316,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step74646 : Forces 17 181 15 [1,3,0,0,12,11,0,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step74647 : Forces 17 181 15 [1,3,0,0,12,11,0,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step58016 : Forces 17 181 14 [1,3,0,0,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74642⟩, step74643⟩, True.intro⟩, True.intro⟩, step74644⟩, True.intro⟩, step74645⟩, True.intro⟩, step74646⟩, True.intro⟩, step74647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33849 : Forces 17 181 13 [1,3,0,0,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58016
  decide +kernel

theorem step74648 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74649 : Forces 17 181 15 [1,3,14,0,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x84e6b0c98b51529281e58841842082102),(1428,p 0x35ad2e5ad429291a2108),(1429,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118427 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118428 : Forces 17 181 17 [1,3,16,14,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118429 : Forces 17 181 17 [1,3,0,14,16,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118430 : Forces 17 181 17 [1,3,0,14,0,11,12,10,16,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(192,p 0x10a0d621416a1ab48c5a062ce2d662a41483c718838c2),(449,p 0x4283586cc5a862d22d681e39482c518828c2),(385,p 0x2139ac3262d42d691e314824418820c2),(128,p 0x1d35ac3262d42d691a294824418820c2)] ?_
  decide +kernel

theorem step118431 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,5,16,9,0,7,6,2] [] Required := by
  refine priced 9999 [(238,p 0x10a0d6106ac83546cc4a0624e2d262641483c718838c2),(357,p 0x10a0d6106ac7b5464c4a05a4e292622414834618830c2),(595,p 0x1ad68a4a4294a1c318818c2),(120,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step118432 : Forces 17 181 17 [1,3,0,14,0,11,12,10,0,5,0,9,16,7,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step93816 : Forces 17 181 16 [1,3,0,14,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118428⟩, True.intro⟩, step118429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118430⟩, True.intro⟩, step118431⟩, True.intro⟩, step118432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74650 : Forces 17 181 15 [1,3,0,14,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93816
  decide +kernel

theorem step118433 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step149239 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,5,0,9,0,7,6,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step149240 : Forces 17 181 18 [1,3,16,17,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 33 ?_
  decide +kernel

theorem step149241 : Forces 17 181 18 [1,3,16,0,14,11,12,10,17,5,0,9,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step149242 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,5,17,9,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step149243 : Forces 17 181 18 [1,3,16,0,14,11,12,10,0,5,0,9,17,7,6,2] [] Required := by
  refine collision 5 8 11 14 33 ?_
  decide +kernel

theorem step118434 : Forces 17 181 17 [1,3,16,0,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step149239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149241⟩, True.intro⟩, step149242⟩, True.intro⟩, step149243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118435 : Forces 17 181 17 [1,3,0,16,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118436 : Forces 17 181 17 [1,3,0,0,14,11,12,10,16,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(449,p 0x4283588505a862d2316816b3913c618830c2),(256,p 0x2141ac3662d4316916b40f34518828c2),(64,p 0x10a0d619316a16b48d2c418820c2)] ?_
  decide +kernel

theorem step118437 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,5,16,9,0,7,6,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step118438 : Forces 17 181 17 [1,3,0,0,14,11,12,10,0,5,0,9,16,7,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step93817 : Forces 17 181 16 [1,3,0,0,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118434⟩, step118435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118436⟩, True.intro⟩, step118437⟩, True.intro⟩, step118438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74651 : Forces 17 181 15 [1,3,0,0,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93817
  decide +kernel

theorem step74652 : Forces 17 181 15 [1,3,0,0,0,11,12,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step74653 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step74654 : Forces 17 181 15 [1,3,0,0,0,11,12,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step58017 : Forces 17 181 14 [1,3,0,0,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74649⟩, step74650⟩, step74651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74652⟩, True.intro⟩, step74653⟩, True.intro⟩, step74654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33850 : Forces 17 181 13 [1,3,0,0,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58017
  decide +kernel

theorem step33851 : Forces 17 181 13 [1,3,0,0,0,11,0,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(260,p 0x42835874d5a862d231682a51cc44f34618830c2),(649,p 0x42835874d5a862d231682a51cc44d34518828c2),(130,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step33852 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 9999 [(213,p 0x42835841ab20d51931282e51cc4d134618830c2),(213,p 0x42835841ab20d51931282e51cc45134618830c2),(212,p 0x42835841ab1ad51931282e51cc44f34618830c2),(426,p 0x1ad69525282239cc34924318818c2),(213,p 0x94a441ce2c91c318818c2)] ?_
  decide +kernel

theorem step33853 : Forces 17 181 13 [1,3,0,0,0,11,0,10,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step16394 : Forces 17 181 12 [1,3,0,0,0,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33847⟩, step33848⟩, step33849⟩, True.intro⟩, step33850⟩, True.intro⟩, step33851⟩, True.intro⟩, step33852⟩, True.intro⟩, step33853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33854 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step33855 : Forces 17 181 13 [1,3,12,0,0,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step33856 : Forces 17 181 13 [1,3,0,12,0,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(370,p 0x42835884e5a8c98940b49caa2414834618830c2),(371,p 0x4283586cc5a8c96940a49c9a239482c518828c2),(370,p 0x1f35ac3262d454a4a089a294824418820c2)] ?_
  decide +kernel

theorem step74655 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49ca92628f34618830c2),(4,p 0x42835884d5a8c96940b49ca90628f34618830c2),(12,p 0x42835874d5a8c96940a49c990628f34518828c2),(8,p 0x426b5864c5a8b94940949c88e628b24418820c2),(4,p 0xd6b4c96b50a4a478c62891c318818c2),(2,p 0xd6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step74656 : Forces 17 181 15 [1,3,14,0,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(357,p 0x2141ac3a6ad464b4a0524e4c831468a41852082902),(357,p 0x2141ac3662d464b4a0524e4c831468a41852082902),(357,p 0x2141ac3262d45ca4a0524e44831468a41852082902),(358,p 0x2d6b1294863182108),(1428,p 0xb5ac318c)] ?_
  decide +kernel

theorem step74657 : Forces 17 181 15 [1,3,0,14,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d464b4a0524e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step74658 : Forces 17 181 15 [1,3,0,0,12,14,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4282d464c4a05a4e29261492913c618830c2),(1,p 0x10a0d61b316a325a50292712930f2c518828c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step74659 : Forces 17 181 15 [1,3,0,0,12,0,11,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(149,p 0x2141ac3a6ad4316918b40b59ca92628f34518828c2),(150,p 0x2141ac3a6ad4316918b40b59ca92628f2c518828c2),(149,p 0x10a0d61d356a18b48b5a0a90628f2c518828c2),(149,p 0x10a0d61b316a18b48b5a0990628f2c518828c2),(746,p 0x84d6b0c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step74660 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d58f6a8c98940c49ca92629134618830c2),(3,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step74661 : Forces 17 181 15 [1,3,0,0,12,0,11,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58018 : Forces 17 181 14 [1,3,0,0,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74656⟩, step74657⟩, True.intro⟩, step74658⟩, True.intro⟩, True.intro⟩, step74659⟩, True.intro⟩, step74660⟩, True.intro⟩, step74661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33857 : Forces 17 181 13 [1,3,0,0,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58018
  decide +kernel

theorem step74662 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step74663 : Forces 17 181 15 [1,3,14,0,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x84e6b0c98b51529281e58841842082102),(1428,p 0x35ad2e5ad429291a2108),(1429,p 0x5ad62529162108)] ?_
  decide +kernel

theorem step118439 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,5,0,9,0,7,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step118440 : Forces 17 181 17 [1,3,16,14,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step118441 : Forces 17 181 17 [1,3,0,14,16,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(321,p 0x8506b10a0b519312818938a498524a3c718838c2),(320,p 0x42835874d5a8c96940a49c524c34618830c2),(64,p 0x4283586cc5a8c96940a49c524c2c518828c2),(128,p 0x2139ac3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step118442 : Forces 17 181 17 [1,3,0,14,0,12,11,10,16,5,0,9,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118443 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,5,16,9,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step118444 : Forces 17 181 17 [1,3,0,14,0,12,11,10,0,5,0,9,16,7,6,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step93818 : Forces 17 181 16 [1,3,0,14,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step118439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118440⟩, True.intro⟩, step118441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118442⟩, True.intro⟩, step118443⟩, True.intro⟩, step118444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74664 : Forces 17 181 15 [1,3,0,14,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 16 ?_ step93818
  decide +kernel

theorem step74665 : Forces 17 181 15 [1,3,0,0,14,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(174,p 0x2141ac4282d46cc4a0624e2d261492913c718838c2),(244,p 0x2141ac4282d464c4a0624e29261492913c718838c2),(70,p 0x10a0d61b316a325a50292714930f2c518828c2),(313,p 0x8506b0c98b517292814938d2c418820c2),(906,p 0x18c6)] ?_
  decide +kernel

theorem step74666 : Forces 17 181 15 [1,3,0,0,0,12,11,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 999999 [(7092,p 0x2141ac4282d4356918b40c59c5acc55144718838c2),(5656,p 0x10a0d621416a18b48c5a05ace5513c618830c2),(11581,p 0x10a0d61d396a18b48c5a05ace44f34618830c2),(90,p 0x8506b0e9ab50c5a45ad044f34618830c2),(30344,p 0x8506b0e9ab50c5a45ad044f34518828c2),(10503,p 0x8506b0d9ab50c5a45ad044d34518828c2),(6015,p 0x42835864c5a85ad23cb24418820c2),(30254,p 0x426b5864c5a85ad23cb24418820c2),(10773,p 0x35ad2e5ad43491c318818c2),(4848,p 0x2e5ad42c91c318818c2)] ?_
  decide +kernel

theorem step74667 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step74668 : Forces 17 181 15 [1,3,0,0,0,12,11,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step58019 : Forces 17 181 14 [1,3,0,0,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step74662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74663⟩, step74664⟩, step74665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74666⟩, True.intro⟩, step74667⟩, True.intro⟩, step74668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33858 : Forces 17 181 13 [1,3,0,0,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 13 15 ?_ step58019
  decide +kernel

theorem step33859 : Forces 17 181 13 [1,3,0,0,0,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 34 [(1,p 0x42835884d5a862d2316816b3954cf34618830c2),(1,p 0x2141ac3a6ad4316916b41344f34518828c2),(2,p 0x109ad619316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step33860 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step33861 : Forces 17 181 13 [1,3,0,0,0,0,11,10,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step16395 : Forces 17 181 12 [1,3,0,0,0,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step33854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33855⟩, step33856⟩, step33857⟩, step33858⟩, True.intro⟩, True.intro⟩, step33859⟩, True.intro⟩, step33860⟩, True.intro⟩, step33861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16396 : Forces 17 181 12 [1,3,0,0,0,0,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 5002 [(435,p 0x8506b0e9ab50c5a462d055544f34518828c2),(217,p 0xd6b45ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step16397 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 9998 [(571,p 0x8506b0835641aa32625065545134618830c2),(572,p 0xd6b4525244f34b24318818c2),(286,p 0xd6b44a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step16398 : Forces 17 181 12 [1,3,0,0,0,0,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step6300 : Forces 17 181 11 [1,3,0,0,0,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step16390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16391⟩, step16392⟩, step16393⟩, step16394⟩, step16395⟩, True.intro⟩, step16396⟩, True.intro⟩, step16397⟩, True.intro⟩, step16398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6301 : Forces 17 181 11 [1,3,0,0,0,0,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 8 10 13 16 15 ?_
  decide +kernel

theorem step6302 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 9 11 13 16 15 ?_
  decide +kernel

theorem step6303 : Forces 17 181 11 [1,3,0,0,0,0,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 282 [(4,p 0x426ad46595d54cf34618830c2),(4,p 0x426ad46575d544f34618830c2),(12,p 0x3a6ad465755344f34518828c2),(8,p 0x3262d45d54d13cb24418820c2),(4,p 0x325ad455144f3491c318818c2),(2,p 0x5ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step2746 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine priced 10000 [(148,p 0x10c282d46595d54cf34618830c2),(51,p 0x10c26ad46575d544f34618830c2),(100,p 0x10be62d46575d344f34518828c2),(244,p 0x10ba62d465755344f34518828c2),(99,p 0x10ba62d465755344f2c518828c2),(300,p 0xeb262d45d54d13cd24418820c2),(191,p 0xcb25ad455344f34b24318818c2),(4,p 0xcb25ad455344f34b1c318818c2),(4,p 0xcb25ad455144f34b1c318818c2),(144,p 0xcb25ad455144f3491c318818c2),(78,p 0x325ad64d13cd2c91c318818c2),(27,p 0x64b5ac9a279a59218c6)] ?_
  decide +kernel

theorem step579 : Forces 17 181 7 [1,3,0,0,0,0,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 282 [(4,p 0x430c30a0c59b6595d54cf34618830c2),(4,p 0x430c30a0c59b6575d544f34618830c2),(12,p 0x430c309cc59b65755344f34518828c2),(8,p 0x430c2d98c5995d54d13cb24418820c2),(4,p 0x430b6c98c59755144f3491c318818c2),(2,p 0x10c2d98c6154d13cd2c91c318818c2),(17,p 0x83de)] ?_
  decide +kernel

theorem step580 : Forces 17 181 7 [1,3,6,0,0,0,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(41,p 0x2186185062ceb6caeba688e41872083902),(81,p 0x2186185062ceb6caeba678e41872083902),(245,p 0x2186185062cdb2cae9a278c41862083102),(82,p 0x2186185062cdb2bae9a278c41862083102),(41,p 0x218616cd62ccaeaa689e58a41852082902),(408,p 0x218616cd62ccaeaa689e58a41842082102),(204,p 0x2185d64c62cbaa9a279a48841842082102),(82,p 0x8616d9318b2e9a689e6922106),(734,p 0x2175b318c2a9a279a294a)] ?_
  decide +kernel

theorem step581 : Forces 17 181 7 [1,3,0,6,0,0,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(83,p 0x2186185062d0b6caeba641483c718838c2),(84,p 0x2186185062ceb2caeaa2414834618830c2),(41,p 0x2186185062cdb2caeaa2414834618830c2),(167,p 0x2186185062cdb2baeaa2414834618830c2),(42,p 0x2186185062cdb2baeaa2394834618830c2),(62,p 0x2186184e62ccb2baa99e39482c518828c2),(229,p 0x2186184d62ccb2baa99e39482c518828c2),(146,p 0x2186174c62ccaeaa689e314824418820c2),(21,p 0x218616cc62ccaeaa689a314824418820c2),(21,p 0x218616cc62ccaeaa289a314824418820c2),(21,p 0x218616cc62ccae9a289a294824418820c2),(146,p 0x2185d64c62cbaa9a2796294824418820c2)] ?_
  decide +kernel

theorem step582 : Forces 17 181 7 [1,3,0,0,6,0,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(47,p 0x2186185062d0bacb2b9662913c718838c2),(54,p 0x2186185062ceb2caea92628f3c618830c2),(93,p 0x2186185062ceb2bae992628f3c618830c2),(106,p 0x2186185062ceb2bae992628f34618830c2),(201,p 0x2186185062cdb2bae992628f34618830c2),(64,p 0x2186185062cdb2bae992628f2c518828c2),(108,p 0x2186174d62ccb2baa890628d2c518828c2),(149,p 0x2186174d62ccaebaa890628d2c518828c2),(101,p 0x2185d64c62cbae9a278c628b1c318818c2),(170,p 0x8616cc630ba689e318c1c318818c2),(69,p 0x84e73839ce)] ?_
  decide +kernel

theorem step583 : Forces 17 181 7 [1,3,0,0,0,6,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(60,p 0x2186185062ceb6cae59cc4d13c718838c2),(60,p 0x2186185062ceb2cae59cc4cf34618830c2),(59,p 0x2186185062cdb2cae51cc44f34618830c2),(467,p 0x2186185062cdb2bae51cc44f34618830c2),(179,p 0x218616cc62ccaeaa641cc3cb24418820c2),(36,p 0x2185d64c62cbae9a239cc34924418820c2),(96,p 0x2185d64c62cbaa9a239cc34924318818c2),(36,p 0x2185d64c62cba69a239cc3491c318818c2),(96,p 0x2185d64c62cba699e39cc3491c318818c2)] ?_
  decide +kernel

end Pure17L181
