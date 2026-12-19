import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80792 : Forces 17 181 15 [1,3,9,0,0,10,0,6,0,8,0,11,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step80793 : Forces 17 181 15 [1,3,9,14,0,10,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step101082 : Forces 17 181 16 [1,3,9,0,14,10,0,6,0,8,0,11,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a0b94730939478c41862083102),(4,p 0x86141ac426ad464b4a0b94730839478c41862083102),(12,p 0x86141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x86135ac3262d45ca4a0990730739458841842082102),(4,p 0x426b5a64b5a852524473982108),(2,p 0x426b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step101083 : Forces 17 181 16 [1,3,9,15,14,10,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step127688 : Forces 17 181 17 [1,3,9,0,14,10,15,6,0,8,0,11,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step127689 : Forces 17 181 17 [1,3,9,16,14,10,15,6,0,8,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step127690 : Forces 17 181 17 [1,3,9,0,14,10,15,6,16,8,0,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step127691 : Forces 17 181 17 [1,3,9,0,14,10,15,6,0,8,16,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127692 : Forces 17 181 17 [1,3,9,0,14,10,15,6,0,8,0,11,16,0,5,2] [] Required := by
  refine priced 10002 [(134,p 0x2141cd20e621416a366a50312716930a49489041882084102),(806,p 0x10a0e690730d9ab5172d2814938949868a41852082902),(67,p 0x41ce325ad45494a02108),(537,p 0xe7385ad6)] ?_
  decide +kernel

theorem step127693 : Forces 17 181 17 [1,3,9,0,14,10,15,6,0,8,0,11,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step101084 : Forces 17 181 16 [1,3,9,0,14,10,15,6,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step127688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127690⟩, True.intro⟩, step127691⟩, True.intro⟩, step127692⟩, step127693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101085 : Forces 17 181 16 [1,3,9,0,14,10,0,6,15,8,0,11,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x430a0d61b356a18b48b5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step101086 : Forces 17 181 16 [1,3,9,0,14,10,0,6,0,8,15,11,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x430a0d60e6ac6b5464c4a0a94730839468c41862083102),(834,p 0x74d6b439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step101087 : Forces 17 181 16 [1,3,9,0,14,10,0,6,0,8,0,11,15,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x42839a41cc426ad464c4a0a94730939478c41862083102),(454,p 0x42839a41cc366ad45cb4a0a92730839468a41852082902),(455,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step127694 : Forces 17 181 17 [1,3,9,0,14,10,0,6,0,8,0,11,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127695 : Forces 17 181 17 [1,3,9,16,14,10,0,6,0,8,0,11,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step127696 : Forces 17 181 17 [1,3,9,0,14,10,16,6,0,8,0,11,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127697 : Forces 17 181 17 [1,3,9,0,14,10,0,6,16,8,0,11,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127698 : Forces 17 181 17 [1,3,9,0,14,10,0,6,0,8,16,11,0,15,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127699 : Forces 17 181 17 [1,3,9,0,14,10,0,6,0,8,0,11,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step101088 : Forces 17 181 16 [1,3,9,0,14,10,0,6,0,8,0,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step127694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127695⟩, True.intro⟩, True.intro⟩, step127696⟩, True.intro⟩, step127697⟩, True.intro⟩, step127698⟩, True.intro⟩, step127699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80794 : Forces 17 181 15 [1,3,9,0,14,10,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step101082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101083⟩, True.intro⟩, True.intro⟩, step101084⟩, True.intro⟩, step101085⟩, True.intro⟩, step101086⟩, True.intro⟩, step101087⟩, step101088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101089 : Forces 17 181 16 [1,3,9,0,0,10,14,6,0,8,0,11,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step101090 : Forces 17 181 16 [1,3,9,15,0,10,14,6,0,8,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step127700 : Forces 17 181 17 [1,3,9,0,15,10,14,6,0,8,0,11,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step127701 : Forces 17 181 17 [1,3,9,16,15,10,14,6,0,8,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step127702 : Forces 17 181 17 [1,3,9,0,15,10,14,6,16,8,0,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step127703 : Forces 17 181 17 [1,3,9,0,15,10,14,6,0,8,16,11,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step127704 : Forces 17 181 17 [1,3,9,0,15,10,14,6,0,8,0,11,16,0,5,2] [] Required := by
  refine priced 10002 [(134,p 0x2141cd20e621416a366a50312716930a49489041882084102),(806,p 0x10a0e690730d9ab5172d2814938949868a41852082902),(67,p 0x41ce325ad45494a02108),(537,p 0xe7385ad6)] ?_
  decide +kernel

theorem step154854 : Forces 17 181 18 [1,3,9,0,15,10,14,6,0,8,0,11,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step154855 : Forces 17 181 18 [1,3,9,17,15,10,14,6,0,8,0,11,0,16,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step154856 : Forces 17 181 18 [1,3,9,0,15,10,14,6,17,8,0,11,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154857 : Forces 17 181 18 [1,3,9,0,15,10,14,6,0,8,17,11,0,16,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step154858 : Forces 17 181 18 [1,3,9,0,15,10,14,6,0,8,0,11,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab5172d2814938949868a41852082902)] ?_
  decide +kernel

theorem step127705 : Forces 17 181 17 [1,3,9,0,15,10,14,6,0,8,0,11,0,16,5,2] [] Required := by
  refine splitGap ?_ step154854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154856⟩, True.intro⟩, step154857⟩, True.intro⟩, step154858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101091 : Forces 17 181 16 [1,3,9,0,15,10,14,6,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step127700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127702⟩, True.intro⟩, step127703⟩, True.intro⟩, step127704⟩, step127705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101092 : Forces 17 181 16 [1,3,9,0,0,10,14,6,15,8,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(337,p 0x10c2835874d5a862d231682668c41862083102),(450,p 0x10c283586cd5a862d22d682268a41852082902),(224,p 0x42e9ad6192d6a1a48841842082102),(450,p 0x10b66b5864b5a86922106),(112,p 0x10b66b58316b1a2108)] ?_
  decide +kernel

theorem step127706 : Forces 17 181 17 [1,3,9,0,0,10,14,6,0,8,15,11,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127707 : Forces 17 181 17 [1,3,9,16,0,10,14,6,0,8,15,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x10b66b585494a0314a)] ?_
  decide +kernel

theorem step127708 : Forces 17 181 17 [1,3,9,0,16,10,14,6,0,8,15,11,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step127709 : Forces 17 181 17 [1,3,9,0,0,10,14,6,16,8,15,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step154859 : Forces 17 181 18 [1,3,9,0,0,10,14,6,0,8,15,11,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154860 : Forces 17 181 18 [1,3,9,17,0,10,14,6,0,8,15,11,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step154861 : Forces 17 181 18 [1,3,9,0,17,10,14,6,0,8,15,11,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step154862 : Forces 17 181 18 [1,3,9,0,0,10,14,6,17,8,15,11,16,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step154863 : Forces 17 181 18 [1,3,9,0,0,10,14,6,0,8,15,11,16,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127710 : Forces 17 181 17 [1,3,9,0,0,10,14,6,0,8,15,11,16,0,5,2] [] Required := by
  refine splitGap ?_ step154859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154860⟩, step154861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127711 : Forces 17 181 17 [1,3,9,0,0,10,14,6,0,8,15,11,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step101093 : Forces 17 181 16 [1,3,9,0,0,10,14,6,0,8,15,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step127706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127707⟩, step127708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127710⟩, step127711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101094 : Forces 17 181 16 [1,3,9,0,0,10,14,6,0,8,0,11,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step101095 : Forces 17 181 16 [1,3,9,0,0,10,14,6,0,8,0,11,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80795 : Forces 17 181 15 [1,3,9,0,0,10,14,6,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step101089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101090⟩, step101091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101092⟩, True.intro⟩, step101093⟩, True.intro⟩, step101094⟩, step101095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80796 : Forces 17 181 15 [1,3,9,0,0,10,0,6,14,8,0,11,0,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(134,p 0x86141ac3a6ad4316918b41528e62268c41852082902),(357,p 0x86141ac366ad4316916b41528e62268c41852082902),(90,p 0x4309ad619316a16b49320e61a48841842082102),(133,p 0x85d35ac325ad44483986922106),(179,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step101096 : Forces 17 181 16 [1,3,9,0,0,10,0,6,0,8,14,11,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step101097 : Forces 17 181 16 [1,3,9,15,0,10,0,6,0,8,14,11,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106ac6b5464b4a0b9473111ca40c51862883142),(1,p 0x2174d6b0a94941120e61a2948)] ?_
  decide +kernel

theorem step101098 : Forces 17 181 16 [1,3,9,0,15,10,0,6,0,8,14,11,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step101099 : Forces 17 181 16 [1,3,9,0,0,10,15,6,0,8,14,11,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step101100 : Forces 17 181 16 [1,3,9,0,0,10,0,6,15,8,14,11,0,0,5,2] [] Required := by
  refine priced 5000 [(373,p 0x10c283583dab1ad51728e62268c41862083102),(75,p 0x4309ad61320e61a58841842082102),(149,p 0x109ad6911ce61a2108)] ?_
  decide +kernel

theorem step101101 : Forces 17 181 16 [1,3,9,0,0,10,0,6,0,8,14,11,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102)] ?_
  decide +kernel

theorem step101102 : Forces 17 181 16 [1,3,9,0,0,10,0,6,0,8,14,11,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step80797 : Forces 17 181 15 [1,3,9,0,0,10,0,6,0,8,14,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step101096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101097⟩, step101098⟩, True.intro⟩, step101099⟩, True.intro⟩, step101100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101101⟩, step101102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80798 : Forces 17 181 15 [1,3,9,0,0,10,0,6,0,8,0,11,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x850734839874d5a8c96941524e62268c41852082902),(527,p 0x85073483986cd5a8b96941524e62268a41852082902),(526,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step101103 : Forces 17 181 16 [1,3,9,0,0,10,0,6,0,8,0,11,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step101104 : Forces 17 181 16 [1,3,9,15,0,10,0,6,0,8,0,11,0,14,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac3a6ad464c4a0a9473111ca40c51862883142),(666,p 0xe9ad6192d6a2a4a50448398314a)] ?_
  decide +kernel

theorem step127712 : Forces 17 181 17 [1,3,9,0,15,10,0,6,0,8,0,11,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127713 : Forces 17 181 17 [1,3,9,16,15,10,0,6,0,8,0,11,0,14,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step154864 : Forces 17 181 18 [1,3,9,0,15,10,16,6,0,8,0,11,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step154865 : Forces 17 181 18 [1,3,9,17,15,10,16,6,0,8,0,11,0,14,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step154866 : Forces 17 181 18 [1,3,9,0,15,10,16,6,17,8,0,11,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step154867 : Forces 17 181 18 [1,3,9,0,15,10,16,6,0,8,17,11,0,14,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step154868 : Forces 17 181 18 [1,3,9,0,15,10,16,6,0,8,0,11,17,14,5,2] [] Required := by
  refine collision 4 8 11 15 47 ?_
  decide +kernel

theorem step127714 : Forces 17 181 17 [1,3,9,0,15,10,16,6,0,8,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step154864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154866⟩, True.intro⟩, step154867⟩, True.intro⟩, step154868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127715 : Forces 17 181 17 [1,3,9,0,15,10,0,6,16,8,0,11,0,14,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d61d356a18b48c5a0a94730939468c41862083102),(834,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step154869 : Forces 17 181 18 [1,3,9,0,15,10,0,6,0,8,16,11,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154870 : Forces 17 181 18 [1,3,9,17,15,10,0,6,0,8,16,11,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939439c8),(4,p 0x10a0d6106ac6b5464b4a0b94730839439c8),(12,p 0x10a0d60e6ac6b5464b4a0a92730839439c8),(8,p 0x2135ac2e52504c839839ca),(4,p 0x6b5a29292239cc),(2,p 0x1ad6894a439ce)] ?_
  decide +kernel

theorem step154871 : Forces 17 181 18 [1,3,9,0,15,10,17,6,0,8,16,11,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step154872 : Forces 17 181 18 [1,3,9,0,15,10,0,6,17,8,16,11,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step154873 : Forces 17 181 18 [1,3,9,0,15,10,0,6,0,8,16,11,17,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x64b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step127716 : Forces 17 181 17 [1,3,9,0,15,10,0,6,0,8,16,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step154869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154870⟩, True.intro⟩, True.intro⟩, step154871⟩, True.intro⟩, step154872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127717 : Forces 17 181 17 [1,3,9,0,15,10,0,6,0,8,0,11,16,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45cb4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step101105 : Forces 17 181 16 [1,3,9,0,15,10,0,6,0,8,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step127712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127713⟩, True.intro⟩, True.intro⟩, step127714⟩, True.intro⟩, step127715⟩, True.intro⟩, step127716⟩, True.intro⟩, step127717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101106 : Forces 17 181 16 [1,3,9,0,0,10,15,6,0,8,0,11,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step101107 : Forces 17 181 16 [1,3,9,0,0,10,0,6,15,8,0,11,0,14,5,2] [] Required := by
  refine collision 7 9 13 16 21 ?_
  decide +kernel

theorem step127718 : Forces 17 181 17 [1,3,9,0,0,10,0,6,0,8,15,11,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127719 : Forces 17 181 17 [1,3,9,16,0,10,0,6,0,8,15,11,0,14,5,2] [] Required := by
  refine priced 4 [(1,p 0x7cd6b0a94941120e61a2948)] ?_
  decide +kernel

theorem step127720 : Forces 17 181 17 [1,3,9,0,16,10,0,6,0,8,15,11,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step127721 : Forces 17 181 17 [1,3,9,0,0,10,16,6,0,8,15,11,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step127722 : Forces 17 181 17 [1,3,9,0,0,10,0,6,16,8,15,11,0,14,5,2] [] Required := by
  refine priced 10004 [(690,p 0x42835839ab1ad51528e62268c41862083102),(230,p 0x109ad61320e61a48841842082102),(57,p 0xd9ad61120e61a48841842082102),(575,p 0xd9ad6111ce61a2108)] ?_
  decide +kernel

theorem step127723 : Forces 17 181 17 [1,3,9,0,0,10,0,6,0,8,15,11,16,14,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98941728e62278c41862083102),(333,p 0xa94941120e61a48841842082102),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step101108 : Forces 17 181 16 [1,3,9,0,0,10,0,6,0,8,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step127718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127719⟩, step127720⟩, True.intro⟩, step127721⟩, True.intro⟩, step127722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101109 : Forces 17 181 16 [1,3,9,0,0,10,0,6,0,8,0,11,15,14,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74d5a8c96941524e62268c41852082902),(166,p 0x6cd5a8b96941524e62268a41852082902),(334,p 0x64c5a8a94941120e61e58841842082102),(166,p 0x64b5a8a92941120e61a2108),(167,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step80799 : Forces 17 181 15 [1,3,9,0,0,10,0,6,0,8,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step101103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101104⟩, step101105⟩, True.intro⟩, step101106⟩, True.intro⟩, step101107⟩, True.intro⟩, step101108⟩, True.intro⟩, step101109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64137 : Forces 17 181 14 [1,3,9,0,0,10,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step80792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80793⟩, step80794⟩, True.intro⟩, step80795⟩, True.intro⟩, step80796⟩, True.intro⟩, step80797⟩, True.intro⟩, step80798⟩, step80799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42626 : Forces 17 181 13 [1,3,9,0,0,10,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64137
  decide +kernel

theorem step22251 : Forces 17 181 12 [1,3,9,0,0,10,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step42626
  decide +kernel

theorem step22252 : Forces 17 181 12 [1,3,9,0,0,10,0,6,0,8,0,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a8b96941524e62268a41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step22253 : Forces 17 181 12 [1,3,9,0,0,10,0,6,0,8,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9187 : Forces 17 181 11 [1,3,9,0,0,0,10,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(137,p 0x218618505a8d9a940c49cbaa89041882084102),(46,p 0x218616cd5a8c96940a49c9a268a41852082902),(472,p 0x218616cd5a8b96940a49c9a268a41852082902),(31,p 0x2185d6cc5a8b96940a49c9a268a41852082902),(91,p 0x2185b64c5a8b94940949c89e58841842082102),(321,p 0x2175b64c5a8a94940949c89a58841842082102),(259,p 0x42db2b96b5094a46962108),(457,p 0x1d6d92d6b1a294a)] ?_
  decide +kernel

theorem step9188 : Forces 17 181 11 [1,3,9,0,0,0,0,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(308,p 0x2186174d5a86ad231682aaa268c41862083102),(307,p 0x218616cd5a862d231682aaa268c41852082902),(616,p 0x10c2db262d42d692689e58841842082102),(154,p 0x216d92d6b1e6962108)] ?_
  decide +kernel

end Pure17L181
