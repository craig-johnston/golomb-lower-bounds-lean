import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82073 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,6,0,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step82074 : Forces 17 181 15 [1,3,8,14,0,10,0,9,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0x8507350b66ad464b4a0a9473111ca40c51862883142),(233,p 0x850734eb66ad45ca4a0990730f18a40a51852882942),(697,p 0x10a0e69b64c5a8b94941120e61a2948),(698,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step102683 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,6,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a0b94730939478c41862083102),(4,p 0x8507350c26ad464b4a0b94730839478c41862083102),(12,p 0x8507350ba6ad464b4a0a92730839478c41852082902),(8,p 0x850734db262d45ca4a0990730739458841842082102),(4,p 0x20e71964b5a852524473982108),(2,p 0x20e7192d6b12948739c2108)] ?_
  decide +kernel

theorem step102684 : Forces 17 181 16 [1,3,8,15,14,10,0,9,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a0b94730939439c8),(4,p 0x8507350c26ad464b4a0b94730839439c8),(12,p 0x8507350ba6ad464b4a0a92730839439c8),(8,p 0x42839a6d9316a2e52504c839839ca),(4,p 0x10738cb25ad429292239cc),(2,p 0x10738c96b5894a439ce)] ?_
  decide +kernel

theorem step102685 : Forces 17 181 16 [1,3,8,0,14,10,15,9,0,6,0,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step102686 : Forces 17 181 16 [1,3,8,0,14,10,0,9,15,6,0,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step129801 : Forces 17 181 17 [1,3,8,0,14,10,0,9,0,6,15,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step129802 : Forces 17 181 17 [1,3,8,16,14,10,0,9,0,6,15,0,13,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step129803 : Forces 17 181 17 [1,3,8,0,14,10,16,9,0,6,15,0,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6a1358b1ac5192d2814938a49868c41862083102),(834,p 0x1ce70c6304a52),(833,p 0xe7386318)] ?_
  decide +kernel

theorem step129804 : Forces 17 181 17 [1,3,8,0,14,10,0,9,16,6,15,0,13,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(371,p 0x10a0e6a1358b1ac50c624a94730839468c41852082902),(370,p 0x850734d98c58c628890730739458841842082102),(741,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step129805 : Forces 17 181 17 [1,3,8,0,14,10,0,9,0,6,15,16,13,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839864b4a0a92730839468c41862083102),(1667,p 0x1ce7094a439ce),(833,p 0xe73839ce)] ?_
  decide +kernel

theorem step129806 : Forces 17 181 17 [1,3,8,0,14,10,0,9,0,6,15,0,13,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102687 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,6,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129802⟩, True.intro⟩, True.intro⟩, step129803⟩, True.intro⟩, step129804⟩, True.intro⟩, True.intro⟩, step129805⟩, True.intro⟩, step129806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102688 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,6,0,15,13,0,5,2] [] Required := by
  refine priced 9999 [(65,p 0x42839a41cc4272d46cc4a0b94730939478c41862083102),(327,p 0x42839a41cc3a6ad464b4a0a94730839468c41862083102),(196,p 0x42839a41cc366ad464b4a0a94730839468c41852082902),(327,p 0x42839a41cc366ad464b4a0a92730839468c41852082902),(980,p 0x1ce70b5ac39ce)] ?_
  decide +kernel

theorem step102689 : Forces 17 181 16 [1,3,8,0,14,10,0,9,0,6,0,0,13,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x10b66ad45cb4a0a92730839468c41852082902),(1,p 0xc96b5894a439ce)] ?_
  decide +kernel

theorem step82075 : Forces 17 181 15 [1,3,8,0,14,10,0,9,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102684⟩, True.intro⟩, True.intro⟩, step102685⟩, True.intro⟩, step102686⟩, True.intro⟩, step102687⟩, step102688⟩, True.intro⟩, step102689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102690 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,6,0,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102691 : Forces 17 181 16 [1,3,8,15,0,10,14,9,0,6,0,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step102692 : Forces 17 181 16 [1,3,8,0,15,10,14,9,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 10001 [(364,p 0x2141cd42d9ab5192d2814938a49868c41852082902),(545,p 0x2141cd42d9ab5172d2814938949868c41852082902),(182,p 0x10a0e69b64c5a8b94940949c58841842082102),(727,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step102693 : Forces 17 181 16 [1,3,8,0,0,10,14,9,15,6,0,0,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step129807 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,6,15,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129808 : Forces 17 181 17 [1,3,8,16,0,10,14,9,0,6,15,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step156415 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,6,15,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156416 : Forces 17 181 18 [1,3,8,17,16,10,14,9,0,6,15,0,13,0,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step156417 : Forces 17 181 18 [1,3,8,0,16,10,14,9,17,6,15,0,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step172294 : Forces 17 181 19 [1,3,8,0,16,10,14,9,0,6,15,17,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172295 : Forces 17 181 19 [1,3,8,18,16,10,14,9,0,6,15,17,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 30 ?_
  decide +kernel

theorem step172296 : Forces 17 181 19 [1,3,8,0,16,10,14,9,18,6,15,17,13,0,5,2] [] Required := by
  refine collision 5 9 9 13 51 ?_
  decide +kernel

theorem step172297 : Forces 17 181 19 [1,3,8,0,16,10,14,9,0,6,15,17,13,18,5,2] [] Required := by
  refine collision 6 8 13 15 23 ?_
  decide +kernel

theorem step156418 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,6,15,17,13,0,5,2] [] Required := by
  refine splitGap ?_ step172294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156419 : Forces 17 181 18 [1,3,8,0,16,10,14,9,0,6,15,0,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129809 : Forces 17 181 17 [1,3,8,0,16,10,14,9,0,6,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step156415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156417⟩, True.intro⟩, True.intro⟩, step156418⟩, True.intro⟩, step156419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129810 : Forces 17 181 17 [1,3,8,0,0,10,14,9,16,6,15,0,13,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42839a84d62c6b1431892268c41852082902),(666,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step156420 : Forces 17 181 18 [1,3,8,0,0,10,14,9,0,6,15,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156421 : Forces 17 181 18 [1,3,8,17,0,10,14,9,0,6,15,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step156422 : Forces 17 181 18 [1,3,8,0,17,10,14,9,0,6,15,16,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156423 : Forces 17 181 18 [1,3,8,0,0,10,14,9,17,6,15,16,13,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step156424 : Forces 17 181 18 [1,3,8,0,0,10,14,9,0,6,15,16,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129811 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,6,15,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step156420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156421⟩, step156422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129812 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,6,15,0,13,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102694 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,6,15,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129808⟩, step129809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129810⟩, True.intro⟩, True.intro⟩, step129811⟩, True.intro⟩, step129812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129813 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,6,0,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129814 : Forces 17 181 17 [1,3,8,16,0,10,14,9,0,6,0,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129815 : Forces 17 181 17 [1,3,8,0,16,10,14,9,0,6,0,15,13,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(2,p 0x10a0e690730d9ab5192d2814938a49868c41852082902),(6,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129816 : Forces 17 181 17 [1,3,8,0,0,10,14,9,16,6,0,15,13,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x85073483986cd5a862d22d682268c41852082902),(527,p 0x85073483986cd5a862d22d681e68a41852082902),(526,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step156425 : Forces 17 181 18 [1,3,8,0,0,10,14,9,0,6,16,15,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156426 : Forces 17 181 18 [1,3,8,17,0,10,14,9,0,6,16,15,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 28 ?_
  decide +kernel

theorem step156427 : Forces 17 181 18 [1,3,8,0,17,10,14,9,0,6,16,15,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156428 : Forces 17 181 18 [1,3,8,0,0,10,14,9,17,6,16,15,13,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step156429 : Forces 17 181 18 [1,3,8,0,0,10,14,9,0,6,16,15,13,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129817 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,6,16,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step156425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156426⟩, step156427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129818 : Forces 17 181 17 [1,3,8,0,0,10,14,9,0,6,0,15,13,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step102695 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,6,0,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step129813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129814⟩, step129815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129816⟩, True.intro⟩, step129817⟩, True.intro⟩, True.intro⟩, step129818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102696 : Forces 17 181 16 [1,3,8,0,0,10,14,9,0,6,0,0,13,15,5,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step82076 : Forces 17 181 15 [1,3,8,0,0,10,14,9,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102691⟩, step102692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102693⟩, True.intro⟩, step102694⟩, step102695⟩, True.intro⟩, step102696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82077 : Forces 17 181 15 [1,3,8,0,0,10,0,9,14,6,0,0,13,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x8507350b66ad4316916b41528e62268c41862083102),(1,p 0x8507350b66ad4316916b41528e62268c41852082902),(2,p 0x8507350b66ad4316916b41524e62268a41852082902),(2,p 0x42839a6d9316a16b49120e61e58841842082102),(2,p 0xe738c96b58739c294a)] ?_
  decide +kernel

theorem step102697 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,6,14,0,13,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step102698 : Forces 17 181 16 [1,3,8,15,0,10,0,9,0,6,14,0,13,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42839a84d62c6b1464b4a0a92731118a40c51862883142),(666,p 0x850734d98c58c628a94941120e61a2948)] ?_
  decide +kernel

theorem step129819 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,6,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step129820 : Forces 17 181 17 [1,3,8,16,15,10,0,9,0,6,14,0,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step129821 : Forces 17 181 17 [1,3,8,0,15,10,16,9,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step129822 : Forces 17 181 17 [1,3,8,0,15,10,0,9,16,6,14,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step129823 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,6,14,16,13,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x850734839864b4a0a92730839468c41852082902),(1,p 0xe73839ce)] ?_
  decide +kernel

theorem step129824 : Forces 17 181 17 [1,3,8,0,15,10,0,9,0,6,14,0,13,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x366316318a2e525044839858841842082102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step102699 : Forces 17 181 16 [1,3,8,0,15,10,0,9,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129820⟩, True.intro⟩, True.intro⟩, step129821⟩, True.intro⟩, step129822⟩, True.intro⟩, True.intro⟩, step129823⟩, True.intro⟩, step129824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129825 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,6,14,0,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129826 : Forces 17 181 17 [1,3,8,16,0,10,15,9,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step156430 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,6,14,0,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156431 : Forces 17 181 18 [1,3,8,17,16,10,15,9,0,6,14,0,13,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156432 : Forces 17 181 18 [1,3,8,0,16,10,15,9,17,6,14,0,13,0,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step156433 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,6,14,17,13,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156434 : Forces 17 181 18 [1,3,8,0,16,10,15,9,0,6,14,0,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129827 : Forces 17 181 17 [1,3,8,0,16,10,15,9,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step156430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156432⟩, True.intro⟩, True.intro⟩, step156433⟩, True.intro⟩, step156434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129828 : Forces 17 181 17 [1,3,8,0,0,10,15,9,16,6,14,0,13,0,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step156435 : Forces 17 181 18 [1,3,8,0,0,10,15,9,0,6,14,16,13,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156436 : Forces 17 181 18 [1,3,8,17,0,10,15,9,0,6,14,16,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step172298 : Forces 17 181 19 [1,3,8,0,17,10,15,9,0,6,14,16,13,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172299 : Forces 17 181 19 [1,3,8,18,17,10,15,9,0,6,14,16,13,0,5,2] [] Required := by
  refine collision 1 4 11 13 29 ?_
  decide +kernel

theorem step172300 : Forces 17 181 19 [1,3,8,0,17,10,15,9,18,6,14,16,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step172301 : Forces 17 181 19 [1,3,8,0,17,10,15,9,0,6,14,16,13,18,5,2] [] Required := by
  refine collision 5 7 13 16 25 ?_
  decide +kernel

theorem step156437 : Forces 17 181 18 [1,3,8,0,17,10,15,9,0,6,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step172298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156438 : Forces 17 181 18 [1,3,8,0,0,10,15,9,17,6,14,16,13,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0e690730839641ca2a88e41872083902),(741,p 0x2141cd1e58841842082102)] ?_
  decide +kernel

theorem step156439 : Forces 17 181 18 [1,3,8,0,0,10,15,9,0,6,14,16,13,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step129829 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,6,14,16,13,0,5,2] [] Required := by
  refine splitGap ?_ step156435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156436⟩, step156437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129830 : Forces 17 181 17 [1,3,8,0,0,10,15,9,0,6,14,0,13,16,5,2] [] Required := by
  refine collision 5 8 12 15 34 ?_
  decide +kernel

theorem step102700 : Forces 17 181 16 [1,3,8,0,0,10,15,9,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step129825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129826⟩, step129827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129828⟩, True.intro⟩, True.intro⟩, step129829⟩, True.intro⟩, step129830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102701 : Forces 17 181 16 [1,3,8,0,0,10,0,9,15,6,14,0,13,0,5,2] [] Required := by
  refine priced 25 [(2,p 0x2141cd426b16358a18c49528e62268c41852082902),(1,p 0x10a0e69b318b18c51120e61a58841842082102),(1,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step129831 : Forces 17 181 17 [1,3,8,0,0,10,0,9,0,6,14,15,13,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step129832 : Forces 17 181 17 [1,3,8,16,0,10,0,9,0,6,14,15,13,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step129833 : Forces 17 181 17 [1,3,8,0,16,10,0,9,0,6,14,15,13,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x850734839864b4a0a92730839468c41852082902),(1,p 0xe73839ce)] ?_
  decide +kernel

theorem step129834 : Forces 17 181 17 [1,3,8,0,0,10,16,9,0,6,14,15,13,0,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step129835 : Forces 17 181 17 [1,3,8,0,0,10,0,9,16,6,14,15,13,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a41cc20e59728e62278c41862083102),(222,p 0x10a0e69320e61e58841842082102),(222,p 0x20e7111ce61a2108)] ?_
  decide +kernel

theorem step129836 : Forces 17 181 17 [1,3,8,0,0,10,0,9,0,6,14,15,13,16,5,2] [] Required := by
  refine collision 10 12 12 14 29 ?_
  decide +kernel

theorem step102702 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,6,14,15,13,0,5,2] [] Required := by
  refine splitGap ?_ step129831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129832⟩, step129833⟩, True.intro⟩, step129834⟩, True.intro⟩, step129835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102703 : Forces 17 181 16 [1,3,8,0,0,10,0,9,0,6,14,0,13,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step82078 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,6,14,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step102697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102698⟩, step102699⟩, True.intro⟩, step102700⟩, True.intro⟩, step102701⟩, True.intro⟩, True.intro⟩, step102702⟩, True.intro⟩, step102703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82079 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,6,0,14,13,0,5,2] [] Required := by
  refine priced 9999 [(909,p 0x85073483986cd5a8c96941524e62268c41852082902),(227,p 0x42839a64c5a8a94941120e61a48841842082102),(455,p 0x39ce16b58739c294a),(454,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step82080 : Forces 17 181 15 [1,3,8,0,0,10,0,9,0,6,0,0,13,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x1b64c5a8a94941120e61a58841842082102),(1,p 0x192d6b12948739c294a)] ?_
  decide +kernel

theorem step65639 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,6,0,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step82073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82074⟩, step82075⟩, True.intro⟩, step82076⟩, True.intro⟩, step82077⟩, True.intro⟩, step82078⟩, step82079⟩, True.intro⟩, step82080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65640 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,6,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step65641 : Forces 17 181 14 [1,3,8,0,0,0,10,9,0,6,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98940b49caa678c41862083102),(4,p 0x2186184d5a8c96940b49caa278c41862083102),(12,p 0x2186174d5a8c96940a49c9a278c41852082902),(8,p 0x2185b64c5a8b94940949c89e58841842082102),(4,p 0x42db2c96b50a4a479a2108),(2,p 0x10b6c96b5894a46962108)] ?_
  decide +kernel

theorem step65642 : Forces 17 181 14 [1,3,8,13,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x10c2db662d45ca4a0524e44f18a40a51852882942),(556,p 0x42db6c96b51525281e294a),(555,p 0x42db25ad625291a294a),(1111,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step65643 : Forces 17 181 14 [1,3,8,0,13,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(118,p 0x10c30b66ad464b4a05a4e54831478c41862083102),(353,p 0x10c30b66ad464b4a0524e4c831468a41852082902),(117,p 0x10c30b66ad45cb4a0524e4c831468a41852082902),(471,p 0x10c2eb662d45cb4a0524e44831468a41852082902),(235,p 0xeb6c96b5894a4318c),(588,p 0x75b64b5ac318c),(589,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step82081 : Forces 17 181 15 [1,3,8,0,0,13,10,9,0,6,0,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a05a4e29262678c41862083102),(4,p 0x10c30c26ad464b4a05a4e29262278c41862083102),(12,p 0x10c30ba6ad464b4a0524e25262278c41852082902),(8,p 0x8616d9316a2e525025271e58841842082102),(4,p 0x10b6cb25ad429291a2108),(2,p 0x42db25ad62529162108)] ?_
  decide +kernel

theorem step82082 : Forces 17 181 15 [1,3,8,14,0,13,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(196,p 0x86185b356a3262502d2714931320a41051872883942),(980,p 0x42db6c96b51529281a2948),(1569,p 0x42db2c96b50a4a4314a),(196,p 0x10b6c96b5894a4294a)] ?_
  decide +kernel

theorem step82083 : Forces 17 181 15 [1,3,8,0,14,13,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x430c2d9ab5192d2816938a49878c41862083102),(555,p 0x2185b64c5a8b94940949c58841842082102),(1667,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step82084 : Forces 17 181 15 [1,3,8,0,0,13,10,9,14,6,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step82085 : Forces 17 181 15 [1,3,8,0,0,13,10,9,0,6,14,0,0,0,5,2] [] Required := by
  refine priced 9996 [(317,p 0x86185062c83146cc4a0624e2d262a89041882084102),(635,p 0x430b66316318a2e525025271e58841842082102),(477,p 0x10b663182529162108),(952,p 0x366318)] ?_
  decide +kernel

theorem step102704 : Forces 17 181 16 [1,3,8,0,0,13,10,9,0,6,0,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102705 : Forces 17 181 16 [1,3,8,15,0,13,10,9,0,6,0,14,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129837 : Forces 17 181 17 [1,3,8,0,15,13,10,9,0,6,0,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129838 : Forces 17 181 17 [1,3,8,16,15,13,10,9,0,6,0,14,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step129839 : Forces 17 181 17 [1,3,8,0,15,13,10,9,16,6,0,14,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129840 : Forces 17 181 17 [1,3,8,0,15,13,10,9,0,6,16,14,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x218506b0835641aa366250312716930a49489041872083902),(769,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step129841 : Forces 17 181 17 [1,3,8,0,15,13,10,9,0,6,0,14,16,0,5,2] [] Required := by
  refine priced 10001 [(159,p 0x2141cd20e621416a366250312716930a49489041872083902),(793,p 0x10a0e690730d9ab5172d2814938949868a41852082902),(477,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129842 : Forces 17 181 17 [1,3,8,0,15,13,10,9,0,6,0,14,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102706 : Forces 17 181 16 [1,3,8,0,15,13,10,9,0,6,0,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step129837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129839⟩, True.intro⟩, step129840⟩, True.intro⟩, step129841⟩, step129842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102707 : Forces 17 181 16 [1,3,8,0,0,13,10,9,15,6,0,14,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10c283586cd5a862d22d682268a41852082902),(715,p 0x85f35ac3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step129843 : Forces 17 181 17 [1,3,8,0,0,13,10,9,0,6,15,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129844 : Forces 17 181 17 [1,3,8,16,0,13,10,9,0,6,15,14,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x218506b06b5635aa325a502d271493111ca40c51862883142),(416,p 0x42d9ad61529281a2948),(1667,p 0x109ad68a4a4314a)] ?_
  decide +kernel

theorem step129845 : Forces 17 181 17 [1,3,8,0,16,13,10,9,0,6,15,14,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step129846 : Forces 17 181 17 [1,3,8,0,0,13,10,9,16,6,15,14,0,0,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step156440 : Forces 17 181 18 [1,3,8,0,0,13,10,9,0,6,15,14,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156441 : Forces 17 181 18 [1,3,8,17,0,13,10,9,0,6,15,14,16,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step156442 : Forces 17 181 18 [1,3,8,0,17,13,10,9,0,6,15,14,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 30 ?_
  decide +kernel

theorem step156443 : Forces 17 181 18 [1,3,8,0,0,13,10,9,17,6,15,14,16,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156444 : Forces 17 181 18 [1,3,8,0,0,13,10,9,0,6,15,14,16,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x2529162108)] ?_
  decide +kernel

theorem step129847 : Forces 17 181 17 [1,3,8,0,0,13,10,9,0,6,15,14,16,0,5,2] [] Required := by
  refine splitGap ?_ step156440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156441⟩, step156442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129848 : Forces 17 181 17 [1,3,8,0,0,13,10,9,0,6,15,14,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102708 : Forces 17 181 16 [1,3,8,0,0,13,10,9,0,6,15,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step129843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129844⟩, step129845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129847⟩, step129848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102709 : Forces 17 181 16 [1,3,8,0,0,13,10,9,0,6,0,14,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a41cc366ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step102710 : Forces 17 181 16 [1,3,8,0,0,13,10,9,0,6,0,14,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step82086 : Forces 17 181 15 [1,3,8,0,0,13,10,9,0,6,0,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step102704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102705⟩, step102706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102707⟩, True.intro⟩, step102708⟩, True.intro⟩, step102709⟩, step102710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82087 : Forces 17 181 15 [1,3,8,0,0,13,10,9,0,6,0,0,14,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x8507350c282d46cd4a0624e2d262a89041882084102),(317,p 0x8507350b66ad45cb4a0524e25262268a41852082902),(159,p 0x42839a6d9316a2e525025271e58841842082102),(635,p 0x42839a6d9316a2a525025271e58841842082102),(476,p 0x64b5ac294a),(317,p 0x325ad6)] ?_
  decide +kernel

theorem step82088 : Forces 17 181 15 [1,3,8,0,0,13,10,9,0,6,0,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step65644 : Forces 17 181 14 [1,3,8,0,0,13,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step82081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82082⟩, step82083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82084⟩, True.intro⟩, step82085⟩, step82086⟩, step82087⟩, step82088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65645 : Forces 17 181 14 [1,3,8,0,0,0,10,9,13,6,0,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step65646 : Forces 17 181 14 [1,3,8,0,0,0,10,9,0,6,13,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step82089 : Forces 17 181 15 [1,3,8,0,0,0,10,9,0,6,0,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step82090 : Forces 17 181 15 [1,3,8,14,0,0,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step102711 : Forces 17 181 16 [1,3,8,0,14,0,10,9,0,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102712 : Forces 17 181 16 [1,3,8,15,14,0,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c96940a49c99062873103186),(769,p 0x216cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step129849 : Forces 17 181 17 [1,3,8,0,14,15,10,9,0,6,0,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129850 : Forces 17 181 17 [1,3,8,16,14,15,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab519312816938a4984a4a),(4,p 0x10c2835884d5a8c96940b49c524c),(12,p 0x10c2835874d5a8c96940a49c4a4c),(8,p 0x86135ac3262d45ca4a04a4e),(4,p 0x426b5a64b5a85252),(2,p 0x109ad68b5ac4a52)] ?_
  decide +kernel

theorem step129851 : Forces 17 181 17 [1,3,8,0,14,15,10,9,16,6,0,13,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step129852 : Forces 17 181 17 [1,3,8,0,14,15,10,9,0,6,16,13,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step129853 : Forces 17 181 17 [1,3,8,0,14,15,10,9,0,6,0,13,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step129854 : Forces 17 181 17 [1,3,8,0,14,15,10,9,0,6,0,13,0,16,5,2] [] Required := by
  refine priced 10000 [(741,p 0x8506b0d9ab5192d2814938949868a41852082902),(370,p 0x4273586cc5a8b94940a49c68a41852082902)] ?_
  decide +kernel

theorem step102713 : Forces 17 181 16 [1,3,8,0,14,15,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129851⟩, True.intro⟩, step129852⟩, True.intro⟩, step129853⟩, step129854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102714 : Forces 17 181 16 [1,3,8,0,14,0,10,9,15,6,0,13,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102715 : Forces 17 181 16 [1,3,8,0,14,0,10,9,0,6,15,13,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x430a0d60d6ac6b5464b4a0524e4c831468a41852082902),(357,p 0x2184e6b06b565ca4a0524e44831468a41852082902),(358,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step102716 : Forces 17 181 16 [1,3,8,0,14,0,10,9,0,6,0,13,15,0,5,2] [] Required := by
  refine priced 10001 [(206,p 0x42839a41cc4282d46cc4a05a4e54a31488e41872083902),(413,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(309,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(412,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step102717 : Forces 17 181 16 [1,3,8,0,14,0,10,9,0,6,0,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step82091 : Forces 17 181 15 [1,3,8,0,14,0,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102712⟩, True.intro⟩, step102713⟩, True.intro⟩, True.intro⟩, step102714⟩, True.intro⟩, step102715⟩, True.intro⟩, step102716⟩, step102717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102718 : Forces 17 181 16 [1,3,8,0,0,14,10,9,0,6,0,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102719 : Forces 17 181 16 [1,3,8,15,0,14,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step129855 : Forces 17 181 17 [1,3,8,0,15,14,10,9,0,6,0,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129856 : Forces 17 181 17 [1,3,8,16,15,14,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129857 : Forces 17 181 17 [1,3,8,0,15,14,10,9,16,6,0,13,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129858 : Forces 17 181 17 [1,3,8,0,15,14,10,9,0,6,16,13,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step129859 : Forces 17 181 17 [1,3,8,0,15,14,10,9,0,6,0,13,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step129860 : Forces 17 181 17 [1,3,8,0,15,14,10,9,0,6,0,13,0,16,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x426b5864c5a8a94940949c58841842082102),(1666,p 0xd6b4b96b5094a42108)] ?_
  decide +kernel

theorem step102720 : Forces 17 181 16 [1,3,8,0,15,14,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129857⟩, True.intro⟩, step129858⟩, True.intro⟩, step129859⟩, step129860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102721 : Forces 17 181 16 [1,3,8,0,0,14,10,9,15,6,0,13,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step129861 : Forces 17 181 17 [1,3,8,0,0,14,10,9,0,6,15,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129862 : Forces 17 181 17 [1,3,8,16,0,14,10,9,0,6,15,13,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step156445 : Forces 17 181 18 [1,3,8,0,16,14,10,9,0,6,15,13,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step156446 : Forces 17 181 18 [1,3,8,17,16,14,10,9,0,6,15,13,0,0,5,2] [] Required := by
  refine collision 1 4 10 12 28 ?_
  decide +kernel

theorem step156447 : Forces 17 181 18 [1,3,8,0,16,14,10,9,17,6,15,13,0,0,5,2] [] Required := by
  refine priced 282 [(8,p 0x86141ac20d58d6a878c41862083102),(12,p 0x86141ac1cd58d6a878c41852082902),(8,p 0x2184d6b058841842082102),(6,p 0x84d6b42108)] ?_
  decide +kernel

theorem step156448 : Forces 17 181 18 [1,3,8,0,16,14,10,9,0,6,15,13,17,0,5,2] [] Required := by
  refine collision 4 6 11 13 30 ?_
  decide +kernel

theorem step156449 : Forces 17 181 18 [1,3,8,0,16,14,10,9,0,6,15,13,0,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129863 : Forces 17 181 17 [1,3,8,0,16,14,10,9,0,6,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step156445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156448⟩, step156449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129864 : Forces 17 181 17 [1,3,8,0,0,14,10,9,16,6,15,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa2678c41862083102),(4,p 0x218506b0835635aa2278c41862083102),(12,p 0x218506b0735635aa2278c41852082902),(8,p 0x86135ac1e58841842082102),(4,p 0x2135ad1a2108),(2,p 0x2135ad162108)] ?_
  decide +kernel

theorem step156450 : Forces 17 181 18 [1,3,8,0,0,14,10,9,0,6,15,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156451 : Forces 17 181 18 [1,3,8,17,0,14,10,9,0,6,15,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step156452 : Forces 17 181 18 [1,3,8,0,17,14,10,9,0,6,15,13,16,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step156453 : Forces 17 181 18 [1,3,8,0,0,14,10,9,17,6,15,13,16,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step156454 : Forces 17 181 18 [1,3,8,0,0,14,10,9,0,6,15,13,16,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step129865 : Forces 17 181 17 [1,3,8,0,0,14,10,9,0,6,15,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step156450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156451⟩, step156452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129866 : Forces 17 181 17 [1,3,8,0,0,14,10,9,0,6,15,13,0,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step102722 : Forces 17 181 16 [1,3,8,0,0,14,10,9,0,6,15,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step129861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129862⟩, step129863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129865⟩, step129866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102723 : Forces 17 181 16 [1,3,8,0,0,14,10,9,0,6,0,13,15,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x42839a41cc366ad464b4a0524e25262268a41852082902),(555,p 0x2141cd20e61b356a2e5a5029272268a41852082902)] ?_
  decide +kernel

theorem step102724 : Forces 17 181 16 [1,3,8,0,0,14,10,9,0,6,0,13,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step82092 : Forces 17 181 15 [1,3,8,0,0,14,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step102718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102719⟩, step102720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102721⟩, True.intro⟩, step102722⟩, True.intro⟩, step102723⟩, step102724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82093 : Forces 17 181 15 [1,3,8,0,0,0,10,9,14,6,0,13,0,0,5,2] [] Required := by
  refine priced 9999 [(860,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(215,p 0x2184d6b0c98b50b5a489e58841842082102),(215,p 0x426b5a64c5a879a58841842082102),(108,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step82094 : Forces 17 181 15 [1,3,8,0,0,0,10,9,0,6,14,13,0,0,5,2] [] Required := by
  refine priced 10004 [(145,p 0x86141ac20d5906a8d9a940c49cbaa89041882084102),(580,p 0x86141ac1ad58d6a8c96940a49c9a268a41852082902),(145,p 0x10ba6b5854a4a089a58841842082102),(869,p 0xf9ad6894a46962108),(290,p 0x74d6b46962108)] ?_
  decide +kernel

theorem step82095 : Forces 17 181 15 [1,3,8,0,0,0,10,9,0,6,0,13,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a8c96940a49c9a268a41852082902),(555,p 0x85073483986cd5a8b96940a49c8a268a41852082902),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step82096 : Forces 17 181 15 [1,3,8,0,0,0,10,9,0,6,0,13,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step65647 : Forces 17 181 14 [1,3,8,0,0,0,10,9,0,6,0,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step82089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82090⟩, step82091⟩, step82092⟩, True.intro⟩, True.intro⟩, step82093⟩, True.intro⟩, step82094⟩, True.intro⟩, step82095⟩, step82096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65648 : Forces 17 181 14 [1,3,8,0,0,0,10,9,0,6,0,0,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e6a16cd5a8b96940a49c9a268a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step65649 : Forces 17 181 14 [1,3,8,0,0,0,10,9,0,6,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a46962108)] ?_
  decide +kernel

theorem step44913 : Forces 17 181 13 [1,3,8,0,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step65641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65642⟩, step65643⟩, step65644⟩, True.intro⟩, True.intro⟩, step65645⟩, True.intro⟩, step65646⟩, step65647⟩, step65648⟩, step65649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23985 : Forces 17 181 12 [1,3,8,0,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step44913
  decide +kernel

theorem step9847 : Forces 17 181 11 [1,3,8,0,0,0,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step23985
  decide +kernel

theorem step9848 : Forces 17 181 11 [1,3,8,0,0,0,0,9,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(102,p 0x218616cd5a862d231682aaaa68c41862083102),(102,p 0x218616cd5a862d231682aaa268c41852082902),(510,p 0x218616cd5a862d231682aaa268a41852082902),(102,p 0x218616cd5a862d22d682aaa268a41852082902),(102,p 0x2185b64c5a85ad22d682a89e68a41852082902),(102,p 0x10c2db262d42d692689e58841842082102),(307,p 0x216d92d6b1e6962108),(510,p 0xe9ad68b5ac6962108)] ?_
  decide +kernel

theorem step9849 : Forces 17 181 11 [1,3,8,0,0,0,0,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xeb6631825291e6962108)] ?_
  decide +kernel

theorem step9850 : Forces 17 181 11 [1,3,8,0,0,0,0,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x218506b0d9ab5192d282a9a268c41852082902),(2,p 0x218506b0d9ab5192d282a9a268a41852082902),(1,p 0x2174d6b0c98b51525282289a58841842082102),(2,p 0x1ce70b5ac79a294a),(2,p 0x318c)] ?_
  decide +kernel

theorem step9851 : Forces 17 181 11 [1,3,8,0,0,0,0,9,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd42d9ab5172d282a9a268a41852082902),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9852 : Forces 17 181 11 [1,3,8,0,0,0,0,9,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad625291e6962108)] ?_
  decide +kernel

theorem step3580 : Forces 17 181 10 [1,3,8,0,0,0,0,0,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(78,p 0x430c2f9ab50d5a4caeaa678e41872083902),(155,p 0x430c2f9ab50d5a4caeaa678c41862083102),(232,p 0x430c2e9ab50d5a4baeaa278c41862083102),(233,p 0x430c2d9ab50c5a4baa99e68a41852082902),(232,p 0x430b6c98b50b5a4aa689e58841842082102),(465,p 0x85b64b5ac89e6962108),(233,p 0x75b64b5ac79a294a)] ?_
  decide +kernel

theorem step3581 : Forces 17 181 10 [1,3,8,0,0,0,0,0,0,6,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x75b318c2689e6962108)] ?_
  decide +kernel

theorem step9853 : Forces 17 181 11 [1,3,8,0,0,0,0,0,0,6,0,9,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32caeaa678c41862083102),(4,p 0x430a0d621356a32baeaa278c41862083102),(12,p 0x430a0d61d356a32baa9a278c41852082902),(8,p 0x4309ad619316a2eaa689e58841842082102),(4,p 0x109ad6992d6a2a8a279a2108),(2,p 0x426b5a2d6b2689e6962108)] ?_
  decide +kernel

end Pure17L181
