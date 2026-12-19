import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22047 : Forces 17 181 12 [1,3,10,0,0,8,0,6,0,9,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e62678c41862083102),(4,p 0x2186184d5a8c96941728e62278c41862083102),(12,p 0x2186174d5a8c96941524e62278c41852082902),(8,p 0x2185b64c5a8b94941320e61e58841842082102),(4,p 0x85b6592d6a1494911ce61a2108),(2,p 0x85b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step22048 : Forces 17 181 12 [1,3,10,11,0,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x10c30c26ad464b4a0b9473111ca40c51862883142),(1,p 0x217db64c5a8a94941120e61a3148),(1,p 0x216db64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step42327 : Forces 17 181 13 [1,3,10,0,11,8,0,6,0,9,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0b94730939478c41862083102),(4,p 0x10c30c26ad464b4a0b94730839478c41862083102),(12,p 0x10c30ba6ad464b4a0a92730839478c41852082902),(8,p 0x10c2db262d45ca4a0990730739458841842082102),(4,p 0x216d964b5a852524473982108),(2,p 0x216d92d6b12948739c2108)] ?_
  decide +kernel

theorem step42328 : Forces 17 181 13 [1,3,10,12,11,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0b94730939439c8),(4,p 0x10c30c26ad464b4a0b94730839439c8),(12,p 0x10c30ba6ad464b4a0a92730839439c8),(8,p 0x8616d9316a2e52504c839839ca),(4,p 0x10b6cb25ad429292239cc),(2,p 0x10b6c96b5894a439ce)] ?_
  decide +kernel

theorem step42329 : Forces 17 181 13 [1,3,10,0,11,8,12,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(129,p 0x861861396a3262502d2716930a49489041882084102),(516,p 0x861861356a3262502d2714930949478c41862083102),(710,p 0x10b6c96b5894a42108),(774,p 0x6b5a)] ?_
  decide +kernel

theorem step42330 : Forces 17 181 13 [1,3,10,0,11,8,0,6,12,9,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x861861356a18b48c5a0b94730a39488c41862083102),(512,p 0x861861356a18b48c5a0b94730939478c41862083102),(103,p 0x86185b316a16b48b5a0a94730939478c41862083102),(564,p 0x10b6c96b58739c2108)] ?_
  decide +kernel

theorem step42331 : Forces 17 181 13 [1,3,10,0,11,8,0,6,0,9,12,0,0,0,5,2] [] Required := by
  refine priced 10003 [(566,p 0x86185062c6b1464c4a0b94730939478c41862083102),(189,p 0x86184d62c6b145cb4a0a92730839468c41862083102),(188,p 0x216cc6304a524473982108),(189,p 0x85b318c12948839c2108),(377,p 0x3a6b5a)] ?_
  decide +kernel

theorem step42332 : Forces 17 181 13 [1,3,10,0,11,8,0,6,0,9,0,12,0,0,5,2] [] Required := by
  refine priced 10000 [(110,p 0x86141ac4272d464c4a0b94730939478c41862083102),(275,p 0x86141ac4272d464c4a0a94730939478c41862083102),(110,p 0x86141ac426ad464c4a0a94730939478c41862083102),(274,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(165,p 0x84d6b45ad625292239cc),(165,p 0x1ce70b5ac39ce),(275,p 0x739c)] ?_
  decide +kernel

theorem step42333 : Forces 17 181 13 [1,3,10,0,11,8,0,6,0,9,0,0,12,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x8507350c272d464c4a0b94730939488c41862083102),(312,p 0x8507350ba6ad464b4a0a94730939478c41862083102),(156,p 0x8507350b66ad45cb4a0a92730839468c41852082902),(469,p 0xf738c96b5894a439ce),(469,p 0xe7385ad6)] ?_
  decide +kernel

theorem step42334 : Forces 17 181 13 [1,3,10,0,11,8,0,6,0,9,0,0,0,12,5,2] [] Required := by
  refine collision 4 6 13 16 19 ?_
  decide +kernel

theorem step22049 : Forces 17 181 12 [1,3,10,0,11,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42328⟩, True.intro⟩, True.intro⟩, step42329⟩, True.intro⟩, step42330⟩, True.intro⟩, step42331⟩, step42332⟩, step42333⟩, step42334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22050 : Forces 17 181 12 [1,3,10,0,0,8,11,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(288,p 0x10c30c282d46cd4a0624e2d262a89041882084102),(324,p 0x8616d9316a2a525025272258841842082102),(215,p 0x8616d92d6a2a525025271e48841842082102),(180,p 0x42eb6c96b51525281a48841842082102),(252,p 0x10badb25ad45494a06922106),(180,p 0x10b6db25ad45494a06922106),(180,p 0x1d6d92d6b162108),(287,p 0x366318)] ?_
  decide +kernel

theorem step22051 : Forces 17 181 12 [1,3,10,0,0,8,0,6,11,9,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10c30c26ad4316918b41728e62678c41862083102),(317,p 0x430b6c96b51320e61a58841842082102),(159,p 0x42db25ad61ce7162108)] ?_
  decide +kernel

theorem step42335 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step42336 : Forces 17 181 13 [1,3,10,12,0,8,0,6,0,9,11,0,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x86184e62c6b1464c4a0a94731118a40c51862883142),(1111,p 0x85d6cc62ca92941120e61a2948)] ?_
  decide +kernel

theorem step42337 : Forces 17 181 13 [1,3,10,0,12,8,0,6,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step42338 : Forces 17 181 13 [1,3,10,0,0,8,12,6,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step42339 : Forces 17 181 13 [1,3,10,0,0,8,0,6,12,9,11,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185062c6b14318918c41728e62678c41862083102),(1,p 0x2185b318b18c51320e61e58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step42340 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,11,12,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step100988 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,11,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100989 : Forces 17 181 16 [1,3,10,15,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127554 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127555 : Forces 17 181 17 [1,3,10,16,15,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154733 : Forces 17 181 18 [1,3,10,0,15,8,16,6,0,9,11,0,12,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154734 : Forces 17 181 18 [1,3,10,17,15,8,16,6,0,9,11,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step154735 : Forces 17 181 18 [1,3,10,0,15,8,16,6,17,9,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step154736 : Forces 17 181 18 [1,3,10,0,15,8,16,6,0,9,11,17,12,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x10a0e690730839641ca366a50312716930a49489041872083902)] ?_
  decide +kernel

theorem step154737 : Forces 17 181 18 [1,3,10,0,15,8,16,6,0,9,11,0,12,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127556 : Forces 17 181 17 [1,3,10,0,15,8,16,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step154733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154735⟩, True.intro⟩, True.intro⟩, step154736⟩, True.intro⟩, step154737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127557 : Forces 17 181 17 [1,3,10,0,15,8,0,6,16,9,11,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd427b16358a18c48c620b94730839468c41862083102),(1,p 0x850734d98c58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127558 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,11,16,12,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127559 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,11,0,12,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step100990 : Forces 17 181 16 [1,3,10,0,15,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step127554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127555⟩, True.intro⟩, True.intro⟩, step127556⟩, True.intro⟩, step127557⟩, True.intro⟩, True.intro⟩, step127558⟩, True.intro⟩, step127559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127560 : Forces 17 181 17 [1,3,10,0,0,8,15,6,0,9,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127561 : Forces 17 181 17 [1,3,10,16,0,8,15,6,0,9,11,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step154738 : Forces 17 181 18 [1,3,10,0,16,8,15,6,0,9,11,0,12,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154739 : Forces 17 181 18 [1,3,10,17,16,8,15,6,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step154740 : Forces 17 181 18 [1,3,10,0,16,8,15,6,17,9,11,0,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step154741 : Forces 17 181 18 [1,3,10,0,16,8,15,6,0,9,11,17,12,0,5,2] [] Required := by
  refine collision 5 8 11 13 29 ?_
  decide +kernel

theorem step154742 : Forces 17 181 18 [1,3,10,0,16,8,15,6,0,9,11,0,12,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step127562 : Forces 17 181 17 [1,3,10,0,16,8,15,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step154738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154740⟩, True.intro⟩, True.intro⟩, step154741⟩, True.intro⟩, step154742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127563 : Forces 17 181 17 [1,3,10,0,0,8,15,6,16,9,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step127564 : Forces 17 181 17 [1,3,10,0,0,8,15,6,0,9,11,16,12,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739464c4a05a4e29262278c41862083102)] ?_
  decide +kernel

theorem step127565 : Forces 17 181 17 [1,3,10,0,0,8,15,6,0,9,11,0,12,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100991 : Forces 17 181 16 [1,3,10,0,0,8,15,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step127560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127561⟩, step127562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127563⟩, True.intro⟩, True.intro⟩, step127564⟩, True.intro⟩, step127565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100992 : Forces 17 181 16 [1,3,10,0,0,8,0,6,15,9,11,0,12,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step100993 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,11,15,12,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x42839a41cc20e58e728c98941728e62678c41862083102),(322,p 0x2141cd20e61072cc98941728e62278c41862083102),(81,p 0x2141cd20e61072cc96941524e62268c41862083102),(161,p 0x850734a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step100994 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,11,0,12,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step80724 : Forces 17 181 15 [1,3,10,0,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step100988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100989⟩, step100990⟩, True.intro⟩, step100991⟩, True.intro⟩, step100992⟩, True.intro⟩, True.intro⟩, step100993⟩, True.intro⟩, step100994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64029 : Forces 17 181 14 [1,3,10,0,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step80724
  decide +kernel

theorem step42341 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step64029
  decide +kernel

theorem step42342 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,11,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step22052 : Forces 17 181 12 [1,3,10,0,0,8,0,6,0,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42336⟩, step42337⟩, True.intro⟩, step42338⟩, True.intro⟩, step42339⟩, True.intro⟩, True.intro⟩, step42340⟩, step42341⟩, step42342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42343 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,0,11,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step42344 : Forces 17 181 13 [1,3,10,12,0,8,0,6,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(769,p 0x42d9ad6192d6a2a4a50447398314a)] ?_
  decide +kernel

theorem step42345 : Forces 17 181 13 [1,3,10,0,12,8,0,6,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 10000 [(110,p 0x86141ac4272d464c4a0b94730939478c41862083102),(275,p 0x86141ac4272d464c4a0a94730939478c41862083102),(110,p 0x86141ac426ad464c4a0a94730939478c41862083102),(274,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(165,p 0x84d6b45ad625292239cc),(165,p 0x1ce70b5ac39ce),(275,p 0x739c)] ?_
  decide +kernel

theorem step42346 : Forces 17 181 13 [1,3,10,0,0,8,12,6,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(288,p 0x86141ac4282d46cd4a0624e2d262a89041882084102),(14,p 0x86141ac3a6ad45cb4a0524e29262268c41852082902),(14,p 0x86141ac3a6ad45cb4a0524e25262268841842082102),(14,p 0x86141ac366ad45cb4a0524e25262268841842082102),(27,p 0x4309cd61b316a2a525025271e58841842082102),(701,p 0x4309ad619316a2a525025271e58841842082102),(27,p 0x4309ad619316a2a525025271e48841842082102),(179,p 0x2174d6b0c96b51325281a2108)] ?_
  decide +kernel

theorem step42347 : Forces 17 181 13 [1,3,10,0,0,8,0,6,12,9,0,11,0,0,5,2] [] Required := by
  refine priced 10001 [(51,p 0x86141ac426ad4316918b41728e62678c41862083102),(51,p 0x86141ac3a6ad4316918b41528e62278c41862083102),(254,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(51,p 0x86141ac366ad4316916b41528e62268c41862083102),(204,p 0x86141ac366ad4316916b41528e62268a41852082902),(254,p 0x86141ac366ad4316916b41528e61e68a41852082902),(51,p 0x86141ac3662d4316916b41528e61e68a41852082902),(254,p 0x84d6b4c96b5111ce61a2108),(179,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step42348 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,12,11,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step42349 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,0,11,12,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x850734839884e5a8d98941728e62288c41862083102),(162,p 0x850734839884e5a8c98941528e62278c41862083102),(564,p 0x85073483986cd5a8b96941524e62268a41852082902),(81,p 0x85073483986cd5a8b96941524e62268a41842082102),(322,p 0x39ce)] ?_
  decide +kernel

theorem step100995 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,0,11,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step100996 : Forces 17 181 16 [1,3,10,15,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine priced 10005 [(556,p 0x2141ac366ad464b4a0a92731118a40c51862883142),(1111,p 0x3a6b5864b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step127566 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,0,11,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127567 : Forces 17 181 17 [1,3,10,16,15,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step127568 : Forces 17 181 17 [1,3,10,0,15,8,16,6,0,9,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step127569 : Forces 17 181 17 [1,3,10,0,15,8,0,6,16,9,0,11,0,12,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d61d356a18b48c5a0a94730939468c41862083102),(834,p 0x1ad68b5ac39ce)] ?_
  decide +kernel

theorem step171811 : Forces 17 181 19 [1,3,10,0,15,8,0,6,0,9,16,11,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step171812 : Forces 17 181 19 [1,3,10,18,15,8,0,6,0,9,16,11,0,12,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d60e6ac6b5464b4a0a92730839439c8),(769,p 0xd9ad61525282239cc)] ?_
  decide +kernel

theorem step177768 : Forces 17 181 21 [1,3,10,0,15,8,18,6,0,9,16,11,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step177769 : Forces 17 181 21 [1,3,10,20,15,8,18,6,0,9,16,11,0,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac1cd58d6a8c96940a49c4a4c),(715,p 0x1d35ac2a5250)] ?_
  decide +kernel

theorem step177770 : Forces 17 181 21 [1,3,10,0,15,8,18,6,20,9,16,11,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step177771 : Forces 17 181 21 [1,3,10,0,15,8,18,6,0,9,16,11,20,12,5,2] [] Required := by
  refine collision 5 8 12 14 32 ?_
  decide +kernel

theorem step176880 : Forces 17 181 20 [1,3,10,0,15,8,18,6,0,9,16,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step177768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171813 : Forces 17 181 19 [1,3,10,0,15,8,18,6,0,9,16,11,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176880
  decide +kernel

theorem step171814 : Forces 17 181 19 [1,3,10,0,15,8,0,6,18,9,16,11,0,12,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step171815 : Forces 17 181 19 [1,3,10,0,15,8,0,6,0,9,16,11,18,12,5,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0a94730839478c41862083102),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step154743 : Forces 17 181 18 [1,3,10,0,15,8,0,6,0,9,16,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step171811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171812⟩, True.intro⟩, True.intro⟩, step171813⟩, True.intro⟩, step171814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127570 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,16,11,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step154743
  decide +kernel

theorem step127571 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,0,11,16,12,5,2] [] Required := by
  refine priced 10002 [(390,p 0x4272d464c4a0a94730939478c41862083102),(389,p 0x366ad45cb4a0a92730839468a41852082902),(260,p 0x3262d454a4a0890730739458841842082102),(130,p 0x192d6a2a4a504483982108)] ?_
  decide +kernel

theorem step100997 : Forces 17 181 16 [1,3,10,0,15,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step127566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127567⟩, True.intro⟩, True.intro⟩, step127568⟩, True.intro⟩, step127569⟩, True.intro⟩, step127570⟩, True.intro⟩, step127571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100998 : Forces 17 181 16 [1,3,10,0,0,8,15,6,0,9,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step100999 : Forces 17 181 16 [1,3,10,0,0,8,0,6,15,9,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step127572 : Forces 17 181 17 [1,3,10,0,0,8,0,6,0,9,15,11,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127573 : Forces 17 181 17 [1,3,10,16,0,8,0,6,0,9,15,11,0,12,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step127574 : Forces 17 181 17 [1,3,10,0,16,8,0,6,0,9,15,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127575 : Forces 17 181 17 [1,3,10,0,0,8,16,6,0,9,15,11,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step127576 : Forces 17 181 17 [1,3,10,0,0,8,0,6,16,9,15,11,0,12,5,2] [] Required := by
  refine priced 10004 [(690,p 0x42835839ab1ad51528e62268c41862083102),(230,p 0x109ad61320e61a48841842082102),(57,p 0xd9ad61120e61a48841842082102),(575,p 0xd9ad6111ce61a2108)] ?_
  decide +kernel

theorem step127577 : Forces 17 181 17 [1,3,10,0,0,8,0,6,0,9,15,11,16,12,5,2] [] Required := by
  refine collision 9 12 12 16 35 ?_
  decide +kernel

theorem step101000 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,15,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step127572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127573⟩, step127574⟩, True.intro⟩, step127575⟩, True.intro⟩, step127576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101001 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,0,11,15,12,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74d5a8c96941524e62268c41852082902),(166,p 0x6cd5a8b96941524e62268a41852082902),(334,p 0x64c5a8a94941120e61e58841842082102),(166,p 0x64b5a8a92941120e61a2108),(167,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step80725 : Forces 17 181 15 [1,3,10,0,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step100995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100996⟩, step100997⟩, True.intro⟩, step100998⟩, True.intro⟩, step100999⟩, True.intro⟩, step101000⟩, True.intro⟩, step101001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64030 : Forces 17 181 14 [1,3,10,0,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step80725
  decide +kernel

theorem step42350 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step64030
  decide +kernel

theorem step22053 : Forces 17 181 12 [1,3,10,0,0,8,0,6,0,9,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step42343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42344⟩, step42345⟩, True.intro⟩, step42346⟩, True.intro⟩, step42347⟩, True.intro⟩, step42348⟩, True.intro⟩, step42349⟩, step42350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42351 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step42352 : Forces 17 181 13 [1,3,10,12,0,8,0,6,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 10003 [(690,p 0x8507350ba6ad464b4a0a94731118a40c51862883142),(172,p 0x10a0e69b6cc5a8b94941320e61e2948),(172,p 0x10a0e69b6cc5a8a94941120e61a2948),(173,p 0x10a0e69b64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step42353 : Forces 17 181 13 [1,3,10,0,12,8,0,6,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 999999 [(3745,p 0x8507350c282d46cc4a0b96730a39489041882084102),(24719,p 0x8507350c26ad464c4a0b94730939478c41862083102),(749,p 0x8507350be6ad45cb4a0a94730939478c41862083102),(4495,p 0x8507350ba6ad45cb4a0a94730939478c41862083102),(749,p 0x8507350ba6ad45cb4a0a92730839478c41862083102),(58427,p 0x8507350b66ad45cb4a0a92730839468a41852082902),(60674,p 0xe7385ad6)] ?_
  decide +kernel

theorem step42354 : Forces 17 181 13 [1,3,10,0,0,8,12,6,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 10000 [(337,p 0x8507350c282d46cd4a0624e2d262a89041882084102),(173,p 0x8507350b66ad45ca4a0524e25262268a41842082102),(8,p 0x42839a6d9316a2e525025272258841842082102),(33,p 0x42839a6d92d6a2a525025272258841842082102),(8,p 0x42839a6d92d6a2a525025271e58841842082102),(411,p 0x2141cd36c96b51529281a48841842082102),(157,p 0x2139cd36b96b51325281a2108)] ?_
  decide +kernel

theorem step42355 : Forces 17 181 13 [1,3,10,0,0,8,0,6,12,9,0,0,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x8507350b66ad4316916b41528e62268c41852082902),(477,p 0x41ce325ad61ce7162108)] ?_
  decide +kernel

theorem step101002 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,12,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step101003 : Forces 17 181 16 [1,3,10,15,0,8,0,6,0,9,12,0,11,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127578 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,12,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127579 : Forces 17 181 17 [1,3,10,16,15,8,0,6,0,9,12,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154744 : Forces 17 181 18 [1,3,10,0,15,8,16,6,0,9,12,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154745 : Forces 17 181 18 [1,3,10,17,15,8,16,6,0,9,12,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step154746 : Forces 17 181 18 [1,3,10,0,15,8,16,6,17,9,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step154747 : Forces 17 181 18 [1,3,10,0,15,8,16,6,0,9,12,17,11,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x10a0e690730839641ca366a50312716930a49489041872083902)] ?_
  decide +kernel

theorem step154748 : Forces 17 181 18 [1,3,10,0,15,8,16,6,0,9,12,0,11,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127580 : Forces 17 181 17 [1,3,10,0,15,8,16,6,0,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step154744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154746⟩, True.intro⟩, True.intro⟩, step154747⟩, True.intro⟩, step154748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127581 : Forces 17 181 17 [1,3,10,0,15,8,0,6,16,9,12,0,11,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(285,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(572,p 0x850734d9ac58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127582 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,12,16,11,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127583 : Forces 17 181 17 [1,3,10,0,15,8,0,6,0,9,12,0,11,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step101004 : Forces 17 181 16 [1,3,10,0,15,8,0,6,0,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step127578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127579⟩, True.intro⟩, True.intro⟩, step127580⟩, True.intro⟩, step127581⟩, True.intro⟩, True.intro⟩, step127582⟩, True.intro⟩, step127583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101005 : Forces 17 181 16 [1,3,10,0,0,8,15,6,0,9,12,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step101006 : Forces 17 181 16 [1,3,10,0,0,8,0,6,15,9,12,0,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step101007 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,12,15,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102)] ?_
  decide +kernel

theorem step127584 : Forces 17 181 17 [1,3,10,0,0,8,0,6,0,9,12,0,11,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step127585 : Forces 17 181 17 [1,3,10,16,0,8,0,6,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 2 4 12 14 26 ?_
  decide +kernel

theorem step154749 : Forces 17 181 18 [1,3,10,0,16,8,0,6,0,9,12,0,11,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154750 : Forces 17 181 18 [1,3,10,17,16,8,0,6,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 3 5 12 16 33 ?_
  decide +kernel

theorem step154751 : Forces 17 181 18 [1,3,10,0,16,8,17,6,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 5 8 12 15 31 ?_
  decide +kernel

theorem step154752 : Forces 17 181 18 [1,3,10,0,16,8,0,6,17,9,12,0,11,15,5,2] [] Required := by
  refine collision 8 10 12 14 26 ?_
  decide +kernel

theorem step154753 : Forces 17 181 18 [1,3,10,0,16,8,0,6,0,9,12,17,11,15,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0b94730839478c41862083102)] ?_
  decide +kernel

theorem step127586 : Forces 17 181 17 [1,3,10,0,16,8,0,6,0,9,12,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step154749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154750⟩, True.intro⟩, True.intro⟩, step154751⟩, True.intro⟩, step154752⟩, True.intro⟩, True.intro⟩, step154753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127587 : Forces 17 181 17 [1,3,10,0,0,8,16,6,0,9,12,0,11,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127588 : Forces 17 181 17 [1,3,10,0,0,8,0,6,16,9,12,0,11,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127589 : Forces 17 181 17 [1,3,10,0,0,8,0,6,0,9,12,16,11,15,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98941728e62278c41862083102),(333,p 0xa94941120e61a48841842082102),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step101008 : Forces 17 181 16 [1,3,10,0,0,8,0,6,0,9,12,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step127584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127585⟩, step127586⟩, True.intro⟩, step127587⟩, True.intro⟩, step127588⟩, True.intro⟩, True.intro⟩, step127589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80726 : Forces 17 181 15 [1,3,10,0,0,8,0,6,0,9,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101003⟩, step101004⟩, True.intro⟩, step101005⟩, True.intro⟩, step101006⟩, True.intro⟩, True.intro⟩, step101007⟩, True.intro⟩, step101008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64031 : Forces 17 181 14 [1,3,10,0,0,8,0,6,0,9,12,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step80726
  decide +kernel

theorem step42356 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,12,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step64031
  decide +kernel

theorem step42357 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,0,12,11,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x850734839884e5a8d98941728e62288c41862083102),(162,p 0x850734839884e5a8c98941528e62278c41862083102),(564,p 0x85073483986cd5a8b96941524e62268a41852082902),(81,p 0x85073483986cd5a8b96941524e62268a41842082102),(322,p 0x39ce)] ?_
  decide +kernel

theorem step42358 : Forces 17 181 13 [1,3,10,0,0,8,0,6,0,9,0,0,11,12,5,2] [] Required := by
  refine priced 10000 [(357,p 0x2174d5a8c96941524e62268c41862083102),(510,p 0x216cc5a8b94941320e62268a41842082102),(306,p 0x1b64b5a8b94941120e61a58841842082102),(460,p 0x1b5cb5a8a92941120e61a2108),(153,p 0x6572d6a2a4a501ce71a2108)] ?_
  decide +kernel

theorem step22054 : Forces 17 181 12 [1,3,10,0,0,8,0,6,0,9,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step42351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42352⟩, step42353⟩, True.intro⟩, step42354⟩, True.intro⟩, step42355⟩, True.intro⟩, step42356⟩, step42357⟩, True.intro⟩, step42358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22055 : Forces 17 181 12 [1,3,10,0,0,8,0,6,0,9,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9104 : Forces 17 181 11 [1,3,10,0,0,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22048⟩, step22049⟩, True.intro⟩, step22050⟩, True.intro⟩, step22051⟩, True.intro⟩, step22052⟩, step22053⟩, step22054⟩, step22055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9105 : Forces 17 181 11 [1,3,0,10,0,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 99 [(5,p 0x2186184d5a8c98941728e622414834618830c2),(1,p 0x218616cc5a8b96941524e61e31482c518828c2),(2,p 0x2185b64c5a8b94941320e61e314824418820c2),(1,p 0x2185b64c5a8a94941320e61e314824418820c2),(2,p 0x2185b64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step9106 : Forces 17 181 11 [1,3,0,0,10,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(443,p 0x2186184e5a8c98941728e612729134618830c2),(130,p 0x2186174d5a8c96941528e612728f34618830c2),(156,p 0x2186174d5a8b96941524e610728d34618830c2),(235,p 0x10bacae5ad45494a088e73091c318818c2),(130,p 0x10b6c96b5894a439ce1c318818c2),(52,p 0x74d6b45ad61c318818c2)] ?_
  decide +kernel

theorem step9107 : Forces 17 181 11 [1,3,0,0,0,8,10,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(307,p 0x218618505a8d98940c49c5a4c55144818840c2),(132,p 0x2186174d5a8b94940a49c4a4c44d24418820c2),(263,p 0x10c2eb262d45ca4a04a4e3cb24418820c2),(87,p 0x10c2db262d45ca4a04a4e3cb24418820c2),(264,p 0x10c2db262d454a4a04a4e3cb24418820c2)] ?_
  decide +kernel

theorem step9108 : Forces 17 181 11 [1,3,0,0,0,8,0,6,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(543,p 0x2186184d5a862d231682e51cc4cf34618830c2),(109,p 0x218616cc5a862d22d682a51cc44d2c518828c2),(109,p 0x10c2eb262d42d692641cc3cd24418820c2),(109,p 0x10c2eb25ad42d692641cc34d24418820c2),(108,p 0x10c2db25ad42d692641cc34b24418820c2),(109,p 0x85b64b5ac39ce2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
