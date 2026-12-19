import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22308 : Forces 17 181 12 [1,3,10,0,0,9,0,6,0,8,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e62678c41862083102),(4,p 0x2186184d5a8c96941728e62278c41862083102),(12,p 0x2186174d5a8c96941524e62278c41852082902),(8,p 0x2185b64c5a8b94941320e61e58841842082102),(4,p 0x85b6592d6a1494911ce61a2108),(2,p 0x85b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step22309 : Forces 17 181 12 [1,3,10,11,0,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x10c30c26ad464b4a0b9473111ca40c51862883142),(1,p 0x217db64c5a8a94941120e61a3148),(1,p 0x216db64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step42662 : Forces 17 181 13 [1,3,10,0,11,9,0,6,0,8,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0b94730939478c41862083102),(4,p 0x10c30c26ad464b4a0b94730839478c41862083102),(12,p 0x10c30ba6ad464b4a0a92730839478c41852082902),(8,p 0x10c2db262d45ca4a0990730739458841842082102),(4,p 0x216d964b5a852524473982108),(2,p 0x216d92d6b12948739c2108)] ?_
  decide +kernel

theorem step42663 : Forces 17 181 13 [1,3,10,12,11,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a0b94730939439c8),(4,p 0x10c30c26ad464b4a0b94730839439c8),(12,p 0x10c30ba6ad464b4a0a92730839439c8),(8,p 0x8616d9316a2e52504c839839ca),(4,p 0x10b6cb25ad429292239cc),(2,p 0x10b6c96b5894a439ce)] ?_
  decide +kernel

theorem step42664 : Forces 17 181 13 [1,3,10,0,11,9,12,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(30,p 0x861861416a3662502d2716930a49489041882084102),(418,p 0x86185d356a3262502d2714930a49488c41862083102),(165,p 0x86185d356a2e5a502d2714930949488c41862083102),(1241,p 0x42db2b96b5094a42108),(284,p 0xdb25ad6),(1270,p 0x366318),(284,p 0x6b5a)] ?_
  decide +kernel

theorem step42665 : Forces 17 181 13 [1,3,10,0,11,9,0,6,12,8,0,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step42666 : Forces 17 181 13 [1,3,10,0,11,9,0,6,0,8,12,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step42667 : Forces 17 181 13 [1,3,10,0,11,9,0,6,0,8,0,12,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x86141ac4272d464c4a0a94730939488c41862083102),(371,p 0x86141ac3e6ad464c4a0a94730939478c41862083102),(370,p 0x2135ad16b5894a441ce)] ?_
  decide +kernel

theorem step42668 : Forces 17 181 13 [1,3,10,0,11,9,0,6,0,8,0,0,12,0,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8507350c26ad464c4a0b94730939478c41862083102),(104,p 0x8507350b66ad45cb4a0a92730839468c41862083102),(521,p 0x8507350b66ad45cb4a0a92730839468a41852082902),(312,p 0x1ce70b5ac39ce),(312,p 0xe7385ad6)] ?_
  decide +kernel

theorem step42669 : Forces 17 181 13 [1,3,10,0,11,9,0,6,0,8,0,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step22310 : Forces 17 181 12 [1,3,10,0,11,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42663⟩, True.intro⟩, True.intro⟩, step42664⟩, True.intro⟩, step42665⟩, True.intro⟩, step42666⟩, step42667⟩, step42668⟩, step42669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22311 : Forces 17 181 12 [1,3,10,0,0,9,11,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(288,p 0x10c30c282d46cd4a0624e2d262a89041882084102),(324,p 0x8616d9316a2a525025272258841842082102),(215,p 0x8616d92d6a2a525025271e48841842082102),(180,p 0x42eb6c96b51525281a48841842082102),(252,p 0x10badb25ad45494a06922106),(180,p 0x10b6db25ad45494a06922106),(180,p 0x1d6d92d6b162108),(287,p 0x366318)] ?_
  decide +kernel

theorem step22312 : Forces 17 181 12 [1,3,10,0,0,9,0,6,11,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10c30c26ad4316918b41728e62678c41862083102),(317,p 0x430b6c96b51320e61a58841842082102),(159,p 0x42db25ad61ce7162108)] ?_
  decide +kernel

theorem step42670 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,11,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step42671 : Forces 17 181 13 [1,3,10,12,0,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x86184e62c6b1464c4a0a94731118a40c51862883142),(1111,p 0x85d6cc62ca92941120e61a2948)] ?_
  decide +kernel

theorem step101159 : Forces 17 181 16 [1,3,10,0,12,9,0,6,0,8,11,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step101160 : Forces 17 181 16 [1,3,10,15,12,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step101161 : Forces 17 181 16 [1,3,10,0,12,9,15,6,0,8,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step101162 : Forces 17 181 16 [1,3,10,0,12,9,0,6,15,8,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step101163 : Forces 17 181 16 [1,3,10,0,12,9,0,6,0,8,11,15,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step127778 : Forces 17 181 17 [1,3,10,0,12,9,0,6,0,8,11,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127779 : Forces 17 181 17 [1,3,10,16,12,9,0,6,0,8,11,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127780 : Forces 17 181 17 [1,3,10,0,12,9,16,6,0,8,11,0,15,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141cd428316418a366a50312716930a49489041882084102),(1,p 0x850734d9ac58c628b94940949c58841842082102)] ?_
  decide +kernel

theorem step127781 : Forces 17 181 17 [1,3,10,0,12,9,0,6,16,8,11,0,15,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd427b16358a18c48c620b94730839468c41862083102),(1,p 0x850734d98c58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127782 : Forces 17 181 17 [1,3,10,0,12,9,0,6,0,8,11,16,15,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step127783 : Forces 17 181 17 [1,3,10,0,12,9,0,6,0,8,11,0,15,16,5,2] [] Required := by
  refine collision 4 6 13 15 21 ?_
  decide +kernel

theorem step101164 : Forces 17 181 16 [1,3,10,0,12,9,0,6,0,8,11,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127779⟩, True.intro⟩, True.intro⟩, step127780⟩, True.intro⟩, step127781⟩, True.intro⟩, True.intro⟩, step127782⟩, True.intro⟩, step127783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127784 : Forces 17 181 17 [1,3,10,0,12,9,0,6,0,8,11,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939478c41862083102),(4,p 0x2185062c6b1464b4a0b94730839478c41862083102),(12,p 0x2184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x216cc62c63145ca4a0990730739458841842082102),(4,p 0x1b64c62c52524473982108),(2,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step127785 : Forces 17 181 17 [1,3,10,16,12,9,0,6,0,8,11,0,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c8),(4,p 0x2185062c6b1464b4a0b94730839439c8),(12,p 0x2184e62c6b1464b4a0a92730839439c8),(8,p 0x10b66316318a2e52504c839839ca),(4,p 0xdb2631629292239cc),(2,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step127786 : Forces 17 181 17 [1,3,10,0,12,9,16,6,0,8,11,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127787 : Forces 17 181 17 [1,3,10,0,12,9,0,6,16,8,11,0,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127788 : Forces 17 181 17 [1,3,10,0,12,9,0,6,0,8,11,16,0,15,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step154934 : Forces 17 181 18 [1,3,10,0,12,9,0,6,0,8,11,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154935 : Forces 17 181 18 [1,3,10,17,12,9,0,6,0,8,11,0,16,15,5,2] [] Required := by
  refine collision 3 6 12 16 38 ?_
  decide +kernel

theorem step154936 : Forces 17 181 18 [1,3,10,0,12,9,17,6,0,8,11,0,16,15,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step154937 : Forces 17 181 18 [1,3,10,0,12,9,0,6,17,8,11,0,16,15,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step154938 : Forces 17 181 18 [1,3,10,0,12,9,0,6,0,8,11,17,16,15,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step127789 : Forces 17 181 17 [1,3,10,0,12,9,0,6,0,8,11,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step154934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154935⟩, True.intro⟩, True.intro⟩, step154936⟩, True.intro⟩, step154937⟩, True.intro⟩, True.intro⟩, step154938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101165 : Forces 17 181 16 [1,3,10,0,12,9,0,6,0,8,11,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step127784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127785⟩, True.intro⟩, True.intro⟩, step127786⟩, True.intro⟩, step127787⟩, True.intro⟩, True.intro⟩, step127788⟩, step127789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80824 : Forces 17 181 15 [1,3,10,0,12,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101160⟩, True.intro⟩, True.intro⟩, step101161⟩, True.intro⟩, step101162⟩, True.intro⟩, True.intro⟩, step101163⟩, step101164⟩, step101165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64141 : Forces 17 181 14 [1,3,10,0,12,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step80824
  decide +kernel

theorem step42672 : Forces 17 181 13 [1,3,10,0,12,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step64141
  decide +kernel

theorem step42673 : Forces 17 181 13 [1,3,10,0,0,9,12,6,0,8,11,0,0,0,5,2] [] Required := by
  refine priced 10008 [(275,p 0x86185062c83146cd4a0624e2d262e89041882084102),(75,p 0x86185062c83146cc4a05a4e2d262a89041882084102),(224,p 0x430b66b16318a2e525025271e58841842082102),(150,p 0x2185b358b18c51529281a48841842082102),(225,p 0x2185b318b18c51529281a48841842082102),(387,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step42674 : Forces 17 181 13 [1,3,10,0,0,9,0,6,12,8,11,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185062c6b14318918c41728e62678c41862083102),(1,p 0x2185b318b18c51320e61e58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step42675 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,11,12,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step101166 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,11,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step101167 : Forces 17 181 16 [1,3,10,15,0,9,0,6,0,8,11,0,12,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127790 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127791 : Forces 17 181 17 [1,3,10,16,15,9,0,6,0,8,11,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154939 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,11,0,12,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154940 : Forces 17 181 18 [1,3,10,17,15,9,16,6,0,8,11,0,12,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step154941 : Forces 17 181 18 [1,3,10,0,15,9,16,6,17,8,11,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step154942 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,11,17,12,0,5,2] [] Required := by
  refine collision 4 7 10 13 40 ?_
  decide +kernel

theorem step154943 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,11,0,12,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step127792 : Forces 17 181 17 [1,3,10,0,15,9,16,6,0,8,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step154939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154941⟩, True.intro⟩, True.intro⟩, step154942⟩, True.intro⟩, step154943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127793 : Forces 17 181 17 [1,3,10,0,15,9,0,6,16,8,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step127794 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,11,16,12,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step154944 : Forces 17 181 18 [1,3,10,0,15,9,0,6,0,8,11,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154945 : Forces 17 181 18 [1,3,10,17,15,9,0,6,0,8,11,0,12,16,5,2] [] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939439c8),(4,p 0x85062c6b1464b4a0b94730839439c8),(12,p 0x84e62c6b1464b4a0a92730839439c8),(8,p 0x366316318a2e52504c839839ca),(4,p 0x32631629292239cc),(2,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step154946 : Forces 17 181 18 [1,3,10,0,15,9,17,6,0,8,11,0,12,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154947 : Forces 17 181 18 [1,3,10,0,15,9,0,6,17,8,11,0,12,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154948 : Forces 17 181 18 [1,3,10,0,15,9,0,6,0,8,11,17,12,16,5,2] [] Required := by
  refine collision 10 12 12 14 28 ?_
  decide +kernel

theorem step127795 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,11,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step154944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154945⟩, True.intro⟩, True.intro⟩, step154946⟩, True.intro⟩, step154947⟩, True.intro⟩, True.intro⟩, step154948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101168 : Forces 17 181 16 [1,3,10,0,15,9,0,6,0,8,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step127790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127791⟩, True.intro⟩, True.intro⟩, step127792⟩, True.intro⟩, step127793⟩, True.intro⟩, True.intro⟩, step127794⟩, True.intro⟩, step127795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127796 : Forces 17 181 17 [1,3,10,0,0,9,15,6,0,8,11,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127797 : Forces 17 181 17 [1,3,10,16,0,9,15,6,0,8,11,0,12,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step154949 : Forces 17 181 18 [1,3,10,0,16,9,15,6,0,8,11,0,12,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154950 : Forces 17 181 18 [1,3,10,17,16,9,15,6,0,8,11,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step154951 : Forces 17 181 18 [1,3,10,0,16,9,15,6,17,8,11,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step154952 : Forces 17 181 18 [1,3,10,0,16,9,15,6,0,8,11,17,12,0,5,2] [] Required := by
  refine collision 4 7 10 13 40 ?_
  decide +kernel

theorem step154953 : Forces 17 181 18 [1,3,10,0,16,9,15,6,0,8,11,0,12,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127798 : Forces 17 181 17 [1,3,10,0,16,9,15,6,0,8,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step154949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154951⟩, True.intro⟩, True.intro⟩, step154952⟩, True.intro⟩, step154953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127799 : Forces 17 181 17 [1,3,10,0,0,9,15,6,16,8,11,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step127800 : Forces 17 181 17 [1,3,10,0,0,9,15,6,0,8,11,16,12,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739464c4a05a4e29262278c41862083102)] ?_
  decide +kernel

theorem step127801 : Forces 17 181 17 [1,3,10,0,0,9,15,6,0,8,11,0,12,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step101169 : Forces 17 181 16 [1,3,10,0,0,9,15,6,0,8,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step127796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127797⟩, step127798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127799⟩, True.intro⟩, True.intro⟩, step127800⟩, True.intro⟩, step127801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101170 : Forces 17 181 16 [1,3,10,0,0,9,0,6,15,8,11,0,12,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step101171 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,11,15,12,0,5,2] [] Required := by
  refine priced 84 [(2,p 0x42839a41cc20e590728d9894172ce62688c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(1,p 0x850734a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step101172 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,11,0,12,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac58c628b94941120e61e58841842082102)] ?_
  decide +kernel

theorem step80825 : Forces 17 181 15 [1,3,10,0,0,9,0,6,0,8,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step101166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101167⟩, step101168⟩, True.intro⟩, step101169⟩, True.intro⟩, step101170⟩, True.intro⟩, True.intro⟩, step101171⟩, True.intro⟩, step101172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64142 : Forces 17 181 14 [1,3,10,0,0,9,0,6,0,8,11,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step80825
  decide +kernel

theorem step42676 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,11,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step64142
  decide +kernel

theorem step42677 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,11,0,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step22313 : Forces 17 181 12 [1,3,10,0,0,9,0,6,0,8,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42671⟩, step42672⟩, True.intro⟩, step42673⟩, True.intro⟩, step42674⟩, True.intro⟩, True.intro⟩, step42675⟩, step42676⟩, step42677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42678 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,0,11,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step42679 : Forces 17 181 13 [1,3,10,12,0,9,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x10ba6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step42680 : Forces 17 181 13 [1,3,10,0,12,9,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x86141ac3e6ad464c4a0a94730939478c41862083102),(769,p 0xe9ad68b5ac39ce),(770,p 0x739c)] ?_
  decide +kernel

theorem step42681 : Forces 17 181 13 [1,3,10,0,0,9,12,6,0,8,0,11,0,0,5,2] [] Required := by
  refine priced 9994 [(312,p 0x86141ac4282d46cd4a0624e2d262a89041882084102),(625,p 0x4309cd619316a2a525025271e58841842082102),(313,p 0x85b35ac325ad45494a06922106)] ?_
  decide +kernel

theorem step42682 : Forces 17 181 13 [1,3,10,0,0,9,0,6,12,8,0,11,0,0,5,2] [] Required := by
  refine priced 10001 [(51,p 0x86141ac426ad4316918b41728e62678c41862083102),(51,p 0x86141ac3a6ad4316918b41528e62278c41862083102),(254,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(51,p 0x86141ac366ad4316916b41528e62268c41862083102),(204,p 0x86141ac366ad4316916b41528e62268a41852082902),(254,p 0x86141ac366ad4316916b41528e61e68a41852082902),(51,p 0x86141ac3662d4316916b41528e61e68a41852082902),(254,p 0x84d6b4c96b5111ce61a2108),(179,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step42683 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,12,11,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step42684 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,0,11,12,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x850734839884e5a8d98941728e62288c41862083102),(162,p 0x850734839884e5a8c98941528e62278c41862083102),(564,p 0x85073483986cd5a8b96941524e62268a41852082902),(81,p 0x85073483986cd5a8b96941524e62268a41842082102),(322,p 0x39ce)] ?_
  decide +kernel

theorem step101173 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,0,11,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step101174 : Forces 17 181 16 [1,3,10,15,0,9,0,6,0,8,0,11,0,12,5,2] [] Required := by
  refine priced 10003 [(667,p 0x2141ac3a6ad464c4a0a9473111ca40c51862883142),(666,p 0xe9ad6192d6a2a4a50448398314a)] ?_
  decide +kernel

theorem step127802 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,0,11,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939478c41862083102),(4,p 0x2141ac426ad464b4a0b94730839478c41862083102),(12,p 0x2141ac3a6ad464b4a0a92730839478c41852082902),(8,p 0x2135ac3262d45ca4a0990730739458841842082102),(4,p 0x6b5a64b5a852524473982108),(2,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step127803 : Forces 17 181 17 [1,3,10,16,15,9,0,6,0,8,0,11,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a0b94730939439c8),(4,p 0x2141ac426ad464b4a0b94730839439c8),(12,p 0x2141ac3a6ad464b4a0a92730839439c8),(8,p 0x109ad619316a2e52504c839839ca),(4,p 0x35ad325ad429292239cc),(2,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step171826 : Forces 17 181 19 [1,3,10,0,15,9,16,6,0,8,0,11,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step171827 : Forces 17 181 19 [1,3,10,18,15,9,16,6,0,8,0,11,0,12,5,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step171828 : Forces 17 181 19 [1,3,10,0,15,9,16,6,18,8,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step177775 : Forces 17 181 21 [1,3,10,0,15,9,16,6,0,8,18,11,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step177776 : Forces 17 181 21 [1,3,10,20,15,9,16,6,0,8,18,11,0,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac1cd58d6a8c96940a49c4a4c),(715,p 0x1d35ac2a5250)] ?_
  decide +kernel

theorem step177777 : Forces 17 181 21 [1,3,10,0,15,9,16,6,20,8,18,11,0,12,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step177778 : Forces 17 181 21 [1,3,10,0,15,9,16,6,0,8,18,11,20,12,5,2] [] Required := by
  refine collision 9 12 12 15 37 ?_
  decide +kernel

theorem step176889 : Forces 17 181 20 [1,3,10,0,15,9,16,6,0,8,18,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step177775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177777⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171829 : Forces 17 181 19 [1,3,10,0,15,9,16,6,0,8,18,11,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176889
  decide +kernel

theorem step171830 : Forces 17 181 19 [1,3,10,0,15,9,16,6,0,8,0,11,18,12,5,2] [] Required := by
  refine collision 4 8 11 15 46 ?_
  decide +kernel

theorem step154954 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step171826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171828⟩, True.intro⟩, step171829⟩, True.intro⟩, step171830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127804 : Forces 17 181 17 [1,3,10,0,15,9,16,6,0,8,0,11,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step154954
  decide +kernel

theorem step127805 : Forces 17 181 17 [1,3,10,0,15,9,0,6,16,8,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step127806 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,16,11,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127807 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,0,11,16,12,5,2] [] Required := by
  refine priced 9999 [(645,p 0x3a6ad464b4a0a92730839468c41852082902),(645,p 0x3262d454a4a0890730739458841842082102),(323,p 0x192d6a2a4a504473982108)] ?_
  decide +kernel

theorem step101175 : Forces 17 181 16 [1,3,10,0,15,9,0,6,0,8,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step127802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127803⟩, True.intro⟩, True.intro⟩, step127804⟩, True.intro⟩, step127805⟩, True.intro⟩, step127806⟩, True.intro⟩, step127807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101176 : Forces 17 181 16 [1,3,10,0,0,9,15,6,0,8,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step101177 : Forces 17 181 16 [1,3,10,0,0,9,0,6,15,8,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step127808 : Forces 17 181 17 [1,3,10,0,0,9,0,6,0,8,15,11,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x2141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x2141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x84d6b0b94941320e61e58841842082102),(4,p 0x35ad1494911ce61a2108),(2,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step127809 : Forces 17 181 17 [1,3,10,16,0,9,0,6,0,8,15,11,0,12,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step171831 : Forces 17 181 19 [1,3,10,0,16,9,0,6,0,8,15,11,0,12,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step171832 : Forces 17 181 19 [1,3,10,18,16,9,0,6,0,8,15,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 34 ?_
  decide +kernel

theorem step177779 : Forces 17 181 21 [1,3,10,0,16,9,18,6,0,8,15,11,0,12,5,2] [20] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step177780 : Forces 17 181 21 [1,3,10,20,16,9,18,6,0,8,15,11,0,12,5,2] [] Required := by
  refine collision 0 4 9 12 34 ?_
  decide +kernel

theorem step177781 : Forces 17 181 21 [1,3,10,0,16,9,18,6,20,8,15,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step177782 : Forces 17 181 21 [1,3,10,0,16,9,18,6,0,8,15,11,20,12,5,2] [] Required := by
  refine collision 4 7 11 14 43 ?_
  decide +kernel

theorem step176890 : Forces 17 181 20 [1,3,10,0,16,9,18,6,0,8,15,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step177779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171833 : Forces 17 181 19 [1,3,10,0,16,9,18,6,0,8,15,11,0,12,5,2] [] Required := by
  refine advance 13 16 ?_ step176890
  decide +kernel

theorem step171834 : Forces 17 181 19 [1,3,10,0,16,9,0,6,18,8,15,11,0,12,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step171835 : Forces 17 181 19 [1,3,10,0,16,9,0,6,0,8,15,11,18,12,5,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0a94730839478c41862083102),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step154955 : Forces 17 181 18 [1,3,10,0,16,9,0,6,0,8,15,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step171831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171832⟩, True.intro⟩, True.intro⟩, step171833⟩, True.intro⟩, step171834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127810 : Forces 17 181 17 [1,3,10,0,16,9,0,6,0,8,15,11,0,12,5,2] [] Required := by
  refine advance 13 15 ?_ step154955
  decide +kernel

theorem step127811 : Forces 17 181 17 [1,3,10,0,0,9,16,6,0,8,15,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step127812 : Forces 17 181 17 [1,3,10,0,0,9,0,6,16,8,15,11,0,12,5,2] [] Required := by
  refine priced 10004 [(690,p 0x42835839ab1ad51528e62268c41862083102),(230,p 0x109ad61320e61a48841842082102),(57,p 0xd9ad61120e61a48841842082102),(575,p 0xd9ad6111ce61a2108)] ?_
  decide +kernel

theorem step127813 : Forces 17 181 17 [1,3,10,0,0,9,0,6,0,8,15,11,16,12,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98941728e62278c41862083102),(333,p 0xa94941120e61a48841842082102),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step101178 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,15,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step127808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127809⟩, step127810⟩, True.intro⟩, step127811⟩, True.intro⟩, step127812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101179 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,0,11,15,12,5,2] [] Required := by
  refine priced 10000 [(667,p 0x74d5a8c96941524e62268c41852082902),(166,p 0x6cd5a8b96941524e62268a41852082902),(334,p 0x64c5a8a94941120e61e58841842082102),(166,p 0x64b5a8a92941120e61a2108),(167,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step80826 : Forces 17 181 15 [1,3,10,0,0,9,0,6,0,8,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step101173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101174⟩, step101175⟩, True.intro⟩, step101176⟩, True.intro⟩, step101177⟩, True.intro⟩, step101178⟩, True.intro⟩, step101179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64143 : Forces 17 181 14 [1,3,10,0,0,9,0,6,0,8,0,11,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step80826
  decide +kernel

theorem step42685 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,0,11,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step64143
  decide +kernel

theorem step22314 : Forces 17 181 12 [1,3,10,0,0,9,0,6,0,8,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step42678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42679⟩, step42680⟩, True.intro⟩, step42681⟩, True.intro⟩, step42682⟩, True.intro⟩, step42683⟩, True.intro⟩, step42684⟩, step42685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42686 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step42687 : Forces 17 181 13 [1,3,10,12,0,9,0,6,0,8,0,0,11,0,5,2] [] Required := by
  refine priced 10003 [(690,p 0x8507350ba6ad464b4a0a94731118a40c51862883142),(172,p 0x10a0e69b6cc5a8b94941320e61e2948),(172,p 0x10a0e69b6cc5a8a94941120e61a2948),(173,p 0x10a0e69b64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step42688 : Forces 17 181 13 [1,3,10,0,12,9,0,6,0,8,0,0,11,0,5,2] [] Required := by
  refine priced 10007 [(313,p 0x8507350c26ad464c4a0b94730939478c41862083102),(104,p 0x8507350b66ad45cb4a0a92730839468c41862083102),(521,p 0x8507350b66ad45cb4a0a92730839468a41852082902),(312,p 0x1ce70b5ac39ce),(312,p 0xe7385ad6)] ?_
  decide +kernel

theorem step42689 : Forces 17 181 13 [1,3,10,0,0,9,12,6,0,8,0,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x8507350b66ad45cb4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step42690 : Forces 17 181 13 [1,3,10,0,0,9,0,6,12,8,0,0,11,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x8507350b66ad4316916b41528e62268c41852082902),(477,p 0x41ce325ad61ce7162108)] ?_
  decide +kernel

theorem step101180 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,12,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step101181 : Forces 17 181 16 [1,3,10,15,0,9,0,6,0,8,12,0,11,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127814 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,12,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127815 : Forces 17 181 17 [1,3,10,16,15,9,0,6,0,8,12,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154956 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,12,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154957 : Forces 17 181 18 [1,3,10,17,15,9,16,6,0,8,12,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step154958 : Forces 17 181 18 [1,3,10,0,15,9,16,6,17,8,12,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step154959 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,12,17,11,0,5,2] [] Required := by
  refine collision 4 7 10 13 40 ?_
  decide +kernel

theorem step154960 : Forces 17 181 18 [1,3,10,0,15,9,16,6,0,8,12,0,11,17,5,2] [] Required := by
  refine collision 4 6 13 16 24 ?_
  decide +kernel

theorem step127816 : Forces 17 181 17 [1,3,10,0,15,9,16,6,0,8,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step154956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154958⟩, True.intro⟩, True.intro⟩, step154959⟩, True.intro⟩, step154960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127817 : Forces 17 181 17 [1,3,10,0,15,9,0,6,16,8,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step127818 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,12,16,11,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step154961 : Forces 17 181 18 [1,3,10,0,15,9,0,6,0,8,12,0,11,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154962 : Forces 17 181 18 [1,3,10,17,15,9,0,6,0,8,12,0,11,16,5,2] [] Required := by
  refine collision 3 5 12 15 32 ?_
  decide +kernel

theorem step154963 : Forces 17 181 18 [1,3,10,0,15,9,17,6,0,8,12,0,11,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154964 : Forces 17 181 18 [1,3,10,0,15,9,0,6,17,8,12,0,11,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154965 : Forces 17 181 18 [1,3,10,0,15,9,0,6,0,8,12,17,11,16,5,2] [] Required := by
  refine priced 13 [(1,p 0x64c4a0b94730839478c41862083102),(1,p 0x39ce)] ?_
  decide +kernel

theorem step127819 : Forces 17 181 17 [1,3,10,0,15,9,0,6,0,8,12,0,11,16,5,2] [] Required := by
  refine splitGap ?_ step154961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154962⟩, True.intro⟩, True.intro⟩, step154963⟩, True.intro⟩, step154964⟩, True.intro⟩, True.intro⟩, step154965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101182 : Forces 17 181 16 [1,3,10,0,15,9,0,6,0,8,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step127814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127815⟩, True.intro⟩, True.intro⟩, step127816⟩, True.intro⟩, step127817⟩, True.intro⟩, True.intro⟩, step127818⟩, True.intro⟩, step127819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127820 : Forces 17 181 17 [1,3,10,0,0,9,15,6,0,8,12,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127821 : Forces 17 181 17 [1,3,10,16,0,9,15,6,0,8,12,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step154966 : Forces 17 181 18 [1,3,10,0,16,9,15,6,0,8,12,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154967 : Forces 17 181 18 [1,3,10,17,16,9,15,6,0,8,12,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step154968 : Forces 17 181 18 [1,3,10,0,16,9,15,6,17,8,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step154969 : Forces 17 181 18 [1,3,10,0,16,9,15,6,0,8,12,17,11,0,5,2] [] Required := by
  refine collision 4 7 10 13 40 ?_
  decide +kernel

theorem step154970 : Forces 17 181 18 [1,3,10,0,16,9,15,6,0,8,12,0,11,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127822 : Forces 17 181 17 [1,3,10,0,16,9,15,6,0,8,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step154966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154968⟩, True.intro⟩, True.intro⟩, step154969⟩, True.intro⟩, step154970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127823 : Forces 17 181 17 [1,3,10,0,0,9,15,6,16,8,12,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step127824 : Forces 17 181 17 [1,3,10,0,0,9,15,6,0,8,12,16,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739464c4a05a4e29262278c41862083102)] ?_
  decide +kernel

theorem step127825 : Forces 17 181 17 [1,3,10,0,0,9,15,6,0,8,12,0,11,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step101183 : Forces 17 181 16 [1,3,10,0,0,9,15,6,0,8,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step127820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127821⟩, step127822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127823⟩, True.intro⟩, True.intro⟩, step127824⟩, True.intro⟩, step127825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101184 : Forces 17 181 16 [1,3,10,0,0,9,0,6,15,8,12,0,11,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step101185 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,12,15,11,0,5,2] [] Required := by
  refine priced 84 [(2,p 0x42839a41cc20e590728d9894172ce62688c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(1,p 0x850734a94941120e61a48841842082102)] ?_
  decide +kernel

theorem step101186 : Forces 17 181 16 [1,3,10,0,0,9,0,6,0,8,12,0,11,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step80827 : Forces 17 181 15 [1,3,10,0,0,9,0,6,0,8,12,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step101180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101181⟩, step101182⟩, True.intro⟩, step101183⟩, True.intro⟩, step101184⟩, True.intro⟩, True.intro⟩, step101185⟩, True.intro⟩, step101186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64144 : Forces 17 181 14 [1,3,10,0,0,9,0,6,0,8,12,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step80827
  decide +kernel

theorem step42691 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,12,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step64144
  decide +kernel

theorem step42692 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,0,12,11,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x850734839884e5a8d98941728e62288c41862083102),(162,p 0x850734839884e5a8c98941528e62278c41862083102),(564,p 0x85073483986cd5a8b96941524e62268a41852082902),(81,p 0x85073483986cd5a8b96941524e62268a41842082102),(322,p 0x39ce)] ?_
  decide +kernel

theorem step42693 : Forces 17 181 13 [1,3,10,0,0,9,0,6,0,8,0,0,11,12,5,2] [] Required := by
  refine priced 10000 [(357,p 0x2174d5a8c96941524e62268c41862083102),(510,p 0x216cc5a8b94941320e62268a41842082102),(306,p 0x1b64b5a8b94941120e61a58841842082102),(460,p 0x1b5cb5a8a92941120e61a2108),(153,p 0x6572d6a2a4a501ce71a2108)] ?_
  decide +kernel

theorem step22315 : Forces 17 181 12 [1,3,10,0,0,9,0,6,0,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step42686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42687⟩, step42688⟩, True.intro⟩, step42689⟩, True.intro⟩, step42690⟩, True.intro⟩, step42691⟩, step42692⟩, True.intro⟩, step42693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22316 : Forces 17 181 12 [1,3,10,0,0,9,0,6,0,8,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step9204 : Forces 17 181 11 [1,3,10,0,0,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22309⟩, step22310⟩, True.intro⟩, step22311⟩, True.intro⟩, step22312⟩, True.intro⟩, step22313⟩, step22314⟩, step22315⟩, step22316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9205 : Forces 17 181 11 [1,3,0,10,0,9,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 99 [(5,p 0x2186184d5a8c98941728e622414834618830c2),(1,p 0x218616cc5a8b96941524e61e31482c518828c2),(2,p 0x2185b64c5a8b94941320e61e314824418820c2),(1,p 0x2185b64c5a8a94941320e61e314824418820c2),(2,p 0x2185b64c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

end Pure17L181
