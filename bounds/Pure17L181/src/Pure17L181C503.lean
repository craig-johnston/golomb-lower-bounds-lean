import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22020 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,0,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36c98941728e62678c41862083102),(4,p 0x21861418b36c96941728e62278c41862083102),(12,p 0x21861398b36c96941524e62278c41852082902),(8,p 0x2185b318b32b94941320e61e58841842082102),(4,p 0x85b64c62cb9494911ce61a2108),(2,p 0x85b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step22021 : Forces 17 181 12 [1,3,9,11,0,8,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 196 [(1,p 0x10c30a0c59b64c4a0b94731320a40e51872883942),(3,p 0x10c30a0c59b64c4a0b9473131ca40c51862883142),(8,p 0x10c30a0c59b64b4a0b9473111ca40c51862883142),(4,p 0x2185b358b32b96941120e61a2948),(4,p 0x21759318b2ea92941120e61a2948),(4,p 0x85b64c62cba64a50447398314a)] ?_
  decide +kernel

theorem step22022 : Forces 17 181 12 [1,3,9,0,11,8,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(528,p 0x10c30a0c59b64c4a0b94730939478c41862083102),(35,p 0x10c30a0c59b64b4a0a92730839478c41862083102),(229,p 0x10c2f9ac5995cb4a0990730839468a41852082902),(53,p 0x10c2d9ac5995cb4a0990730839468a41852082902),(141,p 0x85b318c2e4a524473982108),(141,p 0x10b663185c94a439ce),(246,p 0xe9ad68a52839ce)] ?_
  decide +kernel

theorem step22023 : Forces 17 181 12 [1,3,9,0,0,8,11,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(275,p 0x10c30a0c59f6cc4a05a4e2d262a89041882084102),(275,p 0x10c2d9ac5995ca4a04a4e25262268a41842082102),(459,p 0x8616cd62ccaa525025271e48841842082102),(61,p 0x42eb663165d325281a48841842082102),(31,p 0x42eb663165d325281a2108),(459,p 0x42db663165d32528162108)] ?_
  decide +kernel

theorem step22024 : Forces 17 181 12 [1,3,9,0,0,8,0,6,11,0,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(615,p 0x10c30a0c59b314918a41728e62678c41862083102),(308,p 0x10c2d98c5992d4914a41320e61e58841842082102),(154,p 0x216cc63052941ce7162108),(308,p 0x74d6b42108)] ?_
  decide +kernel

theorem step80692 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,11,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step80693 : Forces 17 181 15 [1,3,9,14,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x8616cd62c63145ca4a0990730f18a40a51852882942),(1429,p 0x85d6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step100918 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,11,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100919 : Forces 17 181 16 [1,3,9,15,14,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step100920 : Forces 17 181 16 [1,3,9,0,14,8,15,6,0,11,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100921 : Forces 17 181 16 [1,3,9,0,14,8,0,6,15,11,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step100922 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,11,10,15,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step127464 : Forces 17 181 17 [1,3,9,0,14,8,0,6,0,11,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127465 : Forces 17 181 17 [1,3,9,16,14,8,0,6,0,11,10,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127466 : Forces 17 181 17 [1,3,9,0,14,8,16,6,0,11,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step127467 : Forces 17 181 17 [1,3,9,0,14,8,0,6,16,11,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step127468 : Forces 17 181 17 [1,3,9,0,14,8,0,6,0,11,10,16,15,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127469 : Forces 17 181 17 [1,3,9,0,14,8,0,6,0,11,10,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step100923 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,11,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127465⟩, True.intro⟩, True.intro⟩, step127466⟩, True.intro⟩, step127467⟩, True.intro⟩, True.intro⟩, step127468⟩, True.intro⟩, step127469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100924 : Forces 17 181 16 [1,3,9,0,14,8,0,6,0,11,10,0,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step80694 : Forces 17 181 15 [1,3,9,0,14,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100919⟩, True.intro⟩, True.intro⟩, step100920⟩, True.intro⟩, step100921⟩, True.intro⟩, True.intro⟩, step100922⟩, step100923⟩, step100924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80695 : Forces 17 181 15 [1,3,9,0,0,8,14,6,0,11,10,0,0,0,5,2] [] Required := by
  refine priced 10007 [(323,p 0x86185062c83146cd4a0624e2d262a89041882084102),(322,p 0x430b66b16318a2e525025271e58841842082102),(323,p 0x10bad98c59525281a48841842082102),(322,p 0x10b6c98c59325281a2108),(323,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step80696 : Forces 17 181 15 [1,3,9,0,0,8,0,6,14,11,10,0,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x86185062c6b14318918c41728e62678c41862083102),(2,p 0x2185b318b18c51320e61e58841842082102),(2,p 0x10c2d98c59120e61a58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step100925 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,11,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100926 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,11,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step100927 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,11,10,14,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step100928 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,11,10,14,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100929 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,11,10,14,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step100930 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,11,10,14,15,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072cc98941728e62278c41862083102),(1,p 0xe73839ce)] ?_
  decide +kernel

theorem step100931 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,11,10,14,0,15,5,2] [] Required := by
  refine priced 10004 [(172,p 0x2141ac20d58e6a8c98941728e62278c41862083102),(518,p 0x2141ac20d58d6a8c98941728e62278c41862083102),(172,p 0x74d6b0a92941120e61a48841842082102),(172,p 0xd6b499294111ce61a2108),(173,p 0x35ad1294911ce61a2108)] ?_
  decide +kernel

theorem step80697 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,11,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step100925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100926⟩, step100927⟩, True.intro⟩, step100928⟩, True.intro⟩, step100929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100930⟩, step100931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100932 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,11,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100933 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,11,10,0,14,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127470 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,11,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127471 : Forces 17 181 17 [1,3,9,16,15,8,0,6,0,11,10,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step154683 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,11,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154684 : Forces 17 181 18 [1,3,9,17,15,8,16,6,0,11,10,0,14,0,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step154685 : Forces 17 181 18 [1,3,9,0,15,8,16,6,17,11,10,0,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step154686 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,11,10,17,14,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x10a0e690730839641ca366a50312716930a49489041872083902)] ?_
  decide +kernel

theorem step154687 : Forces 17 181 18 [1,3,9,0,15,8,16,6,0,11,10,0,14,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step127472 : Forces 17 181 17 [1,3,9,0,15,8,16,6,0,11,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154685⟩, True.intro⟩, True.intro⟩, step154686⟩, True.intro⟩, step154687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127473 : Forces 17 181 17 [1,3,9,0,15,8,0,6,16,11,10,0,14,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(208,p 0x850734e9ac58c628a92730839468a41852082902)] ?_
  decide +kernel

theorem step127474 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,11,10,16,14,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127475 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,11,10,0,14,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step100934 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,11,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127471⟩, True.intro⟩, True.intro⟩, step127472⟩, True.intro⟩, step127473⟩, True.intro⟩, True.intro⟩, step127474⟩, True.intro⟩, step127475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100935 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,11,10,0,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step100936 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,11,10,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step100937 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,11,10,15,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e58e728c98941728e62278c41862083102)] ?_
  decide +kernel

theorem step127476 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,11,10,0,14,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step127477 : Forces 17 181 17 [1,3,9,16,0,8,0,6,0,11,10,0,14,15,5,2] [] Required := by
  refine collision 0 4 12 14 29 ?_
  decide +kernel

theorem step154688 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,11,10,0,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154689 : Forces 17 181 18 [1,3,9,17,16,8,0,6,0,11,10,0,14,15,5,2] [] Required := by
  refine collision 1 4 12 14 29 ?_
  decide +kernel

theorem step171795 : Forces 17 181 19 [1,3,9,0,16,8,17,6,0,11,10,0,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step171796 : Forces 17 181 19 [1,3,9,18,16,8,17,6,0,11,10,0,14,15,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171797 : Forces 17 181 19 [1,3,9,0,16,8,17,6,18,11,10,0,14,15,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step171798 : Forces 17 181 19 [1,3,9,0,16,8,17,6,0,11,10,18,14,15,5,2] [] Required := by
  refine collision 4 8 11 14 47 ?_
  decide +kernel

theorem step154690 : Forces 17 181 18 [1,3,9,0,16,8,17,6,0,11,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step171795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171797⟩, True.intro⟩, True.intro⟩, step171798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154691 : Forces 17 181 18 [1,3,9,0,16,8,0,6,17,11,10,0,14,15,5,2] [] Required := by
  refine collision 7 10 12 15 34 ?_
  decide +kernel

theorem step171799 : Forces 17 181 19 [1,3,9,0,16,8,0,6,0,11,10,17,14,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step171800 : Forces 17 181 19 [1,3,9,18,16,8,0,6,0,11,10,17,14,15,5,2] [] Required := by
  refine collision 3 5 12 15 34 ?_
  decide +kernel

theorem step171801 : Forces 17 181 19 [1,3,9,0,16,8,18,6,0,11,10,17,14,15,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step171802 : Forces 17 181 19 [1,3,9,0,16,8,0,6,18,11,10,17,14,15,5,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step154692 : Forces 17 181 18 [1,3,9,0,16,8,0,6,0,11,10,17,14,15,5,2] [] Required := by
  refine splitGap ?_ step171799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171800⟩, True.intro⟩, True.intro⟩, step171801⟩, True.intro⟩, step171802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127478 : Forces 17 181 17 [1,3,9,0,16,8,0,6,0,11,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step154688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154689⟩, True.intro⟩, True.intro⟩, step154690⟩, True.intro⟩, step154691⟩, True.intro⟩, True.intro⟩, step154692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127479 : Forces 17 181 17 [1,3,9,0,0,8,16,6,0,11,10,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127480 : Forces 17 181 17 [1,3,9,0,0,8,0,6,16,11,10,0,14,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127481 : Forces 17 181 17 [1,3,9,0,0,8,0,6,0,11,10,16,14,15,5,2] [] Required := by
  refine priced 10004 [(667,p 0xc98941728e62278c41862083102),(333,p 0xa94941120e61a48841842082102),(667,p 0x739c294a)] ?_
  decide +kernel

theorem step100938 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,11,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step127476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127477⟩, step127478⟩, True.intro⟩, step127479⟩, True.intro⟩, step127480⟩, True.intro⟩, True.intro⟩, step127481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80698 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,11,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100933⟩, step100934⟩, True.intro⟩, step100935⟩, True.intro⟩, step100936⟩, True.intro⟩, True.intro⟩, step100937⟩, True.intro⟩, step100938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80699 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,11,10,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step64025 : Forces 17 181 14 [1,3,9,0,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80693⟩, step80694⟩, True.intro⟩, step80695⟩, True.intro⟩, step80696⟩, True.intro⟩, True.intro⟩, step80697⟩, step80698⟩, step80699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42323 : Forces 17 181 13 [1,3,9,0,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64025
  decide +kernel

theorem step22025 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step42323
  decide +kernel

theorem step22026 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,0,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(25,p 0x10c2835841ab3ec98941728e62678c41862083102),(483,p 0x10c2835841ab36c98941728e62678c41862083102),(25,p 0x10c2835841ab36c98941728e62278c41862083102),(127,p 0x10c2835841ab36c98941524e62278c41862083102),(254,p 0x85d35ac32a92941120e61a48841842082102),(203,p 0x2174d6b0ba64a504483986922106),(203,p 0xe7385294)] ?_
  decide +kernel

theorem step80700 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,0,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36c98941728e62678c41862083102),(4,p 0x10a0e6a1418b36c96941728e62278c41862083102),(12,p 0x10a0e6a1398b36c96941524e62278c41852082902),(8,p 0x10a0e69b318b32b94941320e61e58841842082102),(4,p 0x839c64c62cb9494911ce61a2108),(2,p 0x839c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step80701 : Forces 17 181 15 [1,3,9,14,0,8,0,6,0,0,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(138,p 0x8507350a0c59b64c4a0a9273111ca40c51862883142),(158,p 0x85073509ac59b64b4a0a9273111ca40c51862883142),(139,p 0x85073509ac59b64b4a0a92731118a40c51862883142),(336,p 0x850734e9ac5995cb4a0990730d18a40a51852882942),(79,p 0x10a0e69b318b2ea94941120e61a2948),(948,p 0x839c6cc62cbaa4a50448398314a)] ?_
  decide +kernel

theorem step80702 : Forces 17 181 15 [1,3,9,0,14,8,0,6,0,0,10,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x8507350a0c59b64b4a0b94730939478c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step100939 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,0,10,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e29262678c41862083102),(4,p 0x8507350a0c59b64b4a05a4e29262278c41862083102),(12,p 0x85073509cc59b64b4a0524e25262278c41852082902),(8,p 0x42839a6cc62ccae525025271e58841842082102),(4,p 0x10738c98c59729291a2108),(2,p 0x41ce18c6152529162108)] ?_
  decide +kernel

theorem step100940 : Forces 17 181 16 [1,3,9,15,0,8,14,6,0,0,10,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step100941 : Forces 17 181 16 [1,3,9,0,15,8,14,6,0,0,10,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a85062cdb25a502d2714930949478c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step100942 : Forces 17 181 16 [1,3,9,0,0,8,14,6,15,0,10,0,11,0,5,2] [] Required := by
  refine priced 10004 [(593,p 0x42839a85062cd98a48c5205a8e29462678c41862083102),(296,p 0x10a0e69b318b325a9229481e58841842082102),(148,p 0x850734d98c59729491a58841842082102),(74,p 0x107386318294a162108)] ?_
  decide +kernel

theorem step127482 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,15,10,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127483 : Forces 17 181 17 [1,3,9,16,0,8,14,6,0,15,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step127484 : Forces 17 181 17 [1,3,9,0,16,8,14,6,0,15,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x2141cd428316358a3262502d2714930949488c41862083102),(264,p 0x2141cd428316358a325a502d2714930949488c41862083102),(175,p 0x2141cd428316358a325a502d2714930949478c41862083102),(263,p 0x42839a6cd62ca94940949c58841842082102),(263,p 0x2139cd3663164c94a02108)] ?_
  decide +kernel

theorem step127485 : Forces 17 181 17 [1,3,9,0,0,8,14,6,16,15,10,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step127486 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,15,10,16,11,0,5,2] [] Required := by
  refine priced 40 [(2,p 0x10a0e690730839664c4a05a4e29262688c41862083102),(2,p 0x2141cd2a525025271e58841842082102),(1,p 0x42739a4c94a06922106)] ?_
  decide +kernel

theorem step127487 : Forces 17 181 17 [1,3,9,0,0,8,14,6,0,15,10,0,11,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x366b16318a2e525025272258841842082102),(1,p 0xd98c59525281a48841842082102)] ?_
  decide +kernel

theorem step100943 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,15,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step127482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127483⟩, step127484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127485⟩, True.intro⟩, True.intro⟩, step127486⟩, True.intro⟩, step127487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100944 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,0,10,15,11,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x42839a41cc20e59b64c4a05a4e29262678c41862083102),(313,p 0x42739a5d325281a48841842082102),(312,p 0x109ce6974c94a06922106)] ?_
  decide +kernel

theorem step100945 : Forces 17 181 16 [1,3,9,0,0,8,14,6,0,0,10,0,11,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step80703 : Forces 17 181 15 [1,3,9,0,0,8,14,6,0,0,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100940⟩, step100941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100942⟩, step100943⟩, True.intro⟩, step100944⟩, True.intro⟩, step100945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80704 : Forces 17 181 15 [1,3,9,0,0,8,0,6,14,0,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(645,p 0x8507350a0c59b314918a41728e62678c41862083102),(323,p 0x850734d98c5972d4914a41320e61a58841842082102)] ?_
  decide +kernel

theorem step100946 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,14,10,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100947 : Forces 17 181 16 [1,3,9,15,0,8,0,6,0,14,10,0,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step127488 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,14,10,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127489 : Forces 17 181 17 [1,3,9,16,15,8,0,6,0,14,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127490 : Forces 17 181 17 [1,3,9,0,15,8,16,6,0,14,10,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step127491 : Forces 17 181 17 [1,3,9,0,15,8,0,6,16,14,10,0,11,0,5,2] [] Required := by
  refine priced 9998 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(208,p 0x850734e9ac58c628a92730839468a41852082902)] ?_
  decide +kernel

theorem step127492 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,14,10,16,11,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127493 : Forces 17 181 17 [1,3,9,0,15,8,0,6,0,14,10,0,11,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step100948 : Forces 17 181 16 [1,3,9,0,15,8,0,6,0,14,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step127488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127489⟩, True.intro⟩, True.intro⟩, step127490⟩, True.intro⟩, step127491⟩, True.intro⟩, True.intro⟩, step127492⟩, True.intro⟩, step127493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127494 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,14,10,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127495 : Forces 17 181 17 [1,3,9,16,0,8,15,6,0,14,10,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step127496 : Forces 17 181 17 [1,3,9,0,16,8,15,6,0,14,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step127497 : Forces 17 181 17 [1,3,9,0,0,8,15,6,16,14,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8507350a0c58d628631231882678c41862083102),(104,p 0x2141cd366b16318a2268a41852082902),(729,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step154693 : Forces 17 181 18 [1,3,9,0,0,8,15,6,0,14,10,16,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154694 : Forces 17 181 18 [1,3,9,17,0,8,15,6,0,14,10,16,11,0,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step154695 : Forces 17 181 18 [1,3,9,0,17,8,15,6,0,14,10,16,11,0,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step154696 : Forces 17 181 18 [1,3,9,0,0,8,15,6,17,14,10,16,11,0,5,2] [] Required := by
  refine collision 7 10 10 13 37 ?_
  decide +kernel

theorem step154697 : Forces 17 181 18 [1,3,9,0,0,8,15,6,0,14,10,16,11,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step127498 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,14,10,16,11,0,5,2] [] Required := by
  refine splitGap ?_ step154693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154694⟩, step154695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127499 : Forces 17 181 17 [1,3,9,0,0,8,15,6,0,14,10,0,11,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step100949 : Forces 17 181 16 [1,3,9,0,0,8,15,6,0,14,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step127494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127495⟩, step127496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127497⟩, True.intro⟩, True.intro⟩, step127498⟩, True.intro⟩, step127499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100950 : Forces 17 181 16 [1,3,9,0,0,8,0,6,15,14,10,0,11,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step100951 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,14,10,15,11,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x42839a41cc20e58e728c98941728e62678c41862083102),(322,p 0x2141cd20e61072cc98941728e62278c41862083102),(81,p 0x2141cd20e61072cc96941524e62268c41862083102),(161,p 0x850734a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step100952 : Forces 17 181 16 [1,3,9,0,0,8,0,6,0,14,10,0,11,15,5,2] [] Required := by
  refine priced 50 [(2,p 0x10a0c58d628c96941524e62268c41862083102),(5,p 0x6cc62ca94941120e61a48841842082102),(3,p 0x1b318b2a4a504483986922106),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step80705 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,14,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100947⟩, step100948⟩, True.intro⟩, step100949⟩, True.intro⟩, step100950⟩, True.intro⟩, True.intro⟩, step100951⟩, True.intro⟩, step100952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80706 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,0,10,14,11,0,5,2] [] Required := by
  refine priced 28 [(2,p 0x850734839841cb36c98941728e62278c41862083102),(1,p 0x84e734ba64a504483986922106)] ?_
  decide +kernel

theorem step80707 : Forces 17 181 15 [1,3,9,0,0,8,0,6,0,0,10,0,11,14,5,2] [] Required := by
  refine priced 10000 [(500,p 0x213d8b36c96941524e62268c41862083102),(833,p 0x1b318b2ea92941120e61a48841842082102),(667,p 0x19318b2e99294111ce61a2108),(167,p 0x318c2a992940739c294a),(833,p 0x5494a4294a)] ?_
  decide +kernel

theorem step64026 : Forces 17 181 14 [1,3,9,0,0,8,0,6,0,0,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step80700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80701⟩, step80702⟩, True.intro⟩, step80703⟩, True.intro⟩, step80704⟩, step80705⟩, True.intro⟩, step80706⟩, True.intro⟩, step80707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42324 : Forces 17 181 13 [1,3,9,0,0,8,0,6,0,0,10,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64026
  decide +kernel

theorem step22027 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,0,10,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step42324
  decide +kernel

theorem step22028 : Forces 17 181 12 [1,3,9,0,0,8,0,6,0,0,10,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step9099 : Forces 17 181 11 [1,3,9,0,0,8,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22021⟩, step22022⟩, True.intro⟩, step22023⟩, True.intro⟩, step22024⟩, step22025⟩, True.intro⟩, step22026⟩, step22027⟩, step22028⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
