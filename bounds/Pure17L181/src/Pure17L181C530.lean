import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9258 : Forces 17 181 11 [1,3,9,0,0,0,0,6,10,0,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(559,p 0x21861418b36629231482eaa678c41862083102),(24,p 0x2185d358b325a922d48269a268a41852082902),(97,p 0x2185d358b325a922d482689e58a41852082902),(25,p 0x2185b358b325a9229482689e58a41852082902),(24,p 0x2185b358b325a9229482689e58841842082102),(97,p 0x2185b358b325a9229482689a58841842082102),(146,p 0x2185b318b2e5a9229482689a58841842082102),(73,p 0x10b66318294a226962108),(134,p 0x10b66318294a1e6962108),(73,p 0x3ad98c60a52879a294a)] ?_
  decide +kernel

theorem step22533 : Forces 17 181 12 [1,3,9,0,0,0,0,6,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51931282eaa678c41862083102),(4,p 0x21861418b1ac5192d282eaa278c41862083102),(12,p 0x21861398b1ac5192d282a9a278c41852082902),(8,p 0x2185b318b18c51729282689e58841842082102),(4,p 0x42db2631629292279a2108),(2,p 0x10b6631825291e6962108)] ?_
  decide +kernel

theorem step22534 : Forces 17 181 12 [1,3,9,11,0,0,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(165,p 0x10c30a0c590628d9a94195d120a41051872883942),(827,p 0x10c2d9ac58c628b96941344d18a40a51852882942),(165,p 0x42eb66316318a2e52504513452902946),(579,p 0x10b6d98c5894a489e294a),(165,p 0x75b318c22318c)] ?_
  decide +kernel

theorem step80913 : Forces 17 181 15 [1,3,9,0,11,0,0,6,0,10,8,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941754931478c41862083102),(4,p 0x10c30a0c58d628c96941754831478c41862083102),(12,p 0x10c309cc58d628c9694154c831478c41852082902),(8,p 0x10c2d98c58c628b94941344731458841842082102),(4,p 0x216d9318b1494913c63142108),(2,p 0x216cc6304a523c63182108)] ?_
  decide +kernel

theorem step80914 : Forces 17 181 15 [1,3,9,14,11,0,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0baa498a1cc40c61863083182),(4,p 0x86185062c6b1464b4a0baa418a1cc40c61863083182),(12,p 0x21861398b1ac5192d282a99062873103186),(8,p 0x8616cc62c63145ca4a09a2398a),(4,p 0x10b6c98c58a4a489e318a),(2,p 0x10b6631825291e318c)] ?_
  decide +kernel

theorem step101281 : Forces 17 181 16 [1,3,9,0,11,14,0,6,0,10,8,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step101282 : Forces 17 181 16 [1,3,9,15,11,14,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step101283 : Forces 17 181 16 [1,3,9,0,11,14,15,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x430c28316418a366a50312716930a49489041882084102),(526,p 0x10c2e9ac58c628b96940a49c68a41852082902),(790,p 0x1f6cc6304a52),(789,p 0xeb66318)] ?_
  decide +kernel

theorem step101284 : Forces 17 181 16 [1,3,9,0,11,14,0,6,15,10,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step101285 : Forces 17 181 16 [1,3,9,0,11,14,0,6,0,10,8,15,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step101286 : Forces 17 181 16 [1,3,9,0,11,14,0,6,0,10,8,0,15,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x42839a74d62c6b145cb4a0990730839468a41852082902),(2,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step101287 : Forces 17 181 16 [1,3,9,0,11,14,0,6,0,10,8,0,0,15,5,2] [] Required := by
  refine priced 33 [(1,p 0x2185062c6b1464c4a0b92730839468c41862083102),(2,p 0x2174d62c63145cb4a0990730839468a41852082902),(1,p 0x1b64c62c992940839c2108),(2,p 0x1b318c12948839c2108),(3,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step80915 : Forces 17 181 15 [1,3,9,0,11,14,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101282⟩, True.intro⟩, True.intro⟩, step101283⟩, True.intro⟩, step101284⟩, True.intro⟩, True.intro⟩, step101285⟩, step101286⟩, step101287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80916 : Forces 17 181 15 [1,3,9,0,11,0,14,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x86185062c6b1464c4a05a4e54931478c41862083102),(714,p 0x86174d62c6b145cb4a0524e44831468a41852082902),(477,p 0x216d9318b264a503463142108),(714,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step80917 : Forces 17 181 15 [1,3,9,0,11,0,0,6,14,10,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x86185062c6b14318918c41754931478c41862083102),(322,p 0x86184e62c6b14318918c4174c831468c41862083102),(323,p 0x2185b318b18c51344731458841842082102),(322,p 0x10b663183c63182108)] ?_
  decide +kernel

theorem step80918 : Forces 17 181 15 [1,3,9,0,11,0,0,6,0,10,8,14,0,0,5,2] [] Required := by
  refine priced 10000 [(638,p 0x86141ac1cd58d6a8c9894174c831468c41862083102),(213,p 0x86139ac1ad58d6a8c96941544831468a41852082902),(426,p 0x84d6b44a524463182108),(851,p 0x1d35ad1e318c),(212,p 0x1e318c)] ?_
  decide +kernel

theorem step80919 : Forces 17 181 15 [1,3,9,0,11,0,0,6,0,10,8,0,14,0,5,2] [] Required := by
  refine priced 9996 [(377,p 0x8507350a0c58e628c98941754931478c41862083102),(378,p 0x850734f9ac58d628b96941544831468a41852082902),(188,p 0x850734e9ac58c628b96941544831468a41852082902),(189,p 0xf738631825291e318c),(377,p 0x39ce1e318c)] ?_
  decide +kernel

theorem step80920 : Forces 17 181 15 [1,3,9,0,11,0,0,6,0,10,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a523c63182108)] ?_
  decide +kernel

theorem step64343 : Forces 17 181 14 [1,3,9,0,11,0,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80914⟩, True.intro⟩, step80915⟩, step80916⟩, True.intro⟩, step80917⟩, True.intro⟩, True.intro⟩, step80918⟩, step80919⟩, step80920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43001 : Forces 17 181 13 [1,3,9,0,11,0,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64343
  decide +kernel

theorem step22535 : Forces 17 181 12 [1,3,9,0,11,0,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step43001
  decide +kernel

theorem step80921 : Forces 17 181 15 [1,3,9,0,0,11,0,6,0,10,8,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step80922 : Forces 17 181 15 [1,3,9,14,0,11,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(72,p 0x86185062c6b1464c4a0a92731118a40c51862883142),(647,p 0x8616cd62c63145cb4a0990730f18a40a51852882942),(288,p 0x10c2d9ac58c628b94941120e61a2948),(144,p 0x10bed98c58c628a92941120e61a2948),(791,p 0x10b6d98c58c628a92941120e61a2948),(144,p 0x42db66316318a2a4a50448398314a)] ?_
  decide +kernel

theorem step101288 : Forces 17 181 16 [1,3,9,0,14,11,0,6,0,10,8,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step101289 : Forces 17 181 16 [1,3,9,15,14,11,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step101290 : Forces 17 181 16 [1,3,9,0,14,11,15,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x430c28316418a366a50312716930a49489041882084102),(465,p 0x10b663184c94a02108),(233,p 0x42d98c6094a42108),(930,p 0x3a6b5a)] ?_
  decide +kernel

theorem step101291 : Forces 17 181 16 [1,3,9,0,14,11,0,6,15,10,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step101292 : Forces 17 181 16 [1,3,9,0,14,11,0,6,0,10,8,15,0,0,5,2] [] Required := by
  refine priced 14 [(1,p 0x430a0d6106ac735464c4a0b94730939488c41862083102)] ?_
  decide +kernel

theorem step127985 : Forces 17 181 17 [1,3,9,0,14,11,0,6,0,10,8,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127986 : Forces 17 181 17 [1,3,9,16,14,11,0,6,0,10,8,0,15,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step155055 : Forces 17 181 18 [1,3,9,0,14,11,16,6,0,10,8,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155056 : Forces 17 181 18 [1,3,9,17,14,11,16,6,0,10,8,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step155057 : Forces 17 181 18 [1,3,9,0,14,11,16,6,17,10,8,0,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step155058 : Forces 17 181 18 [1,3,9,0,14,11,16,6,0,10,8,17,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step155059 : Forces 17 181 18 [1,3,9,0,14,11,16,6,0,10,8,0,15,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127987 : Forces 17 181 17 [1,3,9,0,14,11,16,6,0,10,8,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step155055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155057⟩, True.intro⟩, True.intro⟩, step155058⟩, True.intro⟩, step155059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127988 : Forces 17 181 17 [1,3,9,0,14,11,0,6,16,10,8,0,15,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(285,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(572,p 0x850734d9ac58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127989 : Forces 17 181 17 [1,3,9,0,14,11,0,6,0,10,8,16,15,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step155060 : Forces 17 181 18 [1,3,9,0,14,11,0,6,0,10,8,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step155061 : Forces 17 181 18 [1,3,9,17,14,11,0,6,0,10,8,0,15,16,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step155062 : Forces 17 181 18 [1,3,9,0,14,11,17,6,0,10,8,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step155063 : Forces 17 181 18 [1,3,9,0,14,11,0,6,17,10,8,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step155064 : Forces 17 181 18 [1,3,9,0,14,11,0,6,0,10,8,17,15,16,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step127990 : Forces 17 181 17 [1,3,9,0,14,11,0,6,0,10,8,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step155060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155061⟩, True.intro⟩, True.intro⟩, step155062⟩, True.intro⟩, step155063⟩, True.intro⟩, True.intro⟩, step155064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101293 : Forces 17 181 16 [1,3,9,0,14,11,0,6,0,10,8,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127986⟩, True.intro⟩, True.intro⟩, step127987⟩, True.intro⟩, step127988⟩, True.intro⟩, True.intro⟩, step127989⟩, True.intro⟩, step127990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127991 : Forces 17 181 17 [1,3,9,0,14,11,0,6,0,10,8,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939478c41862083102),(4,p 0x2185062c6b1464b4a0b94730839478c41862083102),(12,p 0x2184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x216cc62c63145ca4a0990730739458841842082102),(4,p 0x1b64c62c52524473982108),(2,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step127992 : Forces 17 181 17 [1,3,9,16,14,11,0,6,0,10,8,0,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step127993 : Forces 17 181 17 [1,3,9,0,14,11,16,6,0,10,8,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step127994 : Forces 17 181 17 [1,3,9,0,14,11,0,6,16,10,8,0,0,15,5,2] [] Required := by
  refine collision 7 9 13 16 22 ?_
  decide +kernel

theorem step127995 : Forces 17 181 17 [1,3,9,0,14,11,0,6,0,10,8,16,0,15,5,2] [] Required := by
  refine priced 9998 [(238,p 0x10a0d6106ac6b5464c4a0b94730839468c41862083102),(238,p 0x10a0d60f6ac6b5464c4a0b92730839468c41862083102),(238,p 0x10a0d60e6ac6b5464c4a0a92730839468c41862083102),(1429,p 0x35ad12948839c2108)] ?_
  decide +kernel

theorem step155065 : Forces 17 181 18 [1,3,9,0,14,11,0,6,0,10,8,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step155066 : Forces 17 181 18 [1,3,9,17,14,11,0,6,0,10,8,0,16,15,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step155067 : Forces 17 181 18 [1,3,9,0,14,11,17,6,0,10,8,0,16,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step155068 : Forces 17 181 18 [1,3,9,0,14,11,0,6,17,10,8,0,16,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step155069 : Forces 17 181 18 [1,3,9,0,14,11,0,6,0,10,8,17,16,15,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step127996 : Forces 17 181 17 [1,3,9,0,14,11,0,6,0,10,8,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step155065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155066⟩, True.intro⟩, True.intro⟩, step155067⟩, True.intro⟩, step155068⟩, True.intro⟩, True.intro⟩, step155069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101294 : Forces 17 181 16 [1,3,9,0,14,11,0,6,0,10,8,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step127991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127992⟩, True.intro⟩, True.intro⟩, step127993⟩, True.intro⟩, step127994⟩, True.intro⟩, True.intro⟩, step127995⟩, step127996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80923 : Forces 17 181 15 [1,3,9,0,14,11,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101289⟩, True.intro⟩, True.intro⟩, step101290⟩, True.intro⟩, step101291⟩, True.intro⟩, True.intro⟩, step101292⟩, step101293⟩, step101294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101295 : Forces 17 181 16 [1,3,9,0,0,11,14,6,0,10,8,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step101296 : Forces 17 181 16 [1,3,9,15,0,11,14,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x430ba6b16358a2e5a5029271293111ca40c51862883142),(1290,p 0x2175b318b18c51529281a2948),(645,p 0x2175b318b18c51525281a2948)] ?_
  decide +kernel

theorem step101297 : Forces 17 181 16 [1,3,9,0,15,11,14,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x430c28316418a366a50312716930a49489041882084102),(465,p 0x10b663184c94a02108),(233,p 0x42d98c6094a42108),(930,p 0x3a6b5a)] ?_
  decide +kernel

theorem step101298 : Forces 17 181 16 [1,3,9,0,0,11,14,6,15,10,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step101299 : Forces 17 181 16 [1,3,9,0,0,11,14,6,0,10,8,15,0,0,5,2] [] Required := by
  refine priced 9997 [(335,p 0x430a0d6106ac83546cd4a0624e2d262a89041882084102),(447,p 0x10c26b5835ab2e525025271e58841842082102),(112,p 0x42e9ad61525281a48841842082102),(614,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127997 : Forces 17 181 17 [1,3,9,0,0,11,14,6,0,10,8,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127998 : Forces 17 181 17 [1,3,9,16,0,11,14,6,0,10,8,0,15,0,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step155070 : Forces 17 181 18 [1,3,9,0,16,11,14,6,0,10,8,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155071 : Forces 17 181 18 [1,3,9,17,16,11,14,6,0,10,8,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step155072 : Forces 17 181 18 [1,3,9,0,16,11,14,6,17,10,8,0,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step155073 : Forces 17 181 18 [1,3,9,0,16,11,14,6,0,10,8,17,15,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step176908 : Forces 17 181 20 [1,3,9,0,16,11,14,6,0,10,8,0,15,17,5,2] [19] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step176909 : Forces 17 181 20 [1,3,9,19,16,11,14,6,0,10,8,0,15,17,5,2] [] Required := by
  refine collision 0 4 12 14 32 ?_
  decide +kernel

theorem step176910 : Forces 17 181 20 [1,3,9,0,16,11,14,6,19,10,8,0,15,17,5,2] [] Required := by
  refine collision 6 9 12 16 39 ?_
  decide +kernel

theorem step176911 : Forces 17 181 20 [1,3,9,0,16,11,14,6,0,10,8,19,15,17,5,2] [] Required := by
  refine collision 9 12 12 15 37 ?_
  decide +kernel

theorem step171886 : Forces 17 181 19 [1,3,9,0,16,11,14,6,0,10,8,0,15,17,5,2] [] Required := by
  refine splitGap ?_ step176908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176910⟩, True.intro⟩, True.intro⟩, step176911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155074 : Forces 17 181 18 [1,3,9,0,16,11,14,6,0,10,8,0,15,17,5,2] [] Required := by
  refine advance 9 11 ?_ step171886
  decide +kernel

theorem step127999 : Forces 17 181 17 [1,3,9,0,16,11,14,6,0,10,8,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step155070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155072⟩, True.intro⟩, True.intro⟩, step155073⟩, True.intro⟩, step155074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128000 : Forces 17 181 17 [1,3,9,0,0,11,14,6,16,10,8,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step128001 : Forces 17 181 17 [1,3,9,0,0,11,14,6,0,10,8,16,15,0,5,2] [] Required := by
  refine collision 5 8 11 13 31 ?_
  decide +kernel

theorem step128002 : Forces 17 181 17 [1,3,9,0,0,11,14,6,0,10,8,0,15,16,5,2] [] Required := by
  refine collision 5 8 12 14 31 ?_
  decide +kernel

theorem step101300 : Forces 17 181 16 [1,3,9,0,0,11,14,6,0,10,8,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127998⟩, step127999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128000⟩, True.intro⟩, True.intro⟩, step128001⟩, True.intro⟩, step128002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101301 : Forces 17 181 16 [1,3,9,0,0,11,14,6,0,10,8,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80924 : Forces 17 181 15 [1,3,9,0,0,11,14,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step101295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101296⟩, step101297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101298⟩, True.intro⟩, True.intro⟩, step101299⟩, step101300⟩, step101301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80925 : Forces 17 181 15 [1,3,9,0,0,11,0,6,14,10,8,0,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x86185062c6b14318918c41728e62678c41862083102),(2,p 0x2185b318b18c51320e61e58841842082102),(2,p 0x10c2d98c59120e61a58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step80926 : Forces 17 181 15 [1,3,9,0,0,11,0,6,0,10,8,14,0,0,5,2] [] Required := by
  refine priced 10002 [(95,p 0x86141ac20d5906a8d9a94192ce62a89041872083902),(381,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(191,p 0x86141ac1ed58d6a8c98941728e62278c41862083102),(95,p 0x2174d6b0a94941120e61a58841842082102),(381,p 0x84d6b44a5220e7162108)] ?_
  decide +kernel

theorem step101302 : Forces 17 181 16 [1,3,9,0,0,11,0,6,0,10,8,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step101303 : Forces 17 181 16 [1,3,9,15,0,11,0,6,0,10,8,0,14,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step128003 : Forces 17 181 17 [1,3,9,0,15,11,0,6,0,10,8,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step128004 : Forces 17 181 17 [1,3,9,16,15,11,0,6,0,10,8,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step155075 : Forces 17 181 18 [1,3,9,0,15,11,16,6,0,10,8,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155076 : Forces 17 181 18 [1,3,9,17,15,11,16,6,0,10,8,0,14,0,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step155077 : Forces 17 181 18 [1,3,9,0,15,11,16,6,17,10,8,0,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step155078 : Forces 17 181 18 [1,3,9,0,15,11,16,6,0,10,8,17,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x42839a41cc20e599312816938a49878c41862083102)] ?_
  decide +kernel

theorem step155079 : Forces 17 181 18 [1,3,9,0,15,11,16,6,0,10,8,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step128005 : Forces 17 181 17 [1,3,9,0,15,11,16,6,0,10,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step155075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155077⟩, True.intro⟩, True.intro⟩, step155078⟩, True.intro⟩, step155079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128006 : Forces 17 181 17 [1,3,9,0,15,11,0,6,16,10,8,0,14,0,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step128007 : Forces 17 181 17 [1,3,9,0,15,11,0,6,0,10,8,16,14,0,5,2] [] Required := by
  refine priced 10000 [(120,p 0x2141cd20e61072c83946cd4a0b96730a39489041872083902),(603,p 0x2141cd20e61072c739464c4a0b94730839478c41862083102),(361,p 0xe73839ce)] ?_
  decide +kernel

theorem step155080 : Forces 17 181 18 [1,3,9,0,15,11,0,6,0,10,8,0,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step155081 : Forces 17 181 18 [1,3,9,17,15,11,0,6,0,10,8,0,14,16,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step155082 : Forces 17 181 18 [1,3,9,0,15,11,17,6,0,10,8,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step155083 : Forces 17 181 18 [1,3,9,0,15,11,0,6,17,10,8,0,14,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step155084 : Forces 17 181 18 [1,3,9,0,15,11,0,6,0,10,8,17,14,16,5,2] [] Required := by
  refine collision 9 12 12 15 35 ?_
  decide +kernel

theorem step128008 : Forces 17 181 17 [1,3,9,0,15,11,0,6,0,10,8,0,14,16,5,2] [] Required := by
  refine splitGap ?_ step155080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155081⟩, True.intro⟩, True.intro⟩, step155082⟩, True.intro⟩, step155083⟩, True.intro⟩, True.intro⟩, step155084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101304 : Forces 17 181 16 [1,3,9,0,15,11,0,6,0,10,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step128003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128004⟩, True.intro⟩, True.intro⟩, step128005⟩, True.intro⟩, step128006⟩, True.intro⟩, True.intro⟩, step128007⟩, True.intro⟩, step128008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128009 : Forces 17 181 17 [1,3,9,0,0,11,15,6,0,10,8,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step128010 : Forces 17 181 17 [1,3,9,16,0,11,15,6,0,10,8,0,14,0,5,2] [] Required := by
  refine priced 9999 [(299,p 0x2141cd428316418a366a50312716931520a41051882884142),(120,p 0x2141cd3a6b16358a2e5a50292712931118a40a51852882942),(60,p 0x2141cd366b16318a2e525025271a2948),(719,p 0x10a0e69b318b18c51529281a2948)] ?_
  decide +kernel

theorem step155085 : Forces 17 181 18 [1,3,9,0,16,11,15,6,0,10,8,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step155086 : Forces 17 181 18 [1,3,9,17,16,11,15,6,0,10,8,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step155087 : Forces 17 181 18 [1,3,9,0,16,11,15,6,17,10,8,0,14,0,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step155088 : Forces 17 181 18 [1,3,9,0,16,11,15,6,0,10,8,17,14,0,5,2] [] Required := by
  refine priced 38 [(1,p 0x10a0e690730839641ca366a50312716930a49489041882084102),(1,p 0x10a0e690730839641ca366a50312716930a49489041872083902)] ?_
  decide +kernel

theorem step176912 : Forces 17 181 20 [1,3,9,0,16,11,15,6,0,10,8,0,14,17,5,2] [19] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step176913 : Forces 17 181 20 [1,3,9,19,16,11,15,6,0,10,8,0,14,17,5,2] [] Required := by
  refine collision 1 4 12 14 31 ?_
  decide +kernel

theorem step176914 : Forces 17 181 20 [1,3,9,0,16,11,15,6,19,10,8,0,14,17,5,2] [] Required := by
  refine priced 5 [(1,p 0xd98c58c62858841842082102)] ?_
  decide +kernel

theorem step176915 : Forces 17 181 20 [1,3,9,0,16,11,15,6,0,10,8,19,14,17,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step171887 : Forces 17 181 19 [1,3,9,0,16,11,15,6,0,10,8,0,14,17,5,2] [] Required := by
  refine splitGap ?_ step176912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176914⟩, True.intro⟩, True.intro⟩, step176915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155089 : Forces 17 181 18 [1,3,9,0,16,11,15,6,0,10,8,0,14,17,5,2] [] Required := by
  refine advance 9 11 ?_ step171887
  decide +kernel

theorem step128011 : Forces 17 181 17 [1,3,9,0,16,11,15,6,0,10,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step155085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155087⟩, True.intro⟩, True.intro⟩, step155088⟩, True.intro⟩, step155089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128012 : Forces 17 181 17 [1,3,9,0,0,11,15,6,16,10,8,0,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step128013 : Forces 17 181 17 [1,3,9,0,0,11,15,6,0,10,8,16,14,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739464c4a05a4e29262278c41862083102)] ?_
  decide +kernel

theorem step128014 : Forces 17 181 17 [1,3,9,0,0,11,15,6,0,10,8,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step101305 : Forces 17 181 16 [1,3,9,0,0,11,15,6,0,10,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step128009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128010⟩, step128011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128012⟩, True.intro⟩, True.intro⟩, step128013⟩, True.intro⟩, step128014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101306 : Forces 17 181 16 [1,3,9,0,0,11,0,6,15,10,8,0,14,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step101307 : Forces 17 181 16 [1,3,9,0,0,11,0,6,0,10,8,15,14,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x42839a41cc20e58e728c98941728e62678c41862083102),(322,p 0x2141cd20e61072cc98941728e62278c41862083102),(81,p 0x2141cd20e61072cc96941524e62268c41862083102),(161,p 0x850734a92941120e61a48841842082102)] ?_
  decide +kernel

theorem step101308 : Forces 17 181 16 [1,3,9,0,0,11,0,6,0,10,8,0,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd98c58c628b94941120e61a58841842082102),(1,p 0x18c60739c294a)] ?_
  decide +kernel

theorem step80927 : Forces 17 181 15 [1,3,9,0,0,11,0,6,0,10,8,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step101302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101303⟩, step101304⟩, True.intro⟩, step101305⟩, True.intro⟩, step101306⟩, True.intro⟩, True.intro⟩, step101307⟩, True.intro⟩, step101308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80928 : Forces 17 181 15 [1,3,9,0,0,11,0,6,0,10,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step64344 : Forces 17 181 14 [1,3,9,0,0,11,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80922⟩, step80923⟩, True.intro⟩, step80924⟩, True.intro⟩, step80925⟩, True.intro⟩, True.intro⟩, step80926⟩, step80927⟩, step80928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43002 : Forces 17 181 13 [1,3,9,0,0,11,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step64344
  decide +kernel

theorem step22536 : Forces 17 181 12 [1,3,9,0,0,11,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step43002
  decide +kernel

theorem step22537 : Forces 17 181 12 [1,3,9,0,0,0,11,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(180,p 0x10c30a0c590628d9a940c49cbaa89041882084102),(361,p 0x10c2e9ac58d628b96940a49c8a268a41852082902),(540,p 0x10bed9ac58c628b94940949c89a58841842082102),(451,p 0x42d98c6094a46962108),(720,p 0x75b318c1a294a)] ?_
  decide +kernel

theorem step22538 : Forces 17 181 12 [1,3,9,0,0,0,0,6,11,10,8,0,0,0,5,2] [] Required := by
  refine priced 9996 [(102,p 0x10c30a0c58f628631231882eaa688e41862083102),(204,p 0x10c30a0c58d628631231882eaa678c41862083102),(170,p 0x10c30a0c58d628631231882eaa278c41862083102),(102,p 0x430c26b16358a2a9a268c41852082902),(136,p 0x430c26b16318a2a9a268a41852082902),(170,p 0x430b66316318a2689e58841842082102),(68,p 0x430b66316318a2289a58841842082102),(170,p 0x85b318c226962108)] ?_
  decide +kernel

theorem step22539 : Forces 17 181 12 [1,3,9,0,0,0,0,6,0,10,8,11,0,0,5,2] [] Required := by
  refine priced 10002 [(42,p 0x10c2835841ab20d51b352832ba689041872083902),(276,p 0x10c2835841ab20d51b352832ba688e41862083102),(192,p 0x10c2835841ab1cd51931282e9a278c41862083102),(63,p 0x10c2735835ab1ad5192d282a8a268a41852082902),(319,p 0x42d9ad61525282279a58841842082102),(446,p 0x426b5a2529226962108),(318,p 0x1a294a)] ?_
  decide +kernel

theorem step22540 : Forces 17 181 12 [1,3,9,0,0,0,0,6,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b20c51b31282eba688c41862083102),(615,p 0x10a0e69f358b1ac5172d282a8a268a41852082902),(154,p 0x10a0e69b358b18c5172d282689e58841842082102),(308,p 0x10a0e69b358b18c51729282289a58841842082102),(615,p 0x79a294a)] ?_
  decide +kernel

theorem step22541 : Forces 17 181 12 [1,3,9,0,0,0,0,6,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step9259 : Forces 17 181 11 [1,3,9,0,0,0,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22534⟩, step22535⟩, step22536⟩, step22537⟩, True.intro⟩, step22538⟩, True.intro⟩, True.intro⟩, step22539⟩, step22540⟩, step22541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9260 : Forces 17 181 11 [1,3,9,0,0,0,0,6,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x218506b083566d931282eaa678c41862083102),(351,p 0x218506b083566d931282e9a278c41862083102),(351,p 0x42d9ad6174c94a089e5922106),(175,p 0x109ad6972529226962108),(176,p 0xa52839ce)] ?_
  decide +kernel

end Pure17L181
