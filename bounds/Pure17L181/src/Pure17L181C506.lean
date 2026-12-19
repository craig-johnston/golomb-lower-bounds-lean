import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22056 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51931282e51cc4cf34618830c2),(4,p 0x21861418b1ac5192d282e51cc44f34618830c2),(12,p 0x21861398b1ac5192d282a49cc44f34518828c2),(8,p 0x2185b318b18c51729282641cc3cb24418820c2),(4,p 0x42db2631629292239cc3491c318818c2),(2,p 0x42d98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42359 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step42360 : Forces 17 181 13 [1,3,11,12,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0x86184e62c6b1464c4a0a94731118a40c51862883142),(1111,p 0x85d6cc62ca92941120e61a2948)] ?_
  decide +kernel

theorem step64032 : Forces 17 181 14 [1,3,11,0,12,8,0,6,0,9,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step64033 : Forces 17 181 14 [1,3,11,13,12,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939439c8),(4,p 0x86185062c6b1464b4a0b94730839439c8),(12,p 0x86184e62c6b1464b4a0a92730839439c8),(8,p 0x430b66316318a2e52504c839839ca),(4,p 0x42db2631629292239cc),(2,p 0x42d98c6094a439ce)] ?_
  decide +kernel

theorem step64034 : Forces 17 181 14 [1,3,11,0,12,8,13,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64035 : Forces 17 181 14 [1,3,11,0,12,8,0,6,13,9,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64036 : Forces 17 181 14 [1,3,11,0,12,8,0,6,0,9,10,13,0,0,5,2] [] Required := by
  refine priced 84 [(5,p 0x430a0d6106ac6b5464c4a0b94730839478c41862083102),(1,p 0x430a0d6106ac6b5464c4a0a92730839478c41862083102),(2,p 0x216cd6b0992941120e6122106),(2,p 0x2135ad264a504473982108)] ?_
  decide +kernel

theorem step64037 : Forces 17 181 14 [1,3,11,0,12,8,0,6,0,9,10,0,13,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42839a85062c731464c4a0b94730939488c41862083102),(196,p 0x42839a74d62c63145cb4a0a92730839468a41852082902),(981,p 0x739c)] ?_
  decide +kernel

theorem step64038 : Forces 17 181 14 [1,3,11,0,12,8,0,6,0,9,10,0,0,13,5,2] [] Required := by
  refine collision 4 6 13 16 20 ?_
  decide +kernel

theorem step42361 : Forces 17 181 13 [1,3,11,0,12,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step64032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64033⟩, True.intro⟩, True.intro⟩, step64034⟩, True.intro⟩, step64035⟩, True.intro⟩, True.intro⟩, step64036⟩, step64037⟩, step64038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42362 : Forces 17 181 13 [1,3,11,0,0,8,12,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10008 [(275,p 0x86185062c83146cd4a0624e2d262e89041882084102),(75,p 0x86185062c83146cc4a05a4e2d262a89041882084102),(224,p 0x430b66b16318a2e525025271e58841842082102),(150,p 0x2185b358b18c51529281a48841842082102),(225,p 0x2185b318b18c51529281a48841842082102),(387,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step42363 : Forces 17 181 13 [1,3,11,0,0,8,0,6,12,9,10,0,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x86185062c6b14318918c41728e62678c41862083102),(1,p 0x2185b318b18c51320e61e58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step42364 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,10,12,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step64039 : Forces 17 181 14 [1,3,11,0,0,8,0,6,0,9,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step64040 : Forces 17 181 14 [1,3,11,13,0,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x42839a85062c73146cc4a0b96731320a41051872883942),(448,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(448,p 0x850734d98c58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step127590 : Forces 17 181 17 [1,3,11,0,13,8,0,6,0,9,10,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127591 : Forces 17 181 17 [1,3,11,16,13,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step127592 : Forces 17 181 17 [1,3,11,0,13,8,16,6,0,9,10,0,12,0,5,2] [] Required := by
  refine priced 2499 [(111,p 0x2141cd428316418a366a50312716930b49489041882084102),(278,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step127593 : Forces 17 181 17 [1,3,11,0,13,8,0,6,16,9,10,0,12,0,5,2] [] Required := by
  refine priced 10000 [(286,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(285,p 0x10a0e6a1398b1ac50c624a94730839468c41862083102),(572,p 0x850734d9ac58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127594 : Forces 17 181 17 [1,3,11,0,13,8,0,6,0,9,10,16,12,0,5,2] [] Required := by
  refine priced 9998 [(192,p 0x2141cd20e61072c739464c4a0b94730939488c41862083102),(385,p 0x2141cd20e61072c739464c4a0b94730939478c41862083102),(192,p 0x10a0e690730739664b4a0a92730839468c41862083102),(577,p 0xe73839ce)] ?_
  decide +kernel

theorem step127595 : Forces 17 181 17 [1,3,11,0,13,8,0,6,0,9,10,0,12,16,5,2] [] Required := by
  refine collision 4 6 13 15 21 ?_
  decide +kernel

theorem step101009 : Forces 17 181 16 [1,3,11,0,13,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step127590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127591⟩, True.intro⟩, True.intro⟩, step127592⟩, True.intro⟩, step127593⟩, True.intro⟩, True.intro⟩, step127594⟩, True.intro⟩, step127595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80727 : Forces 17 181 15 [1,3,11,0,13,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step101009
  decide +kernel

theorem step64041 : Forces 17 181 14 [1,3,11,0,13,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step80727
  decide +kernel

theorem step64042 : Forces 17 181 14 [1,3,11,0,0,8,13,6,0,9,10,0,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64043 : Forces 17 181 14 [1,3,11,0,0,8,0,6,13,9,10,0,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64044 : Forces 17 181 14 [1,3,11,0,0,8,0,6,0,9,10,13,12,0,5,2] [] Required := by
  refine priced 84 [(5,p 0x2141cd20e61072cc98941728e62278c41862083102),(1,p 0x2141cd20e61072cc98941524e62278c41862083102),(2,p 0x41ce264a504483986922106),(2,p 0x1073899294111ce6162108)] ?_
  decide +kernel

theorem step64045 : Forces 17 181 14 [1,3,11,0,0,8,0,6,0,9,10,0,12,13,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac58c628b94941120e61e58841842082102),(1,p 0x294a)] ?_
  decide +kernel

theorem step42365 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step64039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64040⟩, step64041⟩, True.intro⟩, step64042⟩, True.intro⟩, step64043⟩, True.intro⟩, True.intro⟩, step64044⟩, True.intro⟩, step64045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42366 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,10,0,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step22057 : Forces 17 181 12 [1,3,11,0,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step42359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42360⟩, step42361⟩, True.intro⟩, step42362⟩, True.intro⟩, step42363⟩, True.intro⟩, True.intro⟩, step42364⟩, step42365⟩, step42366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22058 : Forces 17 181 12 [1,3,0,11,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c30a0c590628c9894172ce622414834618830c2),(334,p 0x10c309cc58d628c98941728e622414834618830c2),(166,p 0x10c2d98c58c628b94941320e61e314824418820c2),(222,p 0x10c2d98c58c628a94941120e61a314824418820c2),(167,p 0x10c2d98c58c628a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step22059 : Forces 17 181 12 [1,3,0,0,11,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step22060 : Forces 17 181 12 [1,3,0,0,0,8,11,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step22061 : Forces 17 181 12 [1,3,0,0,0,8,0,6,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 9996 [(102,p 0x10c30a0c58f628631231882e51cc4d13c618830c2),(204,p 0x10c30a0c58d628631231882e51cc4cf34618830c2),(170,p 0x10c30a0c58d628631231882e51cc44f34618830c2),(102,p 0x430c26b16358a2a49cc44d34518828c2),(136,p 0x430c26b16318a2a49cc44d2c518828c2),(170,p 0x430b66316318a2641cc3cb24418820c2),(68,p 0x430b66316318a2241cc34b24418820c2),(170,p 0x216cc63041ce2c91c318818c2)] ?_
  decide +kernel

theorem step22062 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(96,p 0x10c2835841ab20d51b31282e59cc4513c618830c2),(95,p 0x10c2835841ab20d51b31282e59cc45134618830c2),(96,p 0x10c2835841ab1cd51931282e59cc45134618830c2),(191,p 0x10c2835841ab1ad51931282e51cc45134618830c2),(192,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(96,p 0x109ad69525282241cc34924418820c2),(191,p 0x426b5a29292239cc3491c318818c2),(143,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42367 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,10,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51931282e51cc4cf34618830c2),(4,p 0x10a0e6a1418b1ac5192d282e51cc44f34618830c2),(12,p 0x10a0e6a1398b1ac5192d282a49cc44f34518828c2),(8,p 0x10a0e69b318b18c51729282641cc3cb24418820c2),(4,p 0x41ce32631629292239cc3491c318818c2),(2,p 0x41ce18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step64046 : Forces 17 181 14 [1,3,12,0,0,8,0,6,0,9,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step64047 : Forces 17 181 14 [1,3,12,13,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(149,p 0x42839a85062c73146cc4a0b96731320a41051872883942),(448,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(448,p 0x850734d98c58c628b94941120e61a2948)] ?_
  decide +kernel

theorem step80728 : Forces 17 181 15 [1,3,12,0,13,8,0,6,0,9,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step80729 : Forces 17 181 15 [1,3,12,14,13,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939439c8),(4,p 0x42839a85062c6b1464b4a0b94730839439c8),(12,p 0x42839a84e62c6b1464b4a0a92730839439c8),(8,p 0x2141cd366316318a2e52504c839839ca),(4,p 0x41ce32631629292239cc),(2,p 0x41ce18c6094a439ce)] ?_
  decide +kernel

theorem step80730 : Forces 17 181 15 [1,3,12,0,13,8,14,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10007 [(278,p 0x2141cd428316418a366a502d2716930b49489041882084102),(278,p 0x2141cd428316358a3262502d2714930949478c41862083102),(833,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step80731 : Forces 17 181 15 [1,3,12,0,13,8,0,6,14,9,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x2141cd428316358a18c48c620b94730939478c41862083102),(156,p 0x850734d9ac58c628992730839468a41852082902),(156,p 0x41ce18c60839c2108),(313,p 0x41ce18c60739c2108),(156,p 0x739c)] ?_
  decide +kernel

theorem step80732 : Forces 17 181 15 [1,3,12,0,13,8,0,6,0,9,10,14,11,0,5,2] [] Required := by
  refine priced 50 [(3,p 0x10a0e690730839664c4a0a94730939478c41862083102),(1,p 0x85073483985cb4a0a92730839468c41852082902),(1,p 0x41ce264a504473982108),(2,p 0xe73839ce)] ?_
  decide +kernel

theorem step80733 : Forces 17 181 15 [1,3,12,0,13,8,0,6,0,9,10,0,11,14,5,2] [] Required := by
  refine collision 4 6 13 16 21 ?_
  decide +kernel

theorem step64048 : Forces 17 181 14 [1,3,12,0,13,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step80728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80729⟩, True.intro⟩, True.intro⟩, step80730⟩, True.intro⟩, step80731⟩, True.intro⟩, True.intro⟩, step80732⟩, True.intro⟩, step80733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64049 : Forces 17 181 14 [1,3,12,0,0,8,13,6,0,9,10,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step64050 : Forces 17 181 14 [1,3,12,0,0,8,0,6,13,9,10,0,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64051 : Forces 17 181 14 [1,3,12,0,0,8,0,6,0,9,10,13,11,0,5,2] [] Required := by
  refine priced 84 [(5,p 0x2141cd20e61072cc98941728e62278c41862083102),(1,p 0x2141cd20e61072cc98941524e62278c41862083102),(2,p 0x41ce264a504483986922106),(2,p 0x1073899294111ce6162108)] ?_
  decide +kernel

theorem step80734 : Forces 17 181 15 [1,3,12,0,0,8,0,6,0,9,10,0,11,13,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0c58d628c98941728e62678c41862083102),(4,p 0x10a0c58d628c96941728e62278c41862083102),(12,p 0x109cc58d628c96941524e62278c41852082902),(8,p 0xd98c58c628b94941320e61e58841842082102),(4,p 0x19318b1494911ce61a2108),(2,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step80735 : Forces 17 181 15 [1,3,12,14,0,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine collision 1 4 12 15 29 ?_
  decide +kernel

theorem step154754 : Forces 17 181 18 [1,3,12,0,14,8,0,6,0,9,10,0,11,13,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154755 : Forces 17 181 18 [1,3,12,17,14,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step154756 : Forces 17 181 18 [1,3,12,0,14,8,17,6,0,9,10,0,11,13,5,2] [] Required := by
  refine collision 5 8 12 16 31 ?_
  decide +kernel

theorem step154757 : Forces 17 181 18 [1,3,12,0,14,8,0,6,17,9,10,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c60739c2108)] ?_
  decide +kernel

theorem step154758 : Forces 17 181 18 [1,3,12,0,14,8,0,6,0,9,10,17,11,13,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a0b94730939478c41862083102),(4,p 0x64b4a0b94730839478c41862083102),(12,p 0x64b4a0a92730839478c41852082902),(8,p 0x5ca4a0990730739458841842082102),(4,p 0x52524473982108),(2,p 0x12948739c2108)] ?_
  decide +kernel

theorem step127596 : Forces 17 181 17 [1,3,12,0,14,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine splitGap ?_ step154754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154755⟩, True.intro⟩, True.intro⟩, step154756⟩, True.intro⟩, step154757⟩, True.intro⟩, True.intro⟩, step154758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101010 : Forces 17 181 16 [1,3,12,0,14,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine advance 0 3 ?_ step127596
  decide +kernel

theorem step80736 : Forces 17 181 15 [1,3,12,0,14,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine advance 1 3 ?_ step101010
  decide +kernel

theorem step80737 : Forces 17 181 15 [1,3,12,0,0,8,14,6,0,9,10,0,11,13,5,2] [] Required := by
  refine collision 6 8 13 16 20 ?_
  decide +kernel

theorem step80738 : Forces 17 181 15 [1,3,12,0,0,8,0,6,14,9,10,0,11,13,5,2] [] Required := by
  refine collision 7 9 13 16 20 ?_
  decide +kernel

theorem step80739 : Forces 17 181 15 [1,3,12,0,0,8,0,6,0,9,10,14,11,13,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step64052 : Forces 17 181 14 [1,3,12,0,0,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine splitGap ?_ step80734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80735⟩, step80736⟩, True.intro⟩, step80737⟩, True.intro⟩, step80738⟩, True.intro⟩, True.intro⟩, step80739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42368 : Forces 17 181 13 [1,3,12,0,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step64046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64047⟩, step64048⟩, True.intro⟩, step64049⟩, True.intro⟩, step64050⟩, True.intro⟩, True.intro⟩, step64051⟩, True.intro⟩, step64052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42369 : Forces 17 181 13 [1,3,0,12,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x8507350a0c58d628c96941728e622394834618830c2),(333,p 0x850734d98c58c628b94941320e61e294824418820c2)] ?_
  decide +kernel

theorem step42370 : Forces 17 181 13 [1,3,0,0,12,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 9996 [(571,p 0x8507350a0c58e628c98941728e612729134618830c2),(286,p 0x850734d9ac58c628b96941320e610728d2c418820c2),(857,p 0xe73818c6)] ?_
  decide +kernel

theorem step42371 : Forces 17 181 13 [1,3,0,0,0,8,12,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(52,p 0x8507350a0c590628d9a940c49c5a4c55144718838c2),(181,p 0x8507350a0c590628d98940b49c5a4c4d144718838c2),(51,p 0x8507350a0c590628d98940b49c5a4c4d13c718838c2),(362,p 0x42839a74d62c63145ca4a04a4e44d24418820c2),(155,p 0x42839a6cd62c63145ca4a04a4e44d24418820c2),(362,p 0x42839a6cd62c63145ca4a04a4e3cb24418820c2),(26,p 0x109ce68c6304a523491c318818c2)] ?_
  decide +kernel

theorem step42372 : Forces 17 181 13 [1,3,0,0,0,8,0,6,12,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(181,p 0x8507350a0c58e628631231882e51cc4d134618830c2),(124,p 0x8507350a0c58d628631231882e51cc4cf34618830c2),(181,p 0x8507350a0c58d628631231882e51cc44f34618830c2),(22,p 0x2141cd426b16318a2a49cc44d34518828c2),(195,p 0x2141cd426b16318a2a49cc44d2c518828c2),(22,p 0x2141cd3a6b16318a2a41cc44d2c518828c2),(123,p 0x2141cd366316318a2641cc3cb24418820c2),(124,p 0x2141cd366316318a2241cc34b24418820c2),(7,p 0x109ce699318b2241cc34924318818c2),(80,p 0x20e70c63041ce2c91c318818c2),(65,p 0x3dce18c60839c294a1c318818c2),(51,p 0x18c6)] ?_
  decide +kernel

theorem step42373 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,10,12,11,0,5,2] [] Required := by
  refine priced 9996 [(102,p 0x850734839841cb1ee51931282e51cc4d13c618830c2),(204,p 0x42839a41cc20e59931282e51cc4cf34618830c2),(170,p 0x42839a41cc20e59931282e51cc44f34618830c2),(102,p 0x2141cd20e6172d282a49cc44d34518828c2),(136,p 0x2141cd20e6172d282a49cc44d2c518828c2),(68,p 0x10a0e69729282641cc3cb24418820c2),(102,p 0x10a0e69529282641cc3cb24418820c2),(68,p 0x10a0e69529282241cc34b24418820c2),(170,p 0x20e7094a441ce2c91c318818c2)] ?_
  decide +kernel

theorem step42374 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,10,0,11,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step22063 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step42367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42368⟩, step42369⟩, step42370⟩, True.intro⟩, step42371⟩, True.intro⟩, step42372⟩, True.intro⟩, True.intro⟩, step42373⟩, True.intro⟩, step42374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42375 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,10,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42376 : Forces 17 181 13 [1,3,12,0,0,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step42377 : Forces 17 181 13 [1,3,0,12,0,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine priced 10004 [(347,p 0x430a0c58e628c9894172ce62241483c618830c2),(70,p 0x430a0c58e628c98941728e622414834618830c2),(69,p 0x430a0c58e628c98941728e622394834618830c2),(70,p 0x4309cc58d628c96941524e622394834618830c2),(69,p 0x42d98c58c628b94941320e61e31482c418820c2),(139,p 0x42d98c58c628b94941320e61e314824418820c2),(69,p 0x42d98c58c628b94941120e61a314824418820c2),(209,p 0x42d98c58c628b94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step42378 : Forces 17 181 13 [1,3,0,0,12,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0c58e628c98941728e612729134618830c2),(196,p 0x216cc62cb94941120e60e728d24418820c2),(196,p 0xe98c61325281073891c318818c2),(393,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step42379 : Forces 17 181 13 [1,3,0,0,0,8,12,6,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step42380 : Forces 17 181 13 [1,3,0,0,0,8,0,6,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 7 9 13 16 18 ?_
  decide +kernel

theorem step42381 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,10,12,0,11,5,2] [] Required := by
  refine priced 9999 [(121,p 0x42835841ab1cd51931282e51cc4d134618830c2),(364,p 0x42835841ab1cd51931282e51cc45134618830c2),(121,p 0x42835841ab1ad51931282e51cc44f34618830c2),(242,p 0x109ad61729282641cc3cb24418820c2),(122,p 0x6b5a29292239cc3491c318818c2),(303,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42382 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,10,0,12,11,5,2] [] Required := by
  refine priced 10002 [(236,p 0x21418b1ec51931282e51cc4d134618830c2),(158,p 0x21418b1cc5192d282e51cc45134618830c2),(157,p 0x21398b1ac5172d282a49cc44d34518828c2),(158,p 0xd98c59729282241cc34d24418820c2),(630,p 0xd98c59529282241cc34b24318818c2),(78,p 0x18c6094a439ce3491c318818c2)] ?_
  decide +kernel

theorem step22064 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step42375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42376⟩, step42377⟩, step42378⟩, True.intro⟩, step42379⟩, True.intro⟩, step42380⟩, True.intro⟩, True.intro⟩, step42381⟩, step42382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9109 : Forces 17 181 11 [1,3,0,0,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step22056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22057⟩, step22058⟩, step22059⟩, True.intro⟩, step22060⟩, True.intro⟩, step22061⟩, True.intro⟩, True.intro⟩, step22062⟩, step22063⟩, step22064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22065 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab51931282e51cc4cf34618830c2),(4,p 0x218506b109ab5192d282e51cc44f34618830c2),(12,p 0x218506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x2184d6b0c98b51729282641cc3cb24418820c2),(4,p 0x2135ad325ad429292239cc3491c318818c2),(2,p 0x2135ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42383 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,0,10,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98941728e62678c41862083102),(4,p 0x10c2835884d5a8c96941728e62278c41862083102),(12,p 0x10c2835874d5a8c96941524e62278c41852082902),(8,p 0x10c26b5864c5a8b94941320e61e58841842082102),(4,p 0x109ad6992d6a1494911ce61a2108),(2,p 0x109ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step42384 : Forces 17 181 13 [1,3,11,12,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x86141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x10ba6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step42385 : Forces 17 181 13 [1,3,11,0,12,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(110,p 0x86141ac4272d464c4a0b94730939478c41862083102),(275,p 0x86141ac4272d464c4a0a94730939478c41862083102),(110,p 0x86141ac426ad464c4a0a94730939478c41862083102),(274,p 0x86141ac3a6ad464b4a0a94730939478c41862083102),(165,p 0x84d6b45ad625292239cc),(165,p 0x1ce70b5ac39ce),(275,p 0x739c)] ?_
  decide +kernel

theorem step42386 : Forces 17 181 13 [1,3,11,0,0,8,12,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(288,p 0x86141ac4282d46cd4a0624e2d262a89041882084102),(14,p 0x86141ac3a6ad45cb4a0524e29262268c41852082902),(14,p 0x86141ac3a6ad45cb4a0524e25262268841842082102),(14,p 0x86141ac366ad45cb4a0524e25262268841842082102),(27,p 0x4309cd61b316a2a525025271e58841842082102),(701,p 0x4309ad619316a2a525025271e58841842082102),(27,p 0x4309ad619316a2a525025271e48841842082102),(179,p 0x2174d6b0c96b51325281a2108)] ?_
  decide +kernel

theorem step42387 : Forces 17 181 13 [1,3,11,0,0,8,0,6,12,9,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(51,p 0x86141ac426ad4316918b41728e62678c41862083102),(51,p 0x86141ac3a6ad4316918b41528e62278c41862083102),(254,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(51,p 0x86141ac366ad4316916b41528e62268c41862083102),(204,p 0x86141ac366ad4316916b41528e62268a41852082902),(254,p 0x86141ac366ad4316916b41528e61e68a41852082902),(51,p 0x86141ac3662d4316916b41528e61e68a41852082902),(254,p 0x84d6b4c96b5111ce61a2108),(179,p 0x84d6b45ad61ce7162108)] ?_
  decide +kernel

theorem step42388 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,12,10,0,0,5,2] [] Required := by
  refine priced 10000 [(30,p 0x86141ac20d58e6a8c98941728e62688c41862083102),(92,p 0x86141ac20d58e6a8c98941728e62678c41862083102),(425,p 0x86141ac20d58e6a8c98941728e62278c41862083102),(122,p 0x86141ac20d58d6a8c98941728e62278c41862083102),(30,p 0x86141ac1cd58d6a8c98941728e62278c41862083102),(30,p 0x2174d6b0a92941120e61a58841842082102),(31,p 0x84d6b4a92941120e61a48841842082102),(304,p 0x2135ad264a504483986922106)] ?_
  decide +kernel

theorem step42389 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,0,10,12,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x850734839884e5a8d98941728e62288c41862083102),(162,p 0x850734839884e5a8c98941528e62278c41862083102),(564,p 0x85073483986cd5a8b96941524e62268a41852082902),(81,p 0x85073483986cd5a8b96941524e62268a41842082102),(322,p 0x39ce)] ?_
  decide +kernel

theorem step64053 : Forces 17 181 14 [1,3,11,0,0,8,0,6,0,9,0,10,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e62678c41862083102),(4,p 0x42835884d5a8c96941728e62278c41862083102),(12,p 0x42835874d5a8c96941524e62278c41852082902),(8,p 0x426b5864c5a8b94941320e61e58841842082102),(4,p 0x1ad6992d6a1494911ce61a2108),(2,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step64054 : Forces 17 181 14 [1,3,11,13,0,8,0,6,0,9,0,10,0,12,5,2] [] Required := by
  refine priced 10000 [(714,p 0x2141ac3a6ad464b4a0a9273111ca40c51852882942),(715,p 0x3a6b5864c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step64055 : Forces 17 181 14 [1,3,11,0,13,8,0,6,0,9,0,10,0,12,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac426ad464c4a0a94730939488c41862083102),(715,p 0x35ad16b5894a439ce)] ?_
  decide +kernel

theorem step64056 : Forces 17 181 14 [1,3,11,0,0,8,13,6,0,9,0,10,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step64057 : Forces 17 181 14 [1,3,11,0,0,8,0,6,13,9,0,10,0,12,5,2] [] Required := by
  refine collision 7 9 13 16 19 ?_
  decide +kernel

theorem step64058 : Forces 17 181 14 [1,3,11,0,0,8,0,6,0,9,13,10,0,12,5,2] [] Required := by
  refine priced 9998 [(357,p 0x2141ac20d58e6a8c98941728e62278c41862083102),(357,p 0x2141ac1ed58d6a8c98941728e62278c41862083102),(715,p 0xd6b44a5220e7162108)] ?_
  decide +kernel

theorem step64059 : Forces 17 181 14 [1,3,11,0,0,8,0,6,0,9,0,10,13,12,5,2] [] Required := by
  refine priced 10004 [(233,p 0x84d5a8c98941728e62678c41862083102),(116,p 0x74d5a8c96941524e62268c41862083102),(232,p 0x74d5a8c96941524e62268c41852082902),(233,p 0x6cd5a8b96941524e62268a41852082902),(233,p 0x6cc5a8a94941320e61e58841842082102),(232,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step42390 : Forces 17 181 13 [1,3,11,0,0,8,0,6,0,9,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step64053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64054⟩, step64055⟩, True.intro⟩, step64056⟩, True.intro⟩, step64057⟩, True.intro⟩, step64058⟩, True.intro⟩, step64059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22066 : Forces 17 181 12 [1,3,11,0,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step42383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42384⟩, step42385⟩, True.intro⟩, step42386⟩, True.intro⟩, step42387⟩, True.intro⟩, step42388⟩, True.intro⟩, step42389⟩, step42390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22067 : Forces 17 181 12 [1,3,0,11,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(33,p 0x10c283588505a8c98941728e622414834618830c2),(585,p 0x10c283587cd5a8c98941728e622414834618830c2),(19,p 0x10c2835874d5a8c96941528e622314824418820c2),(112,p 0x10c2735864c5a8a94941320e61a294824418820c2),(187,p 0x10c2735864c5a8a94941120e61a294824418820c2),(113,p 0x10be6b5864c5a8a94941120e61a294824418820c2),(18,p 0xe73839ce)] ?_
  decide +kernel

theorem step22068 : Forces 17 181 12 [1,3,0,0,11,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x10c2835884e5a8c98941528e612729134618830c2),(172,p 0x84d6b45ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step22069 : Forces 17 181 12 [1,3,0,0,0,8,11,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(68,p 0x10c283588505a8d9a940c49c5a4c55144818840c2),(102,p 0x10c283588505a8d98940c49c5a4c55144818840c2),(227,p 0x10c2835884e5a8c98940b49c524c4d134618830c2),(79,p 0x10c283586cc5a8b94940a49c4a4c44d24418820c2),(46,p 0x86139ac3662d454a4a04a4e3cb24418820c2),(521,p 0x86135ac3262d454a4a04a4e3cb24418820c2),(113,p 0x42d9ad6192d6a264a502c91c318818c2)] ?_
  decide +kernel

theorem step22070 : Forces 17 181 12 [1,3,0,0,0,8,0,6,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(635,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(317,p 0x4309ad6192d6a2641cc34b24418820c2),(159,p 0x109ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step22071 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,11,10,0,0,5,2] [] Required := by
  refine priced 10002 [(96,p 0x10c2835841ab20d51b31282e59cc4513c618830c2),(95,p 0x10c2835841ab20d51b31282e59cc45134618830c2),(96,p 0x10c2835841ab1cd51931282e59cc45134618830c2),(191,p 0x10c2835841ab1ad51931282e51cc45134618830c2),(192,p 0x10c2835841ab1ad51931282e51cc44f34618830c2),(96,p 0x109ad69525282241cc34924418820c2),(191,p 0x426b5a29292239cc3491c318818c2),(143,p 0x109ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22072 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 10002 [(37,p 0x10a0e6907310a0b51b35283259cc55144718838c2),(19,p 0x10a0e6907310a0b51b31282e51cc4d134618830c2),(19,p 0x10a0e69073109ab51b31282e51cc4d134618830c2),(18,p 0x10a0e69073109ab51b31282e51cc4cf34618830c2),(131,p 0x10a0e690730e9ab5192d282a51cc44f34518828c2),(505,p 0x10a0e690730e9ab5192d282a49cc44f34518828c2),(131,p 0x10a0e690730d9ab5172d282a49cc44d2c418820c2),(131,p 0x10a0e690730d9ab51729282641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42391 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step42392 : Forces 17 181 13 [1,3,12,0,0,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step42393 : Forces 17 181 13 [1,3,0,12,0,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine priced 714 [(9,p 0x42835884e5a8c98941728e626414834618830c2),(19,p 0x42835884e5a8c98941728e622414834618830c2),(2,p 0x42835884d5a8c98941728e622414834618830c2),(7,p 0x42835874d5a8c98941728e622414834618830c2),(2,p 0x4283586cd5a8c96941528e622394834618830c2),(38,p 0x426b5864c5a8a94941320e61a314824418820c2),(3,p 0x3a6b5864c5a8a94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step42394 : Forces 17 181 13 [1,3,0,0,12,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine priced 10002 [(109,p 0x42835884f5a8c98941728e612729134618830c2),(108,p 0x42835884d5a8c98941728e612729134618830c2),(218,p 0x42835884d5a8c98941528e612729134618830c2),(217,p 0x42835884d5a8c98941528e612728f34618830c2),(109,p 0x4283586cc5a8b96941524e610728d2c518828c2),(109,p 0x3a6b5864b5a8a92941120e60e72891c318818c2)] ?_
  decide +kernel

theorem step42395 : Forces 17 181 13 [1,3,0,0,0,8,12,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 13 16 18 ?_
  decide +kernel

theorem step42396 : Forces 17 181 13 [1,3,0,0,0,8,0,6,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 7 9 13 16 18 ?_
  decide +kernel

theorem step42397 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,12,10,0,11,5,2] [] Required := by
  refine priced 80 [(1,p 0x42835841ab1cd51931282e51cc4d134618830c2),(3,p 0x42835841ab1cd51931282e51cc45134618830c2),(1,p 0x42835841ab1ad51931282e51cc44f34618830c2),(2,p 0x109ad61729282641cc3cb24418820c2),(1,p 0x6b5a29292239cc3491c318818c2)] ?_
  decide +kernel

theorem step42398 : Forces 17 181 13 [1,3,0,0,0,8,0,6,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step22073 : Forces 17 181 12 [1,3,0,0,0,8,0,6,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step42391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42392⟩, step42393⟩, step42394⟩, True.intro⟩, step42395⟩, True.intro⟩, step42396⟩, True.intro⟩, step42397⟩, True.intro⟩, step42398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9110 : Forces 17 181 11 [1,3,0,0,0,8,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22066⟩, step22067⟩, step22068⟩, True.intro⟩, step22069⟩, True.intro⟩, step22070⟩, True.intro⟩, step22071⟩, True.intro⟩, step22072⟩, step22073⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
