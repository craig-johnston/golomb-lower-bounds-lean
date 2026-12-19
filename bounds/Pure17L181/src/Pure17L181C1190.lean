import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step92098 : Forces 17 181 15 [1,6,4,0,0,9,0,12,0,8,0,0,13,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8c98941728e62678c41862083102),(4,p 0x10a0e6a184d5a8c96941728e62278c41862083102),(12,p 0x10a0e6a174d5a8c96941524e62278c41852082902),(8,p 0x10a0e69b64c5a8b94941320e61e58841842082102),(4,p 0x839c6592d6a1494911ce61a2108),(2,p 0x839c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step92099 : Forces 17 181 15 [1,6,4,14,0,9,0,12,0,8,0,0,13,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x8507350c282d46cc4a0b9673151ca40e51872883942),(129,p 0x8507350c272d46cc4a0b9473111ca40e51862883142),(42,p 0x8507350ba6ad464b4a0a9273111ca40c51862883142),(428,p 0x8507350b66ad464b4a0a92731118a40c51852882942),(256,p 0x2141cd36c98b51729282241cc3c52902946),(43,p 0x42739a6d9316a2a5250448398314a),(299,p 0x20e7195cb5a85252447398294a),(171,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step92100 : Forces 17 181 15 [1,6,4,0,14,9,0,12,0,8,0,0,13,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x8507350ba6ad464b4a0a94730839468c41862083102),(834,p 0xf738c96b5894a439ce)] ?_
  decide +kernel

theorem step116570 : Forces 17 181 16 [1,6,4,0,0,9,14,12,0,8,0,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step116571 : Forces 17 181 16 [1,6,4,15,0,9,14,12,0,8,0,0,13,0,3,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step116572 : Forces 17 181 16 [1,6,4,0,15,9,14,12,0,8,0,0,13,0,3,2] [] Required := by
  refine priced 5001 [(349,p 0x2141cd42e9ab5192d2814938a49878c41862083102),(116,p 0x850734db25ad45494a048841842082102),(814,p 0x739c64b5ac4a52)] ?_
  decide +kernel

theorem step116573 : Forces 17 181 16 [1,6,4,0,0,9,14,12,15,8,0,0,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step116574 : Forces 17 181 16 [1,6,4,0,0,9,14,12,0,8,15,0,13,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step116575 : Forces 17 181 16 [1,6,4,0,0,9,14,12,0,8,0,15,13,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x42839a41cc366ad464b4a0524e25262268c41852082902),(185,p 0x850734c98b51525281a48841842082102),(185,p 0x3dce16b5894a4294a),(185,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step116576 : Forces 17 181 16 [1,6,4,0,0,9,14,12,0,8,0,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62529162108)] ?_
  decide +kernel

theorem step92101 : Forces 17 181 15 [1,6,4,0,0,9,14,12,0,8,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step116570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116571⟩, step116572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116573⟩, True.intro⟩, step116574⟩, step116575⟩, True.intro⟩, step116576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92102 : Forces 17 181 15 [1,6,4,0,0,9,0,12,14,8,0,0,13,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x8507350b66ad4316916b41524e62268c41852082902),(286,p 0x42839a6d9316a16b49320e61e58841842082102),(286,p 0xf738c96b58739c294a)] ?_
  decide +kernel

theorem step116577 : Forces 17 181 16 [1,6,4,0,0,9,0,12,0,8,14,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step116578 : Forces 17 181 16 [1,6,4,15,0,9,0,12,0,8,14,0,13,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x42839a85062c83146cc4a0b9673151ca40e51872883942),(129,p 0x42839a85062c73146cc4a0b9473111ca40e51862883142),(42,p 0x42839a84e62c6b1464b4a0a9273111ca40c51862883142),(428,p 0x42839a84d62c6b1464b4a0a92731118a40c51852882942),(256,p 0x10a0e69b318b18c51729282241cc3c52902946),(43,p 0x2139cd366316318a2a5250448398314a),(299,p 0x20e70c6305252447398294a),(171,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step116579 : Forces 17 181 16 [1,6,4,0,15,9,0,12,0,8,14,0,13,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x42839a84e62c6b1464b4a0a92730839468c41862083102),(555,p 0x42839a6cd62c63145ca4a0990730739458a41842082102),(1111,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step147779 : Forces 17 181 17 [1,6,4,0,0,9,15,12,0,8,14,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step147780 : Forces 17 181 17 [1,6,4,16,0,9,15,12,0,8,14,0,13,0,3,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step147781 : Forces 17 181 17 [1,6,4,0,16,9,15,12,0,8,14,0,13,0,3,2] [] Required := by
  refine priced 10001 [(690,p 0x10a0e6a1358b1ac5192d2814938949868c41862083102),(344,p 0x42839a6cc62c63145ca4a058841842082102),(1380,p 0x1ce70c6304a52),(345,p 0xe7386318)] ?_
  decide +kernel

theorem step147782 : Forces 17 181 17 [1,6,4,0,0,9,15,12,16,8,14,0,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step169420 : Forces 17 181 18 [1,6,4,0,0,9,15,12,0,8,14,16,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step169421 : Forces 17 181 18 [1,6,4,17,0,9,15,12,0,8,14,16,13,0,3,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step176423 : Forces 17 181 19 [1,6,4,0,17,9,15,12,0,8,14,16,13,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step176424 : Forces 17 181 19 [1,6,4,18,17,9,15,12,0,8,14,16,13,0,3,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step176425 : Forces 17 181 19 [1,6,4,0,17,9,15,12,18,8,14,16,13,0,3,2] [] Required := by
  refine collision 7 9 10 12 30 ?_
  decide +kernel

theorem step176426 : Forces 17 181 19 [1,6,4,0,17,9,15,12,0,8,14,16,13,18,3,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step169422 : Forces 17 181 18 [1,6,4,0,17,9,15,12,0,8,14,16,13,0,3,2] [] Required := by
  refine splitGap ?_ step176423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169423 : Forces 17 181 18 [1,6,4,0,0,9,15,12,17,8,14,16,13,0,3,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step169424 : Forces 17 181 18 [1,6,4,0,0,9,15,12,0,8,14,16,13,17,3,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step147783 : Forces 17 181 17 [1,6,4,0,0,9,15,12,0,8,14,16,13,0,3,2] [] Required := by
  refine splitGap ?_ step169420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169421⟩, step169422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147784 : Forces 17 181 17 [1,6,4,0,0,9,15,12,0,8,14,0,13,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59525281a48841842082102),(1,p 0x18c6094a4294a)] ?_
  decide +kernel

theorem step116580 : Forces 17 181 16 [1,6,4,0,0,9,15,12,0,8,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step147779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147780⟩, step147781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147782⟩, True.intro⟩, True.intro⟩, step147783⟩, True.intro⟩, step147784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116581 : Forces 17 181 16 [1,6,4,0,0,9,0,12,15,8,14,0,13,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd426b16358a18c49524e62268c41852082902),(1,p 0x10a0e69b358b18c51320e61e58a41842082102),(1,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step116582 : Forces 17 181 16 [1,6,4,0,0,9,0,12,0,8,14,15,13,0,3,2] [] Required := by
  refine priced 9999 [(278,p 0x2141cd20e60e72cc96941524e62268c41862083102),(555,p 0x10a0e690730c96941524e62268c41852082902),(278,p 0x850734a94941120e61a48841842082102),(556,p 0x39ce12948739c294a)] ?_
  decide +kernel

theorem step116583 : Forces 17 181 16 [1,6,4,0,0,9,0,12,0,8,14,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step92103 : Forces 17 181 15 [1,6,4,0,0,9,0,12,0,8,14,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step116577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116578⟩, step116579⟩, True.intro⟩, step116580⟩, True.intro⟩, step116581⟩, True.intro⟩, True.intro⟩, step116582⟩, True.intro⟩, step116583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92104 : Forces 17 181 15 [1,6,4,0,0,9,0,12,0,8,0,14,13,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x85073483986cd5a8c96941524e62268c41852082902),(185,p 0x42839a64c5a8a92941120e61a48841842082102),(185,p 0x7b9c2d6b12948739c294a),(185,p 0x39ce16b58739c294a),(556,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step92105 : Forces 17 181 15 [1,6,4,0,0,9,0,12,0,8,0,0,13,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step72285 : Forces 17 181 14 [1,6,4,0,0,9,0,12,0,8,0,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step92098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92099⟩, step92100⟩, True.intro⟩, step92101⟩, True.intro⟩, step92102⟩, True.intro⟩, step92103⟩, step92104⟩, True.intro⟩, step92105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72286 : Forces 17 181 14 [1,6,4,0,0,9,0,12,0,8,0,0,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step54080 : Forces 17 181 13 [1,6,4,0,0,9,0,0,12,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x218616cd5a862d25d528e62268c41862083102),(416,p 0x218616cd5a862d25d524e61e68c41852082902),(834,p 0x10b6cae5ad444f1ce6162108),(416,p 0xdb25ad644739c294a),(417,p 0x6d92d6b2239ce)] ?_
  decide +kernel

theorem step72287 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,12,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51965728e62678c41862083102),(4,p 0x21861418b1ac5195d728e62278c41862083102),(12,p 0x21861398b1ac5195d524e62278c41852082902),(8,p 0x2185b318b18c51755320e61e58841842082102),(4,p 0x10b6c98c5954511ce61a2108),(2,p 0x10b663184d11ce7162108)] ?_
  decide +kernel

theorem step72288 : Forces 17 181 14 [1,6,4,13,0,9,0,0,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x10c30a0c590628db2b9673151ca40e51872883942),(129,p 0x10c30a0c58e628db2b9473111ca40e51862883142),(42,p 0x10c309cc58d628caea9273111ca40c51862883142),(428,p 0x10c309ac58d628caea92731118a40c51852882942),(256,p 0x430b66316318a2eaa241cc3c52902946),(43,p 0x85d6cc62c6314555448398314a),(299,p 0x10b66318551447398294a),(171,p 0xeb6631844739c294a)] ?_
  decide +kernel

theorem step72289 : Forces 17 181 14 [1,6,4,0,13,9,0,0,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x10c309ac58d628caea92730839468c41862083102),(1,p 0x42d98c61344739c2108),(4,p 0x1d6cc6309a239ce)] ?_
  decide +kernel

theorem step92106 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,12,0,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e29062678c41862083102),(4,p 0x10c30a0c58d628cae5a0e29062278c41862083102),(12,p 0x10c309cc58d628cae520e25062278c41852082902),(8,p 0x10c2d98c58c628baa4a0e21061e58841842082102),(4,p 0x42db2631655121071a2108),(2,p 0x42d98c6132108162108)] ?_
  decide +kernel

theorem step92107 : Forces 17 181 15 [1,6,4,14,0,9,13,0,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x86185062c83146d92d071683151ca40e51872883942),(129,p 0x86185062c73146d92d071483111ca40e51862883142),(42,p 0x86184e62c6b1465729071283111ca40c51862883142),(428,p 0x86184d62c6b14657290712831118a40c51852882942),(256,p 0x2185b318b18c51754841c420c3c52902946),(43,p 0x42eb66316318a2aa908388418314a),(299,p 0x42d98c61544841c294a),(171,p 0x3ad98c608420294a)] ?_
  decide +kernel

theorem step92108 : Forces 17 181 15 [1,6,4,0,14,9,13,0,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 10004 [(167,p 0x86185062c83146d9310716830a41489041872083902),(166,p 0x86185062c6b146d92d0714830941478e41872083902),(84,p 0x86184d62c6b146572d0714830841478e41862083102),(1583,p 0x42db263165512107122106),(333,p 0x1b318c264210)] ?_
  decide +kernel

theorem step116584 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,12,0,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step116585 : Forces 17 181 16 [1,6,4,15,0,9,13,14,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x430c28316418a3662502d271693151ca40e51872883942),(129,p 0x430c28316398a3662502d271493111ca40e51862883142),(42,p 0x430c27316358a325a5029271293111ca40c51862883142),(428,p 0x430c26b16358a325a50292712931118a40c51852882942),(256,p 0x430b66316318a2e52503c52902946),(43,p 0x85d6cc62c631454a4a0314a),(299,p 0x42d98c60a4a4294a),(171,p 0x1d6cc630294a)] ?_
  decide +kernel

theorem step116586 : Forces 17 181 16 [1,6,4,0,15,9,13,14,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x21861358b1ac5192d2814938a49878c41862083102),(715,p 0x42d98c6094a42108),(1428,p 0x1d6cc6304a52)] ?_
  decide +kernel

theorem step116587 : Forces 17 181 16 [1,6,4,0,0,9,13,14,15,8,12,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x86184d62c6b1431892278c41862083102),(1905,p 0x85b64c62c6922106)] ?_
  decide +kernel

theorem step116588 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,12,15,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step147785 : Forces 17 181 17 [1,6,4,0,0,9,13,14,0,8,12,0,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step147786 : Forces 17 181 17 [1,6,4,16,0,9,13,14,0,8,12,0,15,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step169425 : Forces 17 181 18 [1,6,4,0,16,9,13,14,0,8,12,0,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step169426 : Forces 17 181 18 [1,6,4,17,16,9,13,14,0,8,12,0,15,0,3,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step169427 : Forces 17 181 18 [1,6,4,0,16,9,13,14,17,8,12,0,15,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step169428 : Forces 17 181 18 [1,6,4,0,16,9,13,14,0,8,12,17,15,0,3,2] [] Required := by
  refine collision 4 8 9 13 52 ?_
  decide +kernel

theorem step169429 : Forces 17 181 18 [1,6,4,0,16,9,13,14,0,8,12,0,15,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step147787 : Forces 17 181 17 [1,6,4,0,16,9,13,14,0,8,12,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step169425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169427⟩, True.intro⟩, True.intro⟩, step169428⟩, True.intro⟩, step169429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147788 : Forces 17 181 17 [1,6,4,0,0,9,13,14,16,8,12,0,15,0,3,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step147789 : Forces 17 181 17 [1,6,4,0,0,9,13,14,0,8,12,16,15,0,3,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step147790 : Forces 17 181 17 [1,6,4,0,0,9,13,14,0,8,12,0,15,16,3,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step116589 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,12,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step147785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147786⟩, step147787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147788⟩, True.intro⟩, True.intro⟩, step147789⟩, True.intro⟩, step147790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116590 : Forces 17 181 16 [1,6,4,0,0,9,13,14,0,8,12,0,0,15,3,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step92109 : Forces 17 181 15 [1,6,4,0,0,9,13,14,0,8,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step116584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116585⟩, step116586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116587⟩, True.intro⟩, True.intro⟩, step116588⟩, step116589⟩, step116590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92110 : Forces 17 181 15 [1,6,4,0,0,9,13,0,14,8,12,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step92111 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,12,14,0,0,3,2] [] Required := by
  refine priced 10003 [(290,p 0x86141ac20d5906a8db25a0e2d062688e41872083902),(145,p 0x86141ac1ad58d6a8cae520e29062278c41862083102),(145,p 0x10b66b5855321071a48841842082102),(1304,p 0x42d9ad61544841c6922106),(725,p 0x35ad264210)] ?_
  decide +kernel

theorem step116591 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,12,0,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step116592 : Forces 17 181 16 [1,6,4,15,0,9,13,0,0,8,12,0,14,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a85062c6b146572d071483111ca40c51862883142),(666,p 0x10738c98c59544841c314a)] ?_
  decide +kernel

theorem step116593 : Forces 17 181 16 [1,6,4,0,15,9,13,0,0,8,12,0,14,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x42839a85062c83146d92d0716830a41488e41872083902),(513,p 0x41ce18c6152108122106),(256,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step147791 : Forces 17 181 17 [1,6,4,0,0,9,13,15,0,8,12,0,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step147792 : Forces 17 181 17 [1,6,4,16,0,9,13,15,0,8,12,0,14,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step169430 : Forces 17 181 18 [1,6,4,0,16,9,13,15,0,8,12,0,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step169431 : Forces 17 181 18 [1,6,4,17,16,9,13,15,0,8,12,0,14,0,3,2] [] Required := by
  refine collision 0 4 6 8 28 ?_
  decide +kernel

theorem step169432 : Forces 17 181 18 [1,6,4,0,16,9,13,15,17,8,12,0,14,0,3,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step169433 : Forces 17 181 18 [1,6,4,0,16,9,13,15,0,8,12,17,14,0,3,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step169434 : Forces 17 181 18 [1,6,4,0,16,9,13,15,0,8,12,0,14,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step147793 : Forces 17 181 17 [1,6,4,0,16,9,13,15,0,8,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step169430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169432⟩, True.intro⟩, True.intro⟩, step169433⟩, True.intro⟩, step169434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147794 : Forces 17 181 17 [1,6,4,0,0,9,13,15,16,8,12,0,14,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x2141cd366b16318a1e58a41842082102),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step147795 : Forces 17 181 17 [1,6,4,0,0,9,13,15,0,8,12,16,14,0,3,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step147796 : Forces 17 181 17 [1,6,4,0,0,9,13,15,0,8,12,0,14,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59525281a48841842082102),(1,p 0x18c6094a4294a)] ?_
  decide +kernel

theorem step116594 : Forces 17 181 16 [1,6,4,0,0,9,13,15,0,8,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step147791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147792⟩, step147793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147794⟩, True.intro⟩, True.intro⟩, step147795⟩, True.intro⟩, step147796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116595 : Forces 17 181 16 [1,6,4,0,0,9,13,0,15,8,12,0,14,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x42839a85062c7b143589325a0e2d062678e41872083902),(689,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(345,p 0x1073863182108162108),(345,p 0x18c608420294a)] ?_
  decide +kernel

theorem step116596 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,12,15,14,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x42839a41cc20e590728db25a0e2d062678e41872083902),(1,p 0x850734baa420e21061e58841842082102)] ?_
  decide +kernel

theorem step116597 : Forces 17 181 16 [1,6,4,0,0,9,13,0,0,8,12,0,14,15,3,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step92112 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step116591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116592⟩, step116593⟩, True.intro⟩, True.intro⟩, step116594⟩, step116595⟩, True.intro⟩, True.intro⟩, step116596⟩, True.intro⟩, step116597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92113 : Forces 17 181 15 [1,6,4,0,0,9,13,0,0,8,12,0,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6132108162108)] ?_
  decide +kernel

theorem step72290 : Forces 17 181 14 [1,6,4,0,0,9,13,0,0,8,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step92106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92107⟩, step92108⟩, True.intro⟩, True.intro⟩, step92109⟩, step92110⟩, True.intro⟩, True.intro⟩, step92111⟩, step92112⟩, step92113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92114 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,12,0,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step92115 : Forces 17 181 15 [1,6,4,14,0,9,0,13,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x8616cd62c63145cb4a0990730f18a40c51852882942),(2000,p 0x85b64c62c5252447398314a)] ?_
  decide +kernel

theorem step92116 : Forces 17 181 15 [1,6,4,0,14,9,0,13,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x86184d62c6b1464b4a0a92730839468c41862083102),(1,p 0x85b318c12948739c2108),(4,p 0x3ad98c6094a439ce)] ?_
  decide +kernel

theorem step116598 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,12,0,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step116599 : Forces 17 181 16 [1,6,4,15,0,9,14,13,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x430c28316418a3662502d271693151ca40e51872883942),(129,p 0x430c28316398a3662502d271493111ca40e51862883142),(42,p 0x430c27316358a325a5029271293111ca40c51862883142),(428,p 0x430c26b16358a325a50292712931118a40c51852882942),(256,p 0x430b66316318a2e52503c52902946),(43,p 0x85d6cc62c631454a4a0314a),(299,p 0x42d98c60a4a4294a),(171,p 0x1d6cc630294a)] ?_
  decide +kernel

theorem step116600 : Forces 17 181 16 [1,6,4,0,15,9,14,13,0,8,12,0,0,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x430c28316418a3662502d2716930a49489041872083902),(257,p 0x21861358b1ac5192d2814938a49878c41862083102),(1025,p 0x42db263162929122106),(770,p 0x1d6cc6304a52)] ?_
  decide +kernel

theorem step116601 : Forces 17 181 16 [1,6,4,0,0,9,14,13,15,8,12,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step116602 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,12,15,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step147797 : Forces 17 181 17 [1,6,4,0,0,9,14,13,0,8,12,0,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step147798 : Forces 17 181 17 [1,6,4,16,0,9,14,13,0,8,12,0,15,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step169435 : Forces 17 181 18 [1,6,4,0,16,9,14,13,0,8,12,0,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step169436 : Forces 17 181 18 [1,6,4,17,16,9,14,13,0,8,12,0,15,0,3,2] [] Required := by
  refine collision 1 4 6 8 27 ?_
  decide +kernel

theorem step169437 : Forces 17 181 18 [1,6,4,0,16,9,14,13,17,8,12,0,15,0,3,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step169438 : Forces 17 181 18 [1,6,4,0,16,9,14,13,0,8,12,17,15,0,3,2] [] Required := by
  refine collision 4 8 9 13 52 ?_
  decide +kernel

theorem step169439 : Forces 17 181 18 [1,6,4,0,16,9,14,13,0,8,12,0,15,17,3,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step147799 : Forces 17 181 17 [1,6,4,0,16,9,14,13,0,8,12,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step169435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169437⟩, True.intro⟩, True.intro⟩, step169438⟩, True.intro⟩, step169439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147800 : Forces 17 181 17 [1,6,4,0,0,9,14,13,16,8,12,0,15,0,3,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step147801 : Forces 17 181 17 [1,6,4,0,0,9,14,13,0,8,12,16,15,0,3,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step147802 : Forces 17 181 17 [1,6,4,0,0,9,14,13,0,8,12,0,15,16,3,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step116603 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,12,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step147797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147798⟩, step147799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147800⟩, True.intro⟩, True.intro⟩, step147801⟩, True.intro⟩, step147802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116604 : Forces 17 181 16 [1,6,4,0,0,9,14,13,0,8,12,0,0,15,3,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step92117 : Forces 17 181 15 [1,6,4,0,0,9,14,13,0,8,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step116598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116599⟩, step116600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116601⟩, True.intro⟩, True.intro⟩, step116602⟩, step116603⟩, step116604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92118 : Forces 17 181 15 [1,6,4,0,0,9,0,13,14,8,12,0,0,0,3,2] [] Required := by
  refine priced 10001 [(811,p 0x430c26b16358a18c49524e62268c41852082902),(270,p 0x2185b318b18c51320e61e58841842082102),(270,p 0x42db263164473986922106),(271,p 0x3ad98c60739c294a)] ?_
  decide +kernel

theorem step116605 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,12,14,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step116606 : Forces 17 181 16 [1,6,4,15,0,9,0,13,0,8,12,14,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step116607 : Forces 17 181 16 [1,6,4,0,15,9,0,13,0,8,12,14,0,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x430a0d60d6ac6b5464b4a0a92730839468c41862083102),(1,p 0x2135ad12948739c2108),(4,p 0xe9ad6894a439ce)] ?_
  decide +kernel

theorem step147803 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,12,14,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step147804 : Forces 17 181 17 [1,6,4,16,0,9,15,13,0,8,12,14,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step147805 : Forces 17 181 17 [1,6,4,0,16,9,15,13,0,8,12,14,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0x10c2835835ab1ad5192d2814938949868c41862083102),(715,p 0x426b5a2929122106),(1428,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step147806 : Forces 17 181 17 [1,6,4,0,0,9,15,13,16,8,12,14,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step169440 : Forces 17 181 18 [1,6,4,0,0,9,15,13,0,8,12,14,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step169441 : Forces 17 181 18 [1,6,4,17,0,9,15,13,0,8,12,14,16,0,3,2] [] Required := by
  refine collision 0 4 6 8 28 ?_
  decide +kernel

theorem step169442 : Forces 17 181 18 [1,6,4,0,17,9,15,13,0,8,12,14,16,0,3,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step169443 : Forces 17 181 18 [1,6,4,0,0,9,15,13,17,8,12,14,16,0,3,2] [] Required := by
  refine collision 7 9 11 13 30 ?_
  decide +kernel

theorem step169444 : Forces 17 181 18 [1,6,4,0,0,9,15,13,0,8,12,14,16,17,3,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step147807 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,12,14,16,0,3,2] [] Required := by
  refine splitGap ?_ step169440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169441⟩, step169442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147808 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,12,14,0,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xe9ad61525281a48841842082102),(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step116608 : Forces 17 181 16 [1,6,4,0,0,9,15,13,0,8,12,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step147803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147804⟩, step147805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147807⟩, step147808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116609 : Forces 17 181 16 [1,6,4,0,0,9,0,13,15,8,12,14,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x218506b0835635aa1ad49728e62278c41862083102),(666,p 0x426b5a4473986922106)] ?_
  decide +kernel

theorem step116610 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,12,14,15,0,3,2] [] Required := by
  refine priced 9998 [(256,p 0x42839a41cc20e590728d98941728e62678e41862083102),(257,p 0x42839a41cc20e58e728d98941728e62278e41862083102),(128,p 0x2141cd20e60e72cc96941524e62268c41862083102),(256,p 0x850734b94941120e61e58841842082102)] ?_
  decide +kernel

theorem step116611 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,12,14,0,15,3,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step92119 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,12,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step116605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116606⟩, step116607⟩, True.intro⟩, step116608⟩, True.intro⟩, step116609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116610⟩, step116611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116612 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,12,0,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step116613 : Forces 17 181 16 [1,6,4,15,0,9,0,13,0,8,12,0,14,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a85062c6b1464b4a0b9473111ca40c51862883142),(666,p 0x839c64c62c5252447398314a)] ?_
  decide +kernel

theorem step116614 : Forces 17 181 16 [1,6,4,0,15,9,0,13,0,8,12,0,14,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x42839a84e62c6b1464b4a0a92730839468c41862083102),(555,p 0x42839a6cd62c63145ca4a0990730739458a41842082102),(1111,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step147809 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,12,0,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step147810 : Forces 17 181 17 [1,6,4,16,0,9,15,13,0,8,12,0,14,0,3,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step147811 : Forces 17 181 17 [1,6,4,0,16,9,15,13,0,8,12,0,14,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x10a0e6a1358b1ac5192d2814938949868c41862083102),(555,p 0x42839a6cd62c63145ca4a058a41842082102),(1667,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step147812 : Forces 17 181 17 [1,6,4,0,0,9,15,13,16,8,12,0,14,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step147813 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,12,16,14,0,3,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step147814 : Forces 17 181 17 [1,6,4,0,0,9,15,13,0,8,12,0,14,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59525281a48841842082102),(1,p 0x18c6094a4294a)] ?_
  decide +kernel

theorem step116615 : Forces 17 181 16 [1,6,4,0,0,9,15,13,0,8,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step147809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147810⟩, step147811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147812⟩, True.intro⟩, True.intro⟩, step147813⟩, True.intro⟩, step147814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116616 : Forces 17 181 16 [1,6,4,0,0,9,0,13,15,8,12,0,14,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd426b16358a18c49524e62268c41852082902),(1,p 0x10a0e69b358b18c51320e61e58a41842082102),(1,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step116617 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,12,15,14,0,3,2] [] Required := by
  refine priced 9998 [(256,p 0x42839a41cc20e590728d98941728e62678e41862083102),(257,p 0x42839a41cc20e58e728d98941728e62278e41862083102),(128,p 0x2141cd20e60e72cc96941524e62268c41862083102),(256,p 0x850734b94941120e61e58841842082102)] ?_
  decide +kernel

theorem step116618 : Forces 17 181 16 [1,6,4,0,0,9,0,13,0,8,12,0,14,15,3,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step92120 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step116612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116613⟩, step116614⟩, True.intro⟩, step116615⟩, True.intro⟩, step116616⟩, True.intro⟩, True.intro⟩, step116617⟩, True.intro⟩, step116618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92121 : Forces 17 181 15 [1,6,4,0,0,9,0,13,0,8,12,0,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step72291 : Forces 17 181 14 [1,6,4,0,0,9,0,13,0,8,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step92114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92115⟩, step92116⟩, True.intro⟩, step92117⟩, True.intro⟩, step92118⟩, True.intro⟩, True.intro⟩, step92119⟩, step92120⟩, step92121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92122 : Forces 17 181 15 [1,6,4,0,0,9,0,0,13,8,12,0,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631265728e62678c41862083102),(4,p 0x10c30a0c58d62863125d728e62278c41862083102),(12,p 0x10c309cc58d62863125d524e62278c41852082902),(8,p 0x8616cc62c631455320e61e58841842082102),(4,p 0x42db263164511ce61a2108),(2,p 0x42d98c6111ce7162108)] ?_
  decide +kernel

theorem step92123 : Forces 17 181 15 [1,6,4,14,0,9,0,0,13,8,12,0,0,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x86185062c8314358932b9673151ca40e51872883942),(129,p 0x86185062c7314358932b9473111ca40e51862883142),(42,p 0x86184e62c6b1431892ea9273111ca40c51862883142),(428,p 0x86184d62c6b1431892ea92731118a40c51852882942),(256,p 0x10c2d98c58c628aa241cc3c52902946),(43,p 0x2175b318b18c515448398314a),(299,p 0x42d98c611447398294a),(171,p 0xeb6631844739c294a)] ?_
  decide +kernel

theorem step92124 : Forces 17 181 15 [1,6,4,0,14,9,0,0,13,8,12,0,0,0,3,2] [] Required := by
  refine priced 10001 [(263,p 0x86185062c6b14358932b94730939478e41862083102),(395,p 0x86184e62c6b1431892ea92730839468c41862083102),(395,p 0x42db263164cf1ce6122106),(394,p 0x10b6631844f1ce6122106),(527,p 0x75b318c2239ce),(658,p 0x35ad2239ce)] ?_
  decide +kernel

theorem step92125 : Forces 17 181 15 [1,6,4,0,0,9,14,0,13,8,12,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x86185062c6b143589325a0e29062678e41862083102),(476,p 0x430b66b16318a2a4a0e21061e58a41842082102),(477,p 0x10b663182108162108)] ?_
  decide +kernel

theorem step92126 : Forces 17 181 15 [1,6,4,0,0,9,0,14,13,8,12,0,0,0,3,2] [] Required := by
  refine priced 10001 [(811,p 0x430c26b16358a18c49524e62268c41852082902),(270,p 0x2185b318b18c51320e61e58841842082102),(270,p 0x42db263164473986922106),(271,p 0x3ad98c60739c294a)] ?_
  decide +kernel

theorem step92127 : Forces 17 181 15 [1,6,4,0,0,9,0,0,13,8,12,14,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x86141ac20d58d6a86b5265728e62278e41862083102),(666,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step116619 : Forces 17 181 16 [1,6,4,0,0,9,0,0,13,8,12,0,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631265728e62678c41862083102),(4,p 0x8507350a0c58d62863125d728e62278c41862083102),(12,p 0x85073509cc58d62863125d524e62278c41852082902),(8,p 0x42839a6cc62c631455320e61e58841842082102),(4,p 0x41ce3263164511ce61a2108),(2,p 0x41ce18c6111ce7162108)] ?_
  decide +kernel

theorem step116620 : Forces 17 181 16 [1,6,4,15,0,9,0,0,13,8,12,0,14,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x42839a85062c8314358932b9673151ca40e51872883942),(129,p 0x42839a85062c7314358932b9473111ca40e51862883142),(42,p 0x42839a84e62c6b1431892ea9273111ca40c51862883142),(428,p 0x42839a84d62c6b1431892ea92731118a40c51852882942),(256,p 0x850734d98c58c628aa241cc3c52902946),(43,p 0x109ce69b318b18c515448398314a),(299,p 0x41ce18c611447398294a),(171,p 0xe738631844739c294a)] ?_
  decide +kernel

theorem step116621 : Forces 17 181 16 [1,6,4,0,15,9,0,0,13,8,12,0,14,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x42839a84d62c6b1431892ea92730839468c41862083102),(1111,p 0x10738631844739c2108),(1481,p 0x2239ce)] ?_
  decide +kernel

theorem step116622 : Forces 17 181 16 [1,6,4,0,0,9,15,0,13,8,12,0,14,0,3,2] [] Required := by
  refine priced 10003 [(351,p 0x42839a85062c6b143589325a0e29062278e41862083102),(702,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(351,p 0x41ce18c6084206922106),(175,p 0x1073863182108162108),(702,p 0x18c608420294a)] ?_
  decide +kernel

theorem step116623 : Forces 17 181 16 [1,6,4,0,0,9,0,15,13,8,12,0,14,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd426b16358a18c49524e62268c41852082902),(1,p 0x10a0e69b358b18c51320e61e58a41842082102),(1,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step116624 : Forces 17 181 16 [1,6,4,0,0,9,0,0,13,8,12,15,14,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0x10a0e690730839665728e62678c41862083102),(445,p 0x10a0e69073083965d728e62278c41862083102),(222,p 0x42839a55320e61e58841842082102),(222,p 0x20e7111ce7162108)] ?_
  decide +kernel

theorem step116625 : Forces 17 181 16 [1,6,4,0,0,9,0,0,13,8,12,0,14,15,3,2] [] Required := by
  refine collision 9 11 13 16 20 ?_
  decide +kernel

theorem step92128 : Forces 17 181 15 [1,6,4,0,0,9,0,0,13,8,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step116619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116620⟩, step116621⟩, True.intro⟩, step116622⟩, step116623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116624⟩, True.intro⟩, step116625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92129 : Forces 17 181 15 [1,6,4,0,0,9,0,0,13,8,12,0,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6111ce7162108)] ?_
  decide +kernel

theorem step72292 : Forces 17 181 14 [1,6,4,0,0,9,0,0,13,8,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step92122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92123⟩, step92124⟩, True.intro⟩, step92125⟩, step92126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92127⟩, step92128⟩, step92129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72293 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,12,13,0,0,3,2] [] Required := by
  refine priced 9999 [(294,p 0x10c2835841ab1cd51b65728e62278e41862083102),(294,p 0x10c2835841ab1ad51b65728e62278e41862083102),(588,p 0x10b66b585514473986922106),(295,p 0x426b5a5513c73986922106)] ?_
  decide +kernel

theorem step72294 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,12,0,13,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x10a0e69b358b18c51755120e61e58a41842082102),(1666,p 0x18c61344739c294a)] ?_
  decide +kernel

theorem step72295 : Forces 17 181 14 [1,6,4,0,0,9,0,0,0,8,12,0,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x3663184d11ce7162108)] ?_
  decide +kernel

theorem step54081 : Forces 17 181 13 [1,6,4,0,0,9,0,0,0,8,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72288⟩, step72289⟩, True.intro⟩, step72290⟩, step72291⟩, step72292⟩, True.intro⟩, True.intro⟩, step72293⟩, step72294⟩, step72295⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
