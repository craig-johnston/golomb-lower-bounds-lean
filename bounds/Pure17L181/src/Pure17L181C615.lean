import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82041 : Forces 17 181 15 [1,3,8,0,0,0,9,0,0,6,13,0,10,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51964b41caa678c41862083102),(4,p 0x10a0e6a1418b1ac5195cb41caa278c41862083102),(12,p 0x10a0e6a1398b1ac5195ca41c9a278c41852082902),(8,p 0x10a0e69b318b18c51754941c89e58841842082102),(4,p 0x10738c98c59544841c79a2108),(2,p 0x1073863184c84206962108)] ?_
  decide +kernel

theorem step82042 : Forces 17 181 15 [1,3,8,14,0,0,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine priced 10000 [(61,p 0x85073509ac58d628cae520e44f18a40a51852882942),(666,p 0x850734e9ac58d628cae520e44f18a40a51852882942),(61,p 0x850734e9ac58d628baa4a0e44f18a40a51852882942),(303,p 0x850734d9ac58c628baa4a0e44f18a40a51852882942),(424,p 0x10a0e69b358b18c5154c841c89a2948)] ?_
  decide +kernel

theorem step82043 : Forces 17 181 15 [1,3,8,0,14,0,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine priced 10000 [(541,p 0x85073509ac58d628cae520e44831468a41852082902),(270,p 0x850734e9ac58d628baa520e44731468a41852082902),(540,p 0x850734d9ac58c628baa4a0e44731458841842082102)] ?_
  decide +kernel

theorem step102599 : Forces 17 181 16 [1,3,8,0,0,14,9,0,0,6,13,0,10,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step102600 : Forces 17 181 16 [1,3,8,15,0,14,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129633 : Forces 17 181 17 [1,3,8,0,15,14,9,0,0,6,13,0,10,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d0714830941478c41862083102),(4,p 0x42839a85062c6b146572d0714830841478c41862083102),(12,p 0x42839a84e62c6b14657290712830841478c41852082902),(8,p 0x2141cd366316318a2ea92838841858841842082102),(4,p 0x10738c98c59544841c2108),(2,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step129634 : Forces 17 181 17 [1,3,8,16,15,14,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a32c96838a4184a0a),(4,p 0x2141cd428316358a32b96838a418420a),(12,p 0x2141cd427316358a32b948389418420a),(8,p 0x10a0e69b318b18c51754941c420c),(4,p 0x839c64c62caa2420e),(2,p 0x839c318c264210)] ?_
  decide +kernel

theorem step156230 : Forces 17 181 18 [1,3,8,0,15,14,9,16,0,6,13,0,10,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156231 : Forces 17 181 18 [1,3,8,17,15,14,9,16,0,6,13,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156232 : Forces 17 181 18 [1,3,8,0,15,14,9,16,17,6,13,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156233 : Forces 17 181 18 [1,3,8,0,15,14,9,16,0,6,13,17,10,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10a0e690730839641ca3662502d2714930949488e41872083902),(741,p 0x850734b94940949c58841842082102)] ?_
  decide +kernel

theorem step156234 : Forces 17 181 18 [1,3,8,0,15,14,9,16,0,6,13,0,10,17,5,2] [] Required := by
  refine priced 5 [(1,p 0x6cd62c63145ca4a058841842082102)] ?_
  decide +kernel

theorem step129635 : Forces 17 181 17 [1,3,8,0,15,14,9,16,0,6,13,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step156230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156232⟩, True.intro⟩, True.intro⟩, step156233⟩, True.intro⟩, step156234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129636 : Forces 17 181 17 [1,3,8,0,15,14,9,0,16,6,13,0,10,0,5,2] [] Required := by
  refine priced 9997 [(97,p 0x2141cd428316418a1ac4992d0716830a41488e41872083902),(194,p 0x2141cd428316418a1ac4992d0714830941478e41872083902),(874,p 0x850734d9ac58c628a92838841858a41842082102),(388,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step129637 : Forces 17 181 17 [1,3,8,0,15,14,9,0,0,6,13,16,10,0,5,2] [] Required := by
  refine collision 4 6 10 12 29 ?_
  decide +kernel

theorem step129638 : Forces 17 181 17 [1,3,8,0,15,14,9,0,0,6,13,0,10,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102601 : Forces 17 181 16 [1,3,8,0,15,14,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step129633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129635⟩, step129636⟩, True.intro⟩, True.intro⟩, step129637⟩, True.intro⟩, step129638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102602 : Forces 17 181 16 [1,3,8,0,0,14,9,15,0,6,13,0,10,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x42839a85062c83146cc4a05a4e29262688e41872083902),(1,p 0x2141cd3a6b16358a2e525029271e58a41852082902),(3,p 0x2141cd366b16318a2e525025271e58841842082102)] ?_
  decide +kernel

theorem step102603 : Forces 17 181 16 [1,3,8,0,0,14,9,0,15,6,13,0,10,0,5,2] [] Required := by
  refine priced 10000 [(227,p 0x42839a85062c83143589325a0e29062678e41872083902),(114,p 0x42839a84e62c6b1435892e5a0e29062278c41862083102),(341,p 0x2141cd366b16318a2a4a0e21061e58a41842082102),(568,p 0x2141cd366b16318a2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step102604 : Forces 17 181 16 [1,3,8,0,0,14,9,0,0,6,13,15,10,0,5,2] [] Required := by
  refine priced 10003 [(159,p 0x42839a41cc20e590728db2620e2d062a88e41872083902),(238,p 0x42839a41cc20e590728db25a0e2d062688e41872083902),(635,p 0x850734baa420e21061e58841842082102),(79,p 0x839c55121071a2108)] ?_
  decide +kernel

theorem step102605 : Forces 17 181 16 [1,3,8,0,0,14,9,0,0,6,13,0,10,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6132108162108)] ?_
  decide +kernel

theorem step82044 : Forces 17 181 15 [1,3,8,0,0,14,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102600⟩, step102601⟩, True.intro⟩, True.intro⟩, step102602⟩, step102603⟩, True.intro⟩, True.intro⟩, step102604⟩, True.intro⟩, step102605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82045 : Forces 17 181 15 [1,3,8,0,0,0,9,14,0,6,13,0,10,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x85073509cc58d628c96940a49c9a268a41852082902),(263,p 0x85073509ac58d628c96940a49c8a268a41852082902),(263,p 0x850734e9ac58d628b94940a49c89e58a41852082902),(527,p 0x850734d9ac58c628b94940949c89e58a41842082102),(789,p 0x1a294a)] ?_
  decide +kernel

theorem step82046 : Forces 17 181 15 [1,3,8,0,0,0,9,0,14,6,13,0,10,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x85073509ac58d62863125ca41c89e68a41852082902),(334,p 0x850734e9ac58d62863125ca41c89e68a41852082902),(666,p 0x42839a6cd62c631454941c89e58a41842082102),(667,p 0xe738631821081a294a),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step82047 : Forces 17 181 15 [1,3,8,0,0,0,9,0,0,6,13,14,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e6195ca41c8a268a41852082902)] ?_
  decide +kernel

theorem step82048 : Forces 17 181 15 [1,3,8,0,0,0,9,0,0,6,13,0,10,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step65629 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,13,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step82041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82042⟩, step82043⟩, step82044⟩, True.intro⟩, step82045⟩, step82046⟩, True.intro⟩, True.intro⟩, step82047⟩, True.intro⟩, step82048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65630 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,0,13,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab5195ca41c8a268a41852082902)] ?_
  decide +kernel

theorem step65631 : Forces 17 181 14 [1,3,8,0,0,0,9,0,0,6,0,0,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64c84206962108)] ?_
  decide +kernel

theorem step9842 : Forces 17 181 11 [1,3,8,0,0,0,9,0,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad64c84206962108)] ?_
  decide +kernel

theorem step9843 : Forces 17 181 11 [1,3,8,0,0,0,0,9,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c309ab51931282eaa678c41862083102),(4,p 0x430c309ab5192d282eaa278c41862083102),(12,p 0x430c2e9ab5192d282a9a278c41852082902),(8,p 0x430b6c98b51729282689e58841842082102),(4,p 0x10b6cb25ad429292279a2108),(2,p 0x42db25ad625291e6962108)] ?_
  decide +kernel

theorem step9844 : Forces 17 181 11 [1,3,8,10,0,0,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x218618505a8d9894175d51ca40e51872883942),(129,p 0x2186184e5a8d9894175511ca40e51862883142),(42,p 0x2186174d5a8c9694154d11ca40c51862883142),(428,p 0x218616cd5a8c9694154d118a40c51852882942),(256,p 0x8616d9316a2e52504513c52902946),(43,p 0x10badb262d454a4a08a2314a),(299,p 0x42db2b96b50a4a489e294a),(171,p 0x1d6cc63079a294a)] ?_
  decide +kernel

theorem step9845 : Forces 17 181 11 [1,3,8,0,10,0,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(213,p 0x218616cd5a8c9694154c831468c41862083102),(354,p 0x218616cd5a8c96941544831468c41852082902),(426,p 0x2185d6cc5a8b96941544831468a41852082902),(71,p 0x85b6572d6a1294913463142108),(71,p 0xeb6cae5ad425291e318c),(1135,p 0x3adb25ad625291e318c),(70,p 0x1d6d92d6b1e318c),(426,p 0x1ce7192d6b1e318c)] ?_
  decide +kernel

theorem step65632 : Forces 17 181 14 [1,3,8,0,0,10,0,9,0,6,0,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2186184d5a8c98941728e62678c41862083102),(4,p 0x2186184d5a8c96941728e62278c41862083102),(12,p 0x2186174d5a8c96941524e62278c41852082902),(8,p 0x2185b64c5a8b94941320e61e58841842082102),(4,p 0x85b6592d6a1494911ce61a2108),(2,p 0x85b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step65633 : Forces 17 181 14 [1,3,8,13,0,10,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(122,p 0x10c30ba6ad464c4a0a9473111ca40c51862883142),(366,p 0x10c30b66ad464c4a0a9473111ca40c51862883142),(122,p 0x10c30b66ad464b4a0a92731118a40c51862883142),(731,p 0x2185b64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step65634 : Forces 17 181 14 [1,3,8,0,13,10,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(833,p 0x10c30b66ad464b4a0a94730839468c41862083102),(417,p 0x42db2b96b5094a439ce),(417,p 0xeb6c96b5894a439ce),(833,p 0x75b64b5ac39ce)] ?_
  decide +kernel

theorem step82049 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,6,0,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30c26ad464c4a05a4e29262678c41862083102),(4,p 0x10c30c26ad464b4a05a4e29262278c41862083102),(12,p 0x10c30ba6ad464b4a0524e25262278c41852082902),(8,p 0x8616d9316a2e525025271e58841842082102),(4,p 0x10b6cb25ad429291a2108),(2,p 0x42db25ad62529162108)] ?_
  decide +kernel

theorem step82050 : Forces 17 181 15 [1,3,8,14,0,10,13,9,0,6,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step82051 : Forces 17 181 15 [1,3,8,0,14,10,13,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(42,p 0x861861416a366a50312716930a49489041882084102),(125,p 0x86185d356a3262502d2714930949478c41862083102),(541,p 0x430c2e9ab5192d2814938a49878c41862083102),(500,p 0x10b6cae5ad45494a02108),(1209,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step82052 : Forces 17 181 15 [1,3,8,0,0,10,13,9,14,6,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step102606 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,14,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step102607 : Forces 17 181 16 [1,3,8,15,0,10,13,9,0,6,14,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step102608 : Forces 17 181 16 [1,3,8,0,15,10,13,9,0,6,14,0,0,0,5,2] [] Required := by
  refine priced 10004 [(87,p 0x430c28316418a366a50312716930a49489041872083902),(609,p 0x21861358b1ac5192d2816938a49878c41862083102),(521,p 0x42d98c60a4a42108),(1653,p 0xeb66318)] ?_
  decide +kernel

theorem step102609 : Forces 17 181 16 [1,3,8,0,0,10,13,9,15,6,14,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x10c30a0c5906286b1231882a78e41872083902),(129,p 0x10c30a0c58e6286b1231882278e41862083102),(42,p 0x86184e62c6b1431892278c41862083102),(428,p 0x86184d62c6b1431892268c41852082902),(256,p 0x430b66316318a1e58a41842082102),(43,p 0x42eb66316318a1a48841842082102),(299,p 0x85b318c162108),(171,p 0x1d6cc630294a)] ?_
  decide +kernel

theorem step129639 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,14,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129640 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,6,14,15,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x218506b06b5635aa325a502d271493111ca40c51862883142),(416,p 0x42d9ad61529281a2948),(1667,p 0x109ad68a4a4314a)] ?_
  decide +kernel

theorem step129641 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,6,14,15,0,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x218506b0835641aa366250312716930a49489041872083902),(238,p 0x10c2835835ab1ad5192d2814938a49878c41862083102),(476,p 0x109ad68a4a42108),(1072,p 0x3a6b5a)] ?_
  decide +kernel

theorem step129642 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,6,14,15,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step156235 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,14,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156236 : Forces 17 181 18 [1,3,8,17,0,10,13,9,0,6,14,15,16,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step172238 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,14,15,16,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172239 : Forces 17 181 19 [1,3,8,18,17,10,13,9,0,6,14,15,16,0,5,2] [] Required := by
  refine collision 3 6 10 13 45 ?_
  decide +kernel

theorem step172240 : Forces 17 181 19 [1,3,8,0,17,10,13,9,18,6,14,15,16,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step172241 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,14,15,16,18,5,2] [] Required := by
  refine collision 5 7 13 15 23 ?_
  decide +kernel

theorem step156237 : Forces 17 181 18 [1,3,8,0,17,10,13,9,0,6,14,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step172238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156238 : Forces 17 181 18 [1,3,8,0,0,10,13,9,17,6,14,15,16,0,5,2] [] Required := by
  refine collision 6 10 10 13 45 ?_
  decide +kernel

theorem step156239 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,14,15,16,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129643 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,14,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step156235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156236⟩, step156237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129644 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,14,15,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102610 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,14,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step129639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129640⟩, step129641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129643⟩, step129644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129645 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,14,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129646 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,6,14,0,15,0,5,2] [] Required := by
  refine priced 9999 [(526,p 0x2141cd426b16358a325a5029271493111ca40c51862883142),(1053,p 0x109ee69b318b18c51529281a2948)] ?_
  decide +kernel

theorem step156240 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,14,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156241 : Forces 17 181 18 [1,3,8,17,16,10,13,9,0,6,14,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step156242 : Forces 17 181 18 [1,3,8,0,16,10,13,9,17,6,14,0,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156243 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,14,17,15,0,5,2] [] Required := by
  refine collision 5 8 11 13 32 ?_
  decide +kernel

theorem step156244 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,14,0,15,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129647 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,6,14,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step156240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156242⟩, True.intro⟩, True.intro⟩, step156243⟩, True.intro⟩, step156244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129648 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,6,14,0,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step156245 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,14,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156246 : Forces 17 181 18 [1,3,8,17,0,10,13,9,0,6,14,16,15,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x42839a41cc325a5029271493111ca40c51862883142),(476,p 0x2141cd2e525025271e2948),(953,p 0x20e70a4a4314a)] ?_
  decide +kernel

theorem step172242 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,14,16,15,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172243 : Forces 17 181 19 [1,3,8,18,17,10,13,9,0,6,14,16,15,0,5,2] [] Required := by
  refine collision 3 6 10 13 45 ?_
  decide +kernel

theorem step172244 : Forces 17 181 19 [1,3,8,0,17,10,13,9,18,6,14,16,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step172245 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,14,16,15,18,5,2] [] Required := by
  refine collision 5 7 13 15 23 ?_
  decide +kernel

theorem step156247 : Forces 17 181 18 [1,3,8,0,17,10,13,9,0,6,14,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step172242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156248 : Forces 17 181 18 [1,3,8,0,0,10,13,9,17,6,14,16,15,0,5,2] [] Required := by
  refine collision 6 10 10 13 45 ?_
  decide +kernel

theorem step156249 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,14,16,15,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129649 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,14,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step156245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156246⟩, step156247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129650 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,14,0,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102611 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,14,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step129645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129646⟩, step129647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129648⟩, True.intro⟩, True.intro⟩, step129649⟩, True.intro⟩, step129650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102612 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,14,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step82053 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,6,14,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step102606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102607⟩, step102608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102609⟩, True.intro⟩, True.intro⟩, step102610⟩, step102611⟩, step102612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102613 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,0,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102614 : Forces 17 181 16 [1,3,8,15,0,10,13,9,0,6,0,14,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step102615 : Forces 17 181 16 [1,3,8,0,15,10,13,9,0,6,0,14,0,0,5,2] [] Required := by
  refine priced 10001 [(86,p 0x430a0d621416a366250312716930a49489041872083902),(374,p 0x218506b0d9ab5192d2814938a49878c41862083102),(316,p 0x218506b0d9ab5192d2814938a49868c41852082902),(431,p 0x84d6b4b96b50a4a42108),(1207,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step102616 : Forces 17 181 16 [1,3,8,0,0,10,13,9,15,6,0,14,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x10c283586cd5a862d22d682268a41852082902),(715,p 0x85f35ac3262d42d691e58841842082102)] ?_
  decide +kernel

theorem step129651 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,15,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step129652 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,6,15,14,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x218506b06b5635aa325a502d271493111ca40c51862883142),(416,p 0x42d9ad61529281a2948),(1667,p 0x109ad68a4a4314a)] ?_
  decide +kernel

theorem step156250 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,15,14,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step156251 : Forces 17 181 18 [1,3,8,17,16,10,13,9,0,6,15,14,0,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step156252 : Forces 17 181 18 [1,3,8,0,16,10,13,9,17,6,15,14,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156253 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,15,14,17,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x10a0e690730839641ca366250312716930a49489041872083902)] ?_
  decide +kernel

theorem step156254 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,15,14,0,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129653 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,6,15,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step156250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156253⟩, step156254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129654 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,6,15,14,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step156255 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,15,14,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156256 : Forces 17 181 18 [1,3,8,17,0,10,13,9,0,6,15,14,16,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step172246 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,15,14,16,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172247 : Forces 17 181 19 [1,3,8,18,17,10,13,9,0,6,15,14,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 30 ?_
  decide +kernel

theorem step172248 : Forces 17 181 19 [1,3,8,0,17,10,13,9,18,6,15,14,16,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step172249 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,15,14,16,18,5,2] [] Required := by
  refine collision 5 7 13 15 23 ?_
  decide +kernel

theorem step156257 : Forces 17 181 18 [1,3,8,0,17,10,13,9,0,6,15,14,16,0,5,2] [] Required := by
  refine splitGap ?_ step172246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156258 : Forces 17 181 18 [1,3,8,0,0,10,13,9,17,6,15,14,16,0,5,2] [] Required := by
  refine collision 6 10 10 13 45 ?_
  decide +kernel

theorem step156259 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,15,14,16,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129655 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,15,14,16,0,5,2] [] Required := by
  refine splitGap ?_ step156255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156256⟩, step156257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129656 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,15,14,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102617 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,15,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step129651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129652⟩, step129653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129655⟩, step129656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129657 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,0,14,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129658 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,6,0,14,15,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2141cd20e61b356a325a5029271493111ca40e51862883142),(1250,p 0x41ce325ad45494a0314a),(833,p 0x10738c96b50a4a4314a)] ?_
  decide +kernel

theorem step129659 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,6,0,14,15,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(2,p 0x10a0e690730d9ab5192d2814938a49868c41852082902),(6,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129660 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,6,0,14,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step129661 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,16,14,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step129662 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,0,14,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102618 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,0,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step129657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129658⟩, step129659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129660⟩, True.intro⟩, step129661⟩, True.intro⟩, True.intro⟩, step129662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102619 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,0,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step82054 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,6,0,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step102613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102614⟩, step102615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102616⟩, True.intro⟩, step102617⟩, True.intro⟩, step102618⟩, step102619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102620 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,0,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350c26ad464c4a05a4e29262678c41862083102),(4,p 0x8507350c26ad464b4a05a4e29262278c41862083102),(12,p 0x8507350ba6ad464b4a0524e25262278c41852082902),(8,p 0x42839a6d9316a2e525025271e58841842082102),(4,p 0x10738cb25ad429291a2108),(2,p 0x41ce325ad62529162108)] ?_
  decide +kernel

theorem step102621 : Forces 17 181 16 [1,3,8,15,0,10,13,9,0,6,0,0,14,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step102622 : Forces 17 181 16 [1,3,8,0,15,10,13,9,0,6,0,0,14,0,5,2] [] Required := by
  refine priced 10002 [(412,p 0x2141cd42d9ab5192d2816938a49878c41862083102),(207,p 0x2141cd42d9ab5192d2814938a49868c41852082902),(103,p 0x2141cd42d9ab5172d2814938949868c41852082902),(309,p 0x10a0e69b64c5a8b94940949c58841842082102),(1649,p 0x39ce325ad6)] ?_
  decide +kernel

theorem step102623 : Forces 17 181 16 [1,3,8,0,0,10,13,9,15,6,0,0,14,0,5,2] [] Required := by
  refine priced 9999 [(104,p 0x10a0e6a16cd5a862d22d682278c41862083102),(729,p 0x10a0e6a16cd5a862d22d682268a41852082902),(417,p 0x850734db262d42d691e58841842082102),(417,p 0xb5ac294a)] ?_
  decide +kernel

theorem step129663 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,15,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step129664 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,6,15,0,14,0,5,2] [] Required := by
  refine priced 9999 [(526,p 0x2141cd426b16358a325a5029271493111ca40c51862883142),(1053,p 0x109ee69b318b18c51529281a2948)] ?_
  decide +kernel

theorem step156260 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,15,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step156261 : Forces 17 181 18 [1,3,8,17,16,10,13,9,0,6,15,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac519312816938a4984a4a),(4,p 0x8507350a0c58d628c96940b49c524c),(12,p 0x85073509cc58d628c96940a49c4a4c),(8,p 0x42839a6cc62c63145ca4a04a4e),(4,p 0x839c64c62c5252),(2,p 0x20e70c6304a52)] ?_
  decide +kernel

theorem step156262 : Forces 17 181 18 [1,3,8,0,16,10,13,9,17,6,15,0,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156263 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,15,17,14,0,5,2] [] Required := by
  refine collision 5 8 10 12 32 ?_
  decide +kernel

theorem step156264 : Forces 17 181 18 [1,3,8,0,16,10,13,9,0,6,15,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129665 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,6,15,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step156260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156262⟩, True.intro⟩, True.intro⟩, step156263⟩, True.intro⟩, step156264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129666 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,6,15,0,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step156265 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,15,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step156266 : Forces 17 181 18 [1,3,8,17,0,10,13,9,0,6,15,16,14,0,5,2] [] Required := by
  refine priced 10002 [(435,p 0x42839a41cc325a5029271493111ca40c51862883142),(869,p 0x109ce69529281a2948),(870,p 0x20e70a4a4314a)] ?_
  decide +kernel

theorem step172250 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,15,16,14,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step172251 : Forces 17 181 19 [1,3,8,18,17,10,13,9,0,6,15,16,14,0,5,2] [] Required := by
  refine collision 0 4 11 13 30 ?_
  decide +kernel

theorem step172252 : Forces 17 181 19 [1,3,8,0,17,10,13,9,18,6,15,16,14,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step172253 : Forces 17 181 19 [1,3,8,0,17,10,13,9,0,6,15,16,14,18,5,2] [] Required := by
  refine collision 5 7 13 15 23 ?_
  decide +kernel

theorem step156267 : Forces 17 181 18 [1,3,8,0,17,10,13,9,0,6,15,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step172250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156268 : Forces 17 181 18 [1,3,8,0,0,10,13,9,17,6,15,16,14,0,5,2] [] Required := by
  refine collision 6 10 10 13 45 ?_
  decide +kernel

theorem step156269 : Forces 17 181 18 [1,3,8,0,0,10,13,9,0,6,15,16,14,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step129667 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,15,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step156265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156266⟩, step156267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129668 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,15,0,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102624 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,15,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step129663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129664⟩, step129665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129666⟩, True.intro⟩, True.intro⟩, step129667⟩, True.intro⟩, step129668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129669 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,0,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step129670 : Forces 17 181 17 [1,3,8,16,0,10,13,9,0,6,0,15,14,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x2141cd20e61b356a325a5029271493111ca40e51862883142),(1250,p 0x41ce325ad45494a0314a),(833,p 0x10738c96b50a4a4314a)] ?_
  decide +kernel

theorem step129671 : Forces 17 181 17 [1,3,8,0,16,10,13,9,0,6,0,15,14,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0e690730d9ab5192d2814938a49878c41862083102),(2,p 0x10a0e690730d9ab5192d2814938a49868c41852082902),(6,p 0xe7385ad6)] ?_
  decide +kernel

theorem step129672 : Forces 17 181 17 [1,3,8,0,0,10,13,9,16,6,0,15,14,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step129673 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,16,15,14,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step129674 : Forces 17 181 17 [1,3,8,0,0,10,13,9,0,6,0,15,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102625 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,0,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step129669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129670⟩, step129671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129672⟩, True.intro⟩, step129673⟩, True.intro⟩, True.intro⟩, step129674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102626 : Forces 17 181 16 [1,3,8,0,0,10,13,9,0,6,0,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step82055 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,6,0,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step102620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102621⟩, step102622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102623⟩, True.intro⟩, step102624⟩, step102625⟩, True.intro⟩, step102626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82056 : Forces 17 181 15 [1,3,8,0,0,10,13,9,0,6,0,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad62529162108)] ?_
  decide +kernel

theorem step65635 : Forces 17 181 14 [1,3,8,0,0,10,13,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step82049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82050⟩, step82051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82052⟩, True.intro⟩, step82053⟩, step82054⟩, step82055⟩, step82056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65636 : Forces 17 181 14 [1,3,8,0,0,10,0,9,13,6,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(70,p 0x10c30c272d4356918b41728e62268c41862083102),(423,p 0x10c30b66ad4316916b41528e62268c41862083102),(282,p 0x10c30b66ad4316916b41524e61e68a41852082902),(211,p 0x8616d9316a16b49320e61e58841842082102),(493,p 0x42db2c96b5111ce61a2108)] ?_
  decide +kernel

end Pure17L181
