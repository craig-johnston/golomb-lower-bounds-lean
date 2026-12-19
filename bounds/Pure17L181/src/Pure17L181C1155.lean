import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91330 : Forces 17 181 15 [1,6,4,0,0,8,0,0,0,9,12,0,13,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51965728e62678c41862083102),(4,p 0x10a0e6a1418b1ac5195d728e62278c41862083102),(12,p 0x10a0e6a1398b1ac5195d524e62278c41852082902),(8,p 0x10a0e69b318b18c51755320e61e58841842082102),(4,p 0x10738c98c5954511ce61a2108),(2,p 0x1073863184d11ce7162108)] ?_
  decide +kernel

theorem step91331 : Forces 17 181 15 [1,6,4,14,0,8,0,0,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x8507350a0c590628db2b9673151ca40e51872883942),(129,p 0x8507350a0c58e628db2b9473111ca40e51862883142),(42,p 0x85073509cc58d628caea9273111ca40c51862883142),(428,p 0x85073509ac58d628caea92731118a40c51852882942),(256,p 0x2141cd366316318a2eaa241cc3c52902946),(43,p 0x42739a6cc62c6314555448398314a),(299,p 0x107386318551447398294a),(171,p 0xe738631844739c294a)] ?_
  decide +kernel

theorem step91332 : Forces 17 181 15 [1,6,4,0,14,8,0,0,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0x85073509ac58d628caea92730839468c41862083102),(417,p 0x839c318c2689e39cc),(1250,p 0x1ce70c6309a239ce)] ?_
  decide +kernel

theorem step115436 : Forces 17 181 16 [1,6,4,0,0,8,14,0,0,9,12,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e29062678c41862083102),(4,p 0x8507350a0c58d628cae5a0e29062278c41862083102),(12,p 0x85073509cc58d628cae520e25062278c41852082902),(8,p 0x850734d98c58c628baa4a0e21061e58841842082102),(4,p 0x41ce32631655121071a2108),(2,p 0x41ce18c6132108162108)] ?_
  decide +kernel

theorem step115437 : Forces 17 181 16 [1,6,4,15,0,8,14,0,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x42839a85062c73146d92d0714831320a41051872883942),(114,p 0x42839a85062c6b146d92d071483131ca40e51872883942),(18,p 0x42839a85062c6b146592d071483131ca40e51872883942),(246,p 0x42839a84e62c6b14657290714831118a40c51862883142),(13,p 0x42839a84e62c6b14657290712831118a40c51852882942),(42,p 0x42839a74d62c63145d7250710830f18a40a51852882942),(464,p 0x10a0e69d358b18c51754941c420c3c52902946),(41,p 0x10a0e69b358b18c51754941c420c3c52902946),(5,p 0x84e734d98c58c628aa6420e3452902946),(36,p 0x10738d98c58c628aa6420e3452902946),(5,p 0x839c6cc62caa6420e3452902946),(39,p 0x839c64c62caa6420e3452902946),(4,p 0x10738c98c5954c841c314a),(41,p 0x10738c98c5954c841c294a),(96,p 0x10738c98c59344841c294a),(986,p 0xe73863184c8420294a),(135,p 0x739c318c264210)] ?_
  decide +kernel

theorem step115438 : Forces 17 181 16 [1,6,4,0,15,8,14,0,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 10004 [(690,p 0x42839a84e62c6b14657290712830841478c41862083102),(1034,p 0x1073863184c84202108),(1379,p 0x318c264210),(690,p 0x264210)] ?_
  decide +kernel

theorem step146447 : Forces 17 181 17 [1,6,4,0,0,8,14,15,0,9,12,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146448 : Forces 17 181 17 [1,6,4,16,0,8,14,15,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x10738d98c59525281a2948)] ?_
  decide +kernel

theorem step146449 : Forces 17 181 17 [1,6,4,0,16,8,14,15,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x10a0e6a1358b1ac5192d2814938949868c41862083102),(1,p 0x41ce18c6094a42108),(4,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step146450 : Forces 17 181 17 [1,6,4,0,0,8,14,15,16,9,12,0,13,0,3,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step146451 : Forces 17 181 17 [1,6,4,0,0,8,14,15,0,9,12,16,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 29 ?_
  decide +kernel

theorem step146452 : Forces 17 181 17 [1,6,4,0,0,8,14,15,0,9,12,0,13,16,3,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step115439 : Forces 17 181 16 [1,6,4,0,0,8,14,15,0,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146448⟩, step146449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146450⟩, True.intro⟩, True.intro⟩, step146451⟩, True.intro⟩, step146452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146453 : Forces 17 181 17 [1,6,4,0,0,8,14,0,15,9,12,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e29062678c41862083102),(4,p 0x42839a85062c6b1431892e5a0e29062278c41862083102),(12,p 0x42839a84e62c6b1431892e520e25062278c41852082902),(8,p 0x2141cd366316318a2a4a0e21061e58841842082102),(4,p 0x10738c98c59121071a2108),(2,p 0x1073863182108162108)] ?_
  decide +kernel

theorem step146454 : Forces 17 181 17 [1,6,4,16,0,8,14,0,15,9,12,0,13,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x2141cd428316418a1ac4992d071683151ca40e51872883942),(129,p 0x2141cd428316398a1ac4992d071483111ca40e51862883142),(42,p 0x2141cd427316358a18c49729071283111ca40c51862883142),(428,p 0x2141cd426b16358a18c497290712831118a40c51852882942),(256,p 0x42839a6cc62c631454841c420c3c52902946),(43,p 0x84e734d98c58c628a908388418314a),(299,p 0x10738631844841c294a),(171,p 0x39ce18c608420294a)] ?_
  decide +kernel

theorem step146455 : Forces 17 181 17 [1,6,4,0,16,8,14,0,15,9,12,0,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step168540 : Forces 17 181 18 [1,6,4,0,0,8,14,16,15,9,12,0,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step168541 : Forces 17 181 18 [1,6,4,17,0,8,14,16,15,9,12,0,13,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step176223 : Forces 17 181 19 [1,6,4,0,17,8,14,16,15,9,12,0,13,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c48c62078c41862083102),(4,p 0x10a0e6a1418b1ac50c62478c41862083102),(12,p 0x10a0e6a1398b1ac50c62478c41852082902),(8,p 0x850734d98c58c62858841842082102),(4,p 0x839c64c62c2108),(2,p 0x20e70c6302108)] ?_
  decide +kernel

theorem step176224 : Forces 17 181 19 [1,6,4,18,17,8,14,16,15,9,12,0,13,0,3,2] [] Required := by
  refine collision 0 6 6 10 54 ?_
  decide +kernel

theorem step176225 : Forces 17 181 19 [1,6,4,0,17,8,14,16,15,9,12,18,13,0,3,2] [] Required := by
  refine collision 7 9 11 13 31 ?_
  decide +kernel

theorem step176226 : Forces 17 181 19 [1,6,4,0,17,8,14,16,15,9,12,0,13,18,3,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step168542 : Forces 17 181 18 [1,6,4,0,17,8,14,16,15,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step176223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176225⟩, True.intro⟩, step176226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168543 : Forces 17 181 18 [1,6,4,0,0,8,14,16,15,9,12,17,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 30 ?_
  decide +kernel

theorem step168544 : Forces 17 181 18 [1,6,4,0,0,8,14,16,15,9,12,0,13,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step146456 : Forces 17 181 17 [1,6,4,0,0,8,14,16,15,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step168540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168541⟩, step168542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168543⟩, True.intro⟩, step168544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146457 : Forces 17 181 17 [1,6,4,0,0,8,14,0,15,9,12,16,13,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x10a0e690730839641ca325a0e2d062678e41872083902),(1,p 0x2141cd2a420e21061e58841842082102)] ?_
  decide +kernel

theorem step146458 : Forces 17 181 17 [1,6,4,0,0,8,14,0,15,9,12,0,13,16,3,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step115440 : Forces 17 181 16 [1,6,4,0,0,8,14,0,15,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146454⟩, step146455⟩, True.intro⟩, True.intro⟩, step146456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146457⟩, True.intro⟩, step146458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115441 : Forces 17 181 16 [1,6,4,0,0,8,14,0,0,9,12,15,13,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x42839a41cc20e590728db25a0e2d062678e41872083902),(1,p 0x850734baa420e21061e58841842082102)] ?_
  decide +kernel

theorem step115442 : Forces 17 181 16 [1,6,4,0,0,8,14,0,0,9,12,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c6132108162108)] ?_
  decide +kernel

theorem step91333 : Forces 17 181 15 [1,6,4,0,0,8,14,0,0,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115437⟩, step115438⟩, True.intro⟩, True.intro⟩, step115439⟩, step115440⟩, True.intro⟩, True.intro⟩, step115441⟩, True.intro⟩, step115442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115443 : Forces 17 181 16 [1,6,4,0,0,8,0,14,0,9,12,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step115444 : Forces 17 181 16 [1,6,4,15,0,8,0,14,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x42839a84d62c6b1464b4a0a9273111ca40c51862883142),(476,p 0x20e719318b2a4a50447398314a),(953,p 0x839c64c62c5252447398314a),(476,p 0x20e70c63052523c7398314a)] ?_
  decide +kernel

theorem step115445 : Forces 17 181 16 [1,6,4,0,15,8,0,14,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x42839a84d62c6b1464b4a0a92730839468c41862083102),(1,p 0x839c318c12948739c2108),(4,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step146459 : Forces 17 181 17 [1,6,4,0,0,8,15,14,0,9,12,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146460 : Forces 17 181 17 [1,6,4,16,0,8,15,14,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x10738d98c59525281a2948)] ?_
  decide +kernel

theorem step146461 : Forces 17 181 17 [1,6,4,0,16,8,15,14,0,9,12,0,13,0,3,2] [] Required := by
  refine priced 25 [(2,p 0x10a0e6a1358b1ac5192d2814938949868c41862083102),(1,p 0x41ce18c6094a42108),(4,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step146462 : Forces 17 181 17 [1,6,4,0,0,8,15,14,16,9,12,0,13,0,3,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step146463 : Forces 17 181 17 [1,6,4,0,0,8,15,14,0,9,12,16,13,0,3,2] [] Required := by
  refine collision 6 8 11 13 29 ?_
  decide +kernel

theorem step146464 : Forces 17 181 17 [1,6,4,0,0,8,15,14,0,9,12,0,13,16,3,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step115446 : Forces 17 181 16 [1,6,4,0,0,8,15,14,0,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146460⟩, step146461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146462⟩, True.intro⟩, True.intro⟩, step146463⟩, True.intro⟩, step146464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115447 : Forces 17 181 16 [1,6,4,0,0,8,0,14,15,9,12,0,13,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x2141cd426b16358a18c49524e62268c41862083102),(909,p 0x10a0e69b358b18c51120e61e58841842082102),(454,p 0x39ce18c60739c294a),(455,p 0x18c60739c294a)] ?_
  decide +kernel

theorem step115448 : Forces 17 181 16 [1,6,4,0,0,8,0,14,0,9,12,15,13,0,3,2] [] Required := by
  refine priced 9997 [(238,p 0x2141cd20e60e72cc96941524e62268c41862083102),(476,p 0x10a0e690730c96941524e62268c41852082902),(476,p 0x850734b94941120e61e58841842082102),(477,p 0x39ce12948739c294a)] ?_
  decide +kernel

theorem step115449 : Forces 17 181 16 [1,6,4,0,0,8,0,14,0,9,12,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step91334 : Forces 17 181 15 [1,6,4,0,0,8,0,14,0,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115444⟩, step115445⟩, True.intro⟩, step115446⟩, True.intro⟩, step115447⟩, True.intro⟩, True.intro⟩, step115448⟩, True.intro⟩, step115449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115450 : Forces 17 181 16 [1,6,4,0,0,8,0,0,14,9,12,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631265728e62678c41862083102),(4,p 0x8507350a0c58d62863125d728e62278c41862083102),(12,p 0x85073509cc58d62863125d524e62278c41852082902),(8,p 0x42839a6cc62c631455320e61e58841842082102),(4,p 0x41ce3263164511ce61a2108),(2,p 0x41ce18c6111ce7162108)] ?_
  decide +kernel

theorem step115451 : Forces 17 181 16 [1,6,4,15,0,8,0,0,14,9,12,0,13,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x42839a85062c8314358932b9673151ca40e51872883942),(129,p 0x42839a85062c7314358932b9473111ca40e51862883142),(42,p 0x42839a84e62c6b1431892ea9273111ca40c51862883142),(428,p 0x42839a84d62c6b1431892ea92731118a40c51852882942),(256,p 0x850734d98c58c628aa241cc3c52902946),(43,p 0x109ce69b318b18c515448398314a),(299,p 0x41ce18c611447398294a),(171,p 0xe738631844739c294a)] ?_
  decide +kernel

theorem step115452 : Forces 17 181 16 [1,6,4,0,15,8,0,0,14,9,12,0,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step115453 : Forces 17 181 16 [1,6,4,0,0,8,15,0,14,9,12,0,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step115454 : Forces 17 181 16 [1,6,4,0,0,8,0,15,14,9,12,0,13,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x2141cd426b16358a18c49524e62268c41862083102),(909,p 0x10a0e69b358b18c51120e61e58841842082102),(454,p 0x39ce18c60739c294a),(455,p 0x18c60739c294a)] ?_
  decide +kernel

theorem step115455 : Forces 17 181 16 [1,6,4,0,0,8,0,0,14,9,12,15,13,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x2141cd20e61072c7b9465728e62278c41862083102),(384,p 0x10a0e69073083965d728e62278c41862083102)] ?_
  decide +kernel

theorem step115456 : Forces 17 181 16 [1,6,4,0,0,8,0,0,14,9,12,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c6111ce7162108)] ?_
  decide +kernel

theorem step91335 : Forces 17 181 15 [1,6,4,0,0,8,0,0,14,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115451⟩, step115452⟩, True.intro⟩, step115453⟩, step115454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115455⟩, True.intro⟩, step115456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91336 : Forces 17 181 15 [1,6,4,0,0,8,0,0,0,9,12,14,13,0,3,2] [] Required := by
  refine priced 9998 [(339,p 0x850734839841cb20e51b65728e62678e41862083102),(169,p 0x850734839841cb1ce51b65728e62278e41862083102),(170,p 0x42839a41cc1ce5995d524e62268c41862083102),(169,p 0x10a0e69755120e61a58841842082102)] ?_
  decide +kernel

theorem step91337 : Forces 17 181 15 [1,6,4,0,0,8,0,0,0,9,12,0,13,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x63184d11ce7162108)] ?_
  decide +kernel

theorem step71925 : Forces 17 181 14 [1,6,4,0,0,8,0,0,0,9,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step91330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91331⟩, step91332⟩, True.intro⟩, step91333⟩, step91334⟩, step91335⟩, True.intro⟩, True.intro⟩, step91336⟩, True.intro⟩, step91337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71926 : Forces 17 181 14 [1,6,4,0,0,8,0,0,0,9,12,0,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x3663184d11ce7162108)] ?_
  decide +kernel

end Pure17L181
