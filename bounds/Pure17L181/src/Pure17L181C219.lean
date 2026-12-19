import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step17878 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41ca92628f34618830c2),(4,p 0x21861418b1ac5195cb41ca90628f34618830c2),(12,p 0x21861398b1ac5195ca41c990628f34518828c2),(8,p 0x2185b318b18c51754941c88e628b24418820c2),(4,p 0x10b6c98c59544841c78c62891c318818c2),(2,p 0x42d98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step36054 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step36055 : Forces 17 181 13 [1,3,11,12,6,0,8,0,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step36056 : Forces 17 181 13 [1,3,11,0,6,12,8,0,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(215,p 0x86185062c6b146d72d0716830a41488e41872083902),(430,p 0x86185062c6b146572d0714830841478c41862083102),(645,p 0x10b6c98c59544841c2108),(108,p 0x10b663184c84202108)] ?_
  decide +kernel

theorem step36057 : Forces 17 181 13 [1,3,11,0,6,0,8,12,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(282,p 0x86185062c83146cc4a0624e5ca31489041872083902),(281,p 0x86184d62c6b145cb4a0524e44831468a41852082902),(282,p 0x86174d62c63145cb4a0524e44831458a41852082902),(141,p 0x85b318c1294863182108),(282,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step59135 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step59136 : Forces 17 181 14 [1,3,11,13,6,0,8,0,12,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59137 : Forces 17 181 14 [1,3,11,0,6,13,8,0,12,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59138 : Forces 17 181 14 [1,3,11,0,6,0,8,13,12,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59139 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,10,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step59140 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,10,0,13,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x42839a85062c83143589325a0e5ca31488e41872083902),(82,p 0x42839a84d62c6b1431892e520e44831468a41852082902),(410,p 0x42839a74d62c6b1431892e520e44831468a41852082902),(1475,p 0x739c)] ?_
  decide +kernel

theorem step59141 : Forces 17 181 14 [1,3,11,0,6,0,8,0,12,9,10,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step36058 : Forces 17 181 13 [1,3,11,0,6,0,8,0,12,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59136⟩, True.intro⟩, step59137⟩, True.intro⟩, step59138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59139⟩, step59140⟩, step59141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36059 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,10,12,0,0,5,2] [] Required := by
  refine priced 10001 [(367,p 0x86141ac20d5906a8db2620e54a31488e41872083902),(183,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(184,p 0x4309cd60d6accae520e44831468a41852082902),(459,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step59142 : Forces 17 181 14 [1,3,11,0,6,0,8,0,0,9,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step59143 : Forces 17 181 14 [1,3,11,13,6,0,8,0,0,9,10,0,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59144 : Forces 17 181 14 [1,3,11,0,6,13,8,0,0,9,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59145 : Forces 17 181 14 [1,3,11,0,6,0,8,13,0,9,10,0,12,0,5,2] [] Required := by
  refine priced 9996 [(301,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(181,p 0x42839a84e62c6b1464b4a05a4e4c831468a41852082902),(105,p 0x42839a84e62c6b145cb4a0524e44831468a41852082902),(256,p 0x42839a74d62c63145cb4a0524e44831468a41852082902),(829,p 0x739c)] ?_
  decide +kernel

theorem step120893 : Forces 17 181 17 [1,3,11,0,6,0,8,0,13,9,10,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step120894 : Forces 17 181 17 [1,3,11,16,6,0,8,0,13,9,10,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step120895 : Forces 17 181 17 [1,3,11,0,6,16,8,0,13,9,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step120896 : Forces 17 181 17 [1,3,11,0,6,0,8,16,13,9,10,0,12,0,5,2] [] Required := by
  refine priced 10004 [(274,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(365,p 0x85073509ac58d62863124c831468a41852082902),(229,p 0x42839a6cd62c631444831468a41852082902)] ?_
  decide +kernel

theorem step120897 : Forces 17 181 17 [1,3,11,0,6,0,8,0,13,9,10,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step150775 : Forces 17 181 18 [1,3,11,0,6,0,8,0,13,9,10,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step150776 : Forces 17 181 18 [1,3,11,17,6,0,8,0,13,9,10,0,12,16,5,2] [] Required := by
  refine collision 3 5 13 16 23 ?_
  decide +kernel

theorem step150777 : Forces 17 181 18 [1,3,11,0,6,17,8,0,13,9,10,0,12,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step170660 : Forces 17 181 19 [1,3,11,0,6,0,8,17,13,9,10,0,12,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21418b1ac50c624631054931478c41862083102),(4,p 0x10a0c58d628631254831478c41862083102),(12,p 0x109cc58d62863124c831478c41852082902),(8,p 0x6cc62c631444731458841842082102),(4,p 0x3263163c63142108),(2,p 0x18c6063182108)] ?_
  decide +kernel

theorem step170661 : Forces 17 181 19 [1,3,11,18,6,0,8,17,13,9,10,0,12,16,5,2] [] Required := by
  refine collision 2 5 12 16 35 ?_
  decide +kernel

theorem step170662 : Forces 17 181 19 [1,3,11,0,6,18,8,17,13,9,10,0,12,16,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step170663 : Forces 17 181 19 [1,3,11,0,6,0,8,17,13,9,10,18,12,16,5,2] [] Required := by
  refine collision 10 12 12 14 28 ?_
  decide +kernel

theorem step150778 : Forces 17 181 18 [1,3,11,0,6,0,8,17,13,9,10,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step170660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170661⟩, True.intro⟩, step170662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150779 : Forces 17 181 18 [1,3,11,0,6,0,8,0,13,9,10,17,12,16,5,2] [] Required := by
  refine priced 9997 [(339,p 0x325a0e54931478e41872083902),(508,p 0x2e520e44831468a41852082902),(678,p 0x8420318c)] ?_
  decide +kernel

theorem step120898 : Forces 17 181 17 [1,3,11,0,6,0,8,0,13,9,10,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step150775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150776⟩, True.intro⟩, step150777⟩, True.intro⟩, step150778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95957 : Forces 17 181 16 [1,3,11,0,6,0,8,0,13,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step120893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120894⟩, True.intro⟩, step120895⟩, True.intro⟩, step120896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120897⟩, True.intro⟩, step120898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76399 : Forces 17 181 15 [1,3,11,0,6,0,8,0,13,9,10,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step95957
  decide +kernel

theorem step59146 : Forces 17 181 14 [1,3,11,0,6,0,8,0,13,9,10,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76399
  decide +kernel

theorem step59147 : Forces 17 181 14 [1,3,11,0,6,0,8,0,0,9,10,13,12,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step59148 : Forces 17 181 14 [1,3,11,0,6,0,8,0,0,9,10,0,12,13,5,2] [] Required := by
  refine priced 10006 [(132,p 0x10a0c590628dae5a0e54931488e41872083902),(921,p 0xe9ac58c628baa4a0e44731458a41852082902),(394,p 0xc630aa2420e3c63142108),(1842,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step36060 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step59142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59143⟩, True.intro⟩, step59144⟩, True.intro⟩, step59145⟩, step59146⟩, True.intro⟩, True.intro⟩, step59147⟩, True.intro⟩, step59148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36061 : Forces 17 181 13 [1,3,11,0,6,0,8,0,0,9,10,0,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step17879 : Forces 17 181 12 [1,3,11,0,6,0,8,0,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36055⟩, True.intro⟩, step36056⟩, True.intro⟩, step36057⟩, step36058⟩, True.intro⟩, True.intro⟩, step36059⟩, step36060⟩, step36061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17880 : Forces 17 181 12 [1,3,0,11,6,0,8,0,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10005 [(43,p 0x10c309cc58d628cb2620e54931441883c718838c2),(44,p 0x10c309cc58d628cae5a0e4c831441883c718838c2),(783,p 0x10c309cc58d628cae520e4c8314398834518828c2),(87,p 0x10c2d98c58c628baa4a0e447314398834518828c2),(434,p 0x39ce264210),(87,p 0xe7384a52)] ?_
  decide +kernel

theorem step17881 : Forces 17 181 12 [1,3,0,0,6,11,8,0,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step17882 : Forces 17 181 12 [1,3,0,0,6,0,8,11,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step36062 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59149 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step59150 : Forces 17 181 14 [1,3,12,13,6,0,8,0,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59151 : Forces 17 181 14 [1,3,12,0,6,13,8,0,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59152 : Forces 17 181 14 [1,3,12,0,6,0,8,13,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(34,p 0x21861418b20c50e62463105ca31478e41872083902),(7,p 0x21861418b1ac50c624631054931478e41872083902),(195,p 0x21861418b1ac50c624631054931478c41862083102),(7,p 0x10c30a0c58d62863124c931478c41862083102),(430,p 0x10c309cc58d62863124c831478c41852082902),(27,p 0x10c309cc58d628631244831468c41852082902),(215,p 0x8616cd62c631444831458a41852082902),(116,p 0x85b318c1e318a),(21,p 0x85b318c1a318a),(197,p 0x216cc630318c),(21,p 0x84d6b4318c),(23,p 0x739c)] ?_
  decide +kernel

theorem step59153 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,10,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step76400 : Forces 17 181 15 [1,3,12,0,6,0,8,0,11,9,10,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76401 : Forces 17 181 15 [1,3,12,14,6,0,8,0,11,9,10,0,13,0,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step76402 : Forces 17 181 15 [1,3,12,0,6,14,8,0,11,9,10,0,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step76403 : Forces 17 181 15 [1,3,12,0,6,0,8,14,11,9,10,0,13,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76404 : Forces 17 181 15 [1,3,12,0,6,0,8,0,11,9,10,14,13,0,5,2] [] Required := by
  refine priced 9995 [(409,p 0x10a0e690730839641ca32620e54a31488e41872083902),(234,p 0x42839a41cc2e520e44831468a41852082902),(117,p 0x2141cd2a4a0e44731458a41852082902),(234,p 0xe7384210)] ?_
  decide +kernel

theorem step76405 : Forces 17 181 15 [1,3,12,0,6,0,8,0,11,9,10,0,13,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step59154 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step76400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76401⟩, True.intro⟩, step76402⟩, True.intro⟩, step76403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76404⟩, True.intro⟩, step76405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59155 : Forces 17 181 14 [1,3,12,0,6,0,8,0,11,9,10,0,0,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step36063 : Forces 17 181 13 [1,3,12,0,6,0,8,0,11,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59150⟩, True.intro⟩, step59151⟩, True.intro⟩, step59152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59153⟩, step59154⟩, step59155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36064 : Forces 17 181 13 [1,3,0,12,6,0,8,0,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(40,p 0x86185062c6b14358932620e5ca31449883c718838c2),(41,p 0x86184e62c6b1431892e5a0e54931441883c718838c2),(729,p 0x86184e62c6b1431892e520e4c8314398834518828c2),(40,p 0x86174d62c631431892e520e4c8314398834518828c2),(122,p 0x8616cc62c631431892e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step36065 : Forces 17 181 13 [1,3,0,0,6,12,8,0,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step36066 : Forces 17 181 13 [1,3,0,0,6,0,8,12,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step36067 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,10,12,0,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x86141ac20d58f6a86b5264c41ca9462913c718838c2),(132,p 0x430a0d60e6ac6b5464b41c990628f34518828c2),(263,p 0x430a0d60e6ac6b545ca41c990628f34518828c2),(131,p 0x430a0d60e6ac6b545ca41c990628d2c518828c2),(922,p 0xe73818c6)] ?_
  decide +kernel

theorem step59156 : Forces 17 181 14 [1,3,0,0,6,0,8,0,11,9,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76406 : Forces 17 181 15 [1,3,13,0,6,0,8,0,11,9,10,0,12,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76407 : Forces 17 181 15 [1,3,13,14,6,0,8,0,11,9,10,0,12,0,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step76408 : Forces 17 181 15 [1,3,13,0,6,14,8,0,11,9,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step76409 : Forces 17 181 15 [1,3,13,0,6,0,8,14,11,9,10,0,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76410 : Forces 17 181 15 [1,3,13,0,6,0,8,0,11,9,10,14,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76411 : Forces 17 181 15 [1,3,13,0,6,0,8,0,11,9,10,0,12,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step59157 : Forces 17 181 14 [1,3,13,0,6,0,8,0,11,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step76406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76407⟩, True.intro⟩, step76408⟩, True.intro⟩, step76409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76410⟩, True.intro⟩, step76411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59158 : Forces 17 181 14 [1,3,0,13,6,0,8,0,11,9,10,0,12,0,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59159 : Forces 17 181 14 [1,3,0,0,6,13,8,0,11,9,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59160 : Forces 17 181 14 [1,3,0,0,6,0,8,13,11,9,10,0,12,0,5,2] [] Required := by
  refine priced 10003 [(5,p 0x42839a85062c8314418918c40c61cb9662933c718838c2),(166,p 0x2141cd428316358a18c48c620a92628f34618830c2),(7,p 0x10a0e6a1398b1ac50c624992628f34518828c2),(578,p 0x10a0e6a1398b1ac50c624990628f34518828c2),(7,p 0x10a0e6a1358b18c50c624990628f34518828c2),(31,p 0x850734e9ac58c628890628d2c518828c2),(40,p 0x850734d9ac58c628890628b2c518828c2),(31,p 0x850734d98c58c628890628b2c518828c2),(72,p 0x42839a64c62c78e628b1c318818c2),(45,p 0x42739a64c62c78c628b1c318818c2),(8,p 0x42739a64c62c78c62891c318818c2),(107,p 0x839c64c62c78c62891c318818c2),(44,p 0x20e70c63068c62891c318818c2),(53,p 0x839c318c1a318a1c318818c2),(36,p 0x10738318c1c318818c2)] ?_
  decide +kernel

theorem step59161 : Forces 17 181 14 [1,3,0,0,6,0,8,0,11,9,10,13,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step59162 : Forces 17 181 14 [1,3,0,0,6,0,8,0,11,9,10,0,12,13,5,2] [] Required := by
  refine collision 8 10 13 16 20 ?_
  decide +kernel

theorem step36068 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step59156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59157⟩, step59158⟩, True.intro⟩, step59159⟩, True.intro⟩, step59160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59161⟩, True.intro⟩, step59162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36069 : Forces 17 181 13 [1,3,0,0,6,0,8,0,11,9,10,0,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step17883 : Forces 17 181 12 [1,3,0,0,6,0,8,0,11,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36063⟩, step36064⟩, True.intro⟩, step36065⟩, True.intro⟩, step36066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36067⟩, step36068⟩, step36069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17884 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 10001 [(307,p 0x10c2835841ab20d51b64c41ca9462913c718838c2),(122,p 0x10c2835839ab1ad51964b41c990628f34518828c2),(123,p 0x10c2835839ab1ad5195ca41c990628f34518828c2),(123,p 0x10c2835835ab1ad5195ca41c890628d2c518828c2),(61,p 0x86139ac1ad5995ca41c890628d2c518828c2),(430,p 0x109ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step36070 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,10,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51964b41ca92628f34618830c2),(4,p 0x10a0e6a1418b1ac5195cb41ca90628f34618830c2),(12,p 0x10a0e6a1398b1ac5195ca41c990628f34518828c2),(8,p 0x10a0e69b318b18c51754941c88e628b24418820c2),(4,p 0x10738c98c59544841c78c62891c318818c2),(2,p 0x41ce18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step59163 : Forces 17 181 14 [1,3,12,0,6,0,8,0,0,9,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step59164 : Forces 17 181 14 [1,3,12,13,6,0,8,0,0,9,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59165 : Forces 17 181 14 [1,3,12,0,6,13,8,0,0,9,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59166 : Forces 17 181 14 [1,3,12,0,6,0,8,13,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 9995 [(211,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(634,p 0x42839a84d62c6b145cb4a0524e4c831468a41852082902),(70,p 0x42839a74d62c63145cb4a0524e44831468a41852082902),(71,p 0x109ce68c63052523c63142108)] ?_
  decide +kernel

theorem step76412 : Forces 17 181 15 [1,3,12,0,6,0,8,0,13,9,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76413 : Forces 17 181 15 [1,3,12,14,6,0,8,0,13,9,10,0,11,0,5,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step76414 : Forces 17 181 15 [1,3,12,0,6,14,8,0,13,9,10,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step76415 : Forces 17 181 15 [1,3,12,0,6,0,8,14,13,9,10,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step76416 : Forces 17 181 15 [1,3,12,0,6,0,8,0,13,9,10,14,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76417 : Forces 17 181 15 [1,3,12,0,6,0,8,0,13,9,10,0,11,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step59167 : Forces 17 181 14 [1,3,12,0,6,0,8,0,13,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76413⟩, True.intro⟩, step76414⟩, True.intro⟩, step76415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76416⟩, True.intro⟩, step76417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59168 : Forces 17 181 14 [1,3,12,0,6,0,8,0,0,9,10,13,11,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step59169 : Forces 17 181 14 [1,3,12,0,6,0,8,0,0,9,10,0,11,13,5,2] [] Required := by
  refine priced 10004 [(127,p 0x10a0c590628db25a0e5ca31488e41872083902),(632,p 0x109ac58d628bae520e44831468a41852082902),(211,p 0x6cc62cba6420e3c731458841842082102),(422,p 0x6cc62cba6420e3c73142908),(127,p 0xc630aa2420e3c73142908)] ?_
  decide +kernel

theorem step36071 : Forces 17 181 13 [1,3,12,0,6,0,8,0,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step59163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59164⟩, True.intro⟩, step59165⟩, True.intro⟩, step59166⟩, step59167⟩, True.intro⟩, True.intro⟩, step59168⟩, True.intro⟩, step59169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36072 : Forces 17 181 13 [1,3,0,12,6,0,8,0,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(4,p 0x8507350a0c58d628cae5a0e5ca31449883c718838c2),(26,p 0x85073509cc58d628cae520e4c8314398834618830c2),(827,p 0x85073509cc58d628cae520e4c8314398834518828c2),(26,p 0x850734d98c58c628bae520e4c8314398834518828c2),(96,p 0x850734d98c58c628bae520e4c831439882c518828c2),(26,p 0x42839a6cc62cbaa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step36073 : Forces 17 181 13 [1,3,0,0,6,12,8,0,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 9996 [(77,p 0x8507350a0c590628eb25a0e2d0616829344818840c2),(268,p 0x8507350a0c590628eb25a0e2d061482913c718838c2),(76,p 0x8507350a0c590628db25a0e2d061482913c718838c2),(115,p 0x8507350a0c58d628cae5a0e2d061482913c718838c2),(39,p 0x42739a318c2a89083891c318818c2),(536,p 0x20e70c63099084091c318818c2)] ?_
  decide +kernel

theorem step36074 : Forces 17 181 13 [1,3,0,0,6,0,8,12,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10004 [(201,p 0x8507350a0c590628d98940b49cb9462913c718838c2),(33,p 0x85073509ac58d628b96940a49c990628f34518828c2),(652,p 0x85073509ac58d628b96940a49c990628d2c518828c2),(34,p 0x850734d9ac58c628b96940a49c890628d2c518828c2),(50,p 0x85073463185494a078e62891c318818c2),(318,p 0xe73818c6)] ?_
  decide +kernel

theorem step59170 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76418 : Forces 17 181 15 [1,3,13,0,6,0,8,0,12,9,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76419 : Forces 17 181 15 [1,3,13,14,6,0,8,0,12,9,10,0,11,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step76420 : Forces 17 181 15 [1,3,13,0,6,14,8,0,12,9,10,0,11,0,5,2] [] Required := by
  refine priced 9998 [(294,p 0x2141cd428316398a1ac4992d0716830a41489041872083902),(294,p 0x2141cd428316398a1ac4972d0714830941478e41872083902),(588,p 0x20e70c6304210),(295,p 0x1ee70c6304210)] ?_
  decide +kernel

theorem step76421 : Forces 17 181 15 [1,3,13,0,6,0,8,14,12,9,10,0,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76422 : Forces 17 181 15 [1,3,13,0,6,0,8,0,12,9,10,14,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76423 : Forces 17 181 15 [1,3,13,0,6,0,8,0,12,9,10,0,11,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step59171 : Forces 17 181 14 [1,3,13,0,6,0,8,0,12,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76419⟩, True.intro⟩, step76420⟩, True.intro⟩, step76421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76422⟩, True.intro⟩, step76423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59172 : Forces 17 181 14 [1,3,0,13,6,0,8,0,12,9,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59173 : Forces 17 181 14 [1,3,0,0,6,13,8,0,12,9,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59174 : Forces 17 181 14 [1,3,0,0,6,0,8,13,12,9,10,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59175 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,10,13,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step59176 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,10,0,11,13,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step36075 : Forces 17 181 13 [1,3,0,0,6,0,8,0,12,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step59170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59171⟩, step59172⟩, True.intro⟩, step59173⟩, True.intro⟩, step59174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59175⟩, True.intro⟩, step59176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36076 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,10,12,11,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x850734839841cb20e51b64b41ca9462913c718838c2),(205,p 0x42839a41cc20e5995cb41c992628f34618830c2),(48,p 0x42839a41cc1ee5995cb41c992628f34618830c2),(84,p 0x42839a41cc1ce5995cb41c992628f34518828c2),(312,p 0x2141cd20e6195ca41c890628d2c518828c2),(72,p 0x2141cd1ce6175ca41c890628d2c518828c2),(48,p 0x109ee6954c841c78e628b1c318818c2),(97,p 0x109ce6954c841c78e628b1c318818c2),(72,p 0x20e71521081a318a1c318818c2),(24,p 0x20e71321081a318a1c318818c2),(48,p 0x839c4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step36077 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,10,0,11,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step17885 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step36070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36071⟩, step36072⟩, True.intro⟩, step36073⟩, True.intro⟩, step36074⟩, step36075⟩, True.intro⟩, True.intro⟩, step36076⟩, True.intro⟩, step36077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36078 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,10,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step36079 : Forces 17 181 13 [1,3,12,0,6,0,8,0,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step36080 : Forces 17 181 13 [1,3,0,12,6,0,8,0,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 3 5 13 16 18 ?_
  decide +kernel

theorem step36081 : Forces 17 181 13 [1,3,0,0,6,12,8,0,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step59177 : Forces 17 181 14 [1,3,0,0,6,0,8,12,0,9,10,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step59178 : Forces 17 181 14 [1,3,13,0,6,0,8,12,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step59179 : Forces 17 181 14 [1,3,0,13,6,0,8,12,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59180 : Forces 17 181 14 [1,3,0,0,6,13,8,12,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59181 : Forces 17 181 14 [1,3,0,0,6,0,8,12,13,9,10,0,0,11,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861398b1ac50c624a92628f2c518828c2),(513,p 0x85f358b18c50c624990628d2c518828c2),(256,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step59182 : Forces 17 181 14 [1,3,0,0,6,0,8,12,0,9,10,13,0,11,5,2] [] Required := by
  refine priced 10002 [(103,p 0x2141ac20d58e6a8c98940c49ca9262913c618830c2),(103,p 0x2141ac20d58e6a8c98940c49ca92629134618830c2),(206,p 0x2141ac20d58e6a8c98940b49c992629134618830c2),(103,p 0x2141ac20d58d6a8c98940b49c992629134618830c2),(207,p 0x2141ac1cd58d6a8c96940b49c990628f2c518828c2),(618,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step59183 : Forces 17 181 14 [1,3,0,0,6,0,8,12,0,9,10,0,13,11,5,2] [] Required := by
  refine priced 10000 [(94,p 0x10a0c590628d98940c49cb9462913c718838c2),(31,p 0x10a0c58e628c96940b49ca9462913c618830c2),(220,p 0x109cc58d628b96940b49c990628f2c518828c2),(313,p 0x109cc58d628b96940a49c890628d2c518828c2),(220,p 0x109ac58d628b96940a49c890628d2c518828c2),(470,p 0x63185494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step36082 : Forces 17 181 13 [1,3,0,0,6,0,8,12,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step59177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59178⟩, step59179⟩, True.intro⟩, step59180⟩, True.intro⟩, True.intro⟩, step59181⟩, True.intro⟩, True.intro⟩, step59182⟩, step59183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59184 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,10,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59185 : Forces 17 181 14 [1,3,13,0,6,0,8,0,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step59186 : Forces 17 181 14 [1,3,0,13,6,0,8,0,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step59187 : Forces 17 181 14 [1,3,0,0,6,13,8,0,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step59188 : Forces 17 181 14 [1,3,0,0,6,0,8,13,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step59189 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,10,13,0,11,5,2] [] Required := by
  refine priced 10000 [(317,p 0x2141ac20d5906a8735264c41ca9462913c718838c2),(318,p 0x8506b06b565ca41c990628f2c518828c2),(159,p 0x8506b06b565ca41c890628d2c518828c2)] ?_
  decide +kernel

theorem step59190 : Forces 17 181 14 [1,3,0,0,6,0,8,0,12,9,10,0,13,11,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step36083 : Forces 17 181 13 [1,3,0,0,6,0,8,0,12,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step59184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59185⟩, step59186⟩, True.intro⟩, step59187⟩, True.intro⟩, step59188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59189⟩, step59190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36084 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,10,12,0,11,5,2] [] Required := by
  refine priced 41 [(1,p 0x42835841ab20d51b64c41ca9462913c718838c2),(1,p 0x42835839ab1ad51964b41c990628f34518828c2),(1,p 0x42835839ab1ad5195ca41c990628f34518828c2),(2,p 0x1ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step36085 : Forces 17 181 13 [1,3,0,0,6,0,8,0,0,9,10,0,12,11,5,2] [] Required := by
  refine priced 10002 [(182,p 0x21418b20c51b64b41ca9462913c718838c2),(545,p 0x21398b1ac5195ca41c890628f2c518828c2),(728,p 0x18c6154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step17886 : Forces 17 181 12 [1,3,0,0,6,0,8,0,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step36078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36079⟩, step36080⟩, True.intro⟩, step36081⟩, True.intro⟩, step36082⟩, step36083⟩, True.intro⟩, True.intro⟩, step36084⟩, step36085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7479 : Forces 17 181 11 [1,3,0,0,6,0,8,0,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step17878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17879⟩, step17880⟩, True.intro⟩, step17881⟩, True.intro⟩, step17882⟩, step17883⟩, True.intro⟩, True.intro⟩, step17884⟩, step17885⟩, step17886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7480 : Forces 17 181 11 [1,3,0,0,6,0,8,0,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 357 [(11,p 0x218506b10a0b51b64c41ca9462913c718838c2),(2,p 0x218506b0d98b5195ca41c992628f2c518828c2),(6,p 0x218506b0d98b5195ca41c890628f2c518828c2),(4,p 0x218506b0d98b5195ca41c890628d2c518828c2),(6,p 0x218506b0d98b51954a41c890628d2c518828c2),(8,p 0x84d6b45ad64c8420318c1c318818c2),(2,p 0x107385ad64c8420318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
