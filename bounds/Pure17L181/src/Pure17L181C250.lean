import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18427 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41ca92628f34618830c2),(4,p 0x21861418b1ac5195cb41ca90628f34618830c2),(12,p 0x21861398b1ac5195ca41c990628f34518828c2),(8,p 0x2185b318b18c51754941c88e628b24418820c2),(4,p 0x10b6c98c59544841c78c62891c318818c2),(2,p 0x42d98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step37027 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,10,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step37028 : Forces 17 181 13 [1,3,11,12,6,0,9,0,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step37029 : Forces 17 181 13 [1,3,11,0,6,12,9,0,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step37030 : Forces 17 181 13 [1,3,11,0,6,0,9,12,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step60190 : Forces 17 181 14 [1,3,11,0,6,0,9,0,12,10,8,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step60191 : Forces 17 181 14 [1,3,11,13,6,0,9,0,12,10,8,0,0,0,5,2] [] Required := by
  refine collision 2 5 8 11 30 ?_
  decide +kernel

theorem step60192 : Forces 17 181 14 [1,3,11,0,6,13,9,0,12,10,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step60193 : Forces 17 181 14 [1,3,11,0,6,0,9,13,12,10,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step60194 : Forces 17 181 14 [1,3,11,0,6,0,9,0,12,10,8,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step60195 : Forces 17 181 14 [1,3,11,0,6,0,9,0,12,10,8,0,13,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x42839a85062c83143589325a0e5ca31488e41872083902),(82,p 0x42839a84d62c6b1431892e520e44831468a41852082902),(410,p 0x42839a74d62c6b1431892e520e44831468a41852082902),(1475,p 0x739c)] ?_
  decide +kernel

theorem step60196 : Forces 17 181 14 [1,3,11,0,6,0,9,0,12,10,8,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step37031 : Forces 17 181 13 [1,3,11,0,6,0,9,0,12,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60191⟩, True.intro⟩, step60192⟩, True.intro⟩, step60193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60194⟩, step60195⟩, step60196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37032 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,10,8,12,0,0,5,2] [] Required := by
  refine priced 10001 [(367,p 0x86141ac20d5906a8db2620e54a31488e41872083902),(183,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(184,p 0x4309cd60d6accae520e44831468a41852082902),(459,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step60197 : Forces 17 181 14 [1,3,11,0,6,0,9,0,0,10,8,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step60198 : Forces 17 181 14 [1,3,11,13,6,0,9,0,0,10,8,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step60199 : Forces 17 181 14 [1,3,11,0,6,13,9,0,0,10,8,0,12,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830a41488e41872083902),(810,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step60200 : Forces 17 181 14 [1,3,11,0,6,0,9,13,0,10,8,0,12,0,5,2] [] Required := by
  refine priced 9999 [(261,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(83,p 0x42839a84e62c6b1464b4a05a4e4c831468a41852082902),(404,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(131,p 0x42839a74d62c63145cb4a0524e44831468a41852082902),(368,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step121215 : Forces 17 181 17 [1,3,11,0,6,0,9,0,13,10,8,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step121216 : Forces 17 181 17 [1,3,11,16,6,0,9,0,13,10,8,0,12,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step121217 : Forces 17 181 17 [1,3,11,0,6,16,9,0,13,10,8,0,12,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step121218 : Forces 17 181 17 [1,3,11,0,6,0,9,16,13,10,8,0,12,0,5,2] [] Required := by
  refine priced 61 [(2,p 0x10a0e6a1418b20c50d62463105ca31488e41872083902),(2,p 0x850734f9ac58d628631244831468a41852082902),(1,p 0x42839a74d62c6b1444831468a41852082902)] ?_
  decide +kernel

theorem step121219 : Forces 17 181 17 [1,3,11,0,6,0,9,0,13,10,8,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step121220 : Forces 17 181 17 [1,3,11,0,6,0,9,0,13,10,8,0,12,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step96182 : Forces 17 181 16 [1,3,11,0,6,0,9,0,13,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step121215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121216⟩, True.intro⟩, step121217⟩, True.intro⟩, step121218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121219⟩, True.intro⟩, step121220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76766 : Forces 17 181 15 [1,3,11,0,6,0,9,0,13,10,8,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step96182
  decide +kernel

theorem step60201 : Forces 17 181 14 [1,3,11,0,6,0,9,0,13,10,8,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76766
  decide +kernel

theorem step60202 : Forces 17 181 14 [1,3,11,0,6,0,9,0,0,10,8,13,12,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step60203 : Forces 17 181 14 [1,3,11,0,6,0,9,0,0,10,8,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step37033 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step60197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60198⟩, True.intro⟩, step60199⟩, True.intro⟩, step60200⟩, step60201⟩, True.intro⟩, True.intro⟩, step60202⟩, True.intro⟩, step60203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37034 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,10,8,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step18428 : Forces 17 181 12 [1,3,11,0,6,0,9,0,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step37027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37028⟩, True.intro⟩, step37029⟩, True.intro⟩, step37030⟩, step37031⟩, True.intro⟩, True.intro⟩, step37032⟩, step37033⟩, step37034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18429 : Forces 17 181 12 [1,3,0,11,6,0,9,0,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(39,p 0x10c30a0c58d628cae5a0e54931441883c718838c2),(39,p 0x10c30a0c58d628cae5a0e548314398834618830c2),(39,p 0x10c309cc58d628cae5a0e548314398834618830c2),(78,p 0x10c309cc58d628cae5a0e4c8314398834518828c2),(625,p 0x10c309cc58d628cae520e4c8314398834518828c2),(39,p 0x10c2d9ac58c628cae520e4c8314398834518828c2),(78,p 0x10c2d98c58c628cae520e44831439882c518828c2),(40,p 0x10c2d98c58c628cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step18430 : Forces 17 181 12 [1,3,0,0,6,11,9,0,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(66,p 0x10c30a0c590628eb25a0e2d0616829344818840c2),(166,p 0x10c30a0c590628eb25a0e2d061682913c718838c2),(67,p 0x10c30a0c590628db25a0e2d061682913c718838c2),(33,p 0x10c30a0c58d628cae5a0e2d061482913c718838c2),(232,p 0x10c30a0c58d628cae5a0e290610828f34618830c2),(33,p 0x10c309ec58d628cae5a0e290610828f34618830c2),(100,p 0x85d318c2a890838b1c318818c2),(447,p 0x216cc63099084091c318818c2)] ?_
  decide +kernel

theorem step37035 : Forces 17 181 13 [1,3,0,0,6,0,9,11,0,10,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98940b49ca92628f34618830c2),(4,p 0x10c30a0c58d628c96940b49ca90628f34618830c2),(12,p 0x10c309cc58d628c96940a49c990628f34518828c2),(8,p 0x10c2d98c58c628b94940949c88e628b24418820c2),(4,p 0x10b6c98c58a4a478c62891c318818c2),(2,p 0x10b6631825290c63091c318818c2)] ?_
  decide +kernel

theorem step37036 : Forces 17 181 13 [1,3,12,0,6,0,9,11,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step37037 : Forces 17 181 13 [1,3,0,12,6,0,9,11,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step37038 : Forces 17 181 13 [1,3,0,0,6,12,9,11,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step37039 : Forces 17 181 13 [1,3,0,0,6,0,9,11,12,10,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c48c620a92628f34618830c2),(4,p 0x21861418b1ac50c624a90628f34618830c2),(12,p 0x21861398b1ac50c624990628f34518828c2),(8,p 0x10c2d98c58c62888e628b24418820c2),(4,p 0x85b64c62c78c62891c318818c2),(2,p 0x85b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step37040 : Forces 17 181 13 [1,3,0,0,6,0,9,11,0,10,8,12,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step37041 : Forces 17 181 13 [1,3,0,0,6,0,9,11,0,10,8,0,12,0,5,2] [] Required := by
  refine priced 10006 [(226,p 0x8507350a0c590628d98940b49cb9462913c718838c2),(75,p 0x85073509cc58d628c96940b49c990628f2c518828c2),(551,p 0x850734f9ac58d628b96940a49c890628d2c518828c2),(226,p 0x2141cd3663165c94a078e628b1c318818c2),(25,p 0x84e734631825291a318a1c318818c2)] ?_
  decide +kernel

theorem step60204 : Forces 17 181 14 [1,3,0,0,6,0,9,11,0,10,8,0,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step60205 : Forces 17 181 14 [1,3,13,0,6,0,9,11,0,10,8,0,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step60206 : Forces 17 181 14 [1,3,0,13,6,0,9,11,0,10,8,0,0,12,5,2] [] Required := by
  refine collision 3 5 13 16 19 ?_
  decide +kernel

theorem step60207 : Forces 17 181 14 [1,3,0,0,6,13,9,11,0,10,8,0,0,12,5,2] [] Required := by
  refine collision 4 6 13 16 19 ?_
  decide +kernel

theorem step60208 : Forces 17 181 14 [1,3,0,0,6,0,9,11,13,10,8,0,0,12,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861398b1ac50c624a92628f2c518828c2),(513,p 0x85f358b18c50c624990628d2c518828c2),(256,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step60209 : Forces 17 181 14 [1,3,0,0,6,0,9,11,0,10,8,13,0,12,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(371,p 0x10a0d60d6acc96940a49c890628d2c518828c2),(370,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step60210 : Forces 17 181 14 [1,3,0,0,6,0,9,11,0,10,8,0,13,12,5,2] [] Required := by
  refine priced 9999 [(952,p 0x109cc58d628b96940b49c990628f2c518828c2),(477,p 0x18c6094a478c62891c318818c2)] ?_
  decide +kernel

theorem step37042 : Forces 17 181 13 [1,3,0,0,6,0,9,11,0,10,8,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step60204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60205⟩, step60206⟩, True.intro⟩, step60207⟩, True.intro⟩, True.intro⟩, step60208⟩, True.intro⟩, True.intro⟩, step60209⟩, step60210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18431 : Forces 17 181 12 [1,3,0,0,6,0,9,11,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step37035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37036⟩, step37037⟩, True.intro⟩, step37038⟩, True.intro⟩, True.intro⟩, step37039⟩, True.intro⟩, True.intro⟩, step37040⟩, step37041⟩, step37042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37043 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,10,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step60211 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,10,8,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step60212 : Forces 17 181 14 [1,3,12,13,6,0,9,0,11,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step60213 : Forces 17 181 14 [1,3,12,0,6,13,9,0,11,10,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(217,p 0x430c28316358a1ac4992d0714830a41478e41872083902),(218,p 0x430c28316358a18c4992d0714830941478c41862083102),(217,p 0x430c27316358a18c4972d0714830941478c41862083102),(870,p 0x42d98c6084202108)] ?_
  decide +kernel

theorem step60214 : Forces 17 181 14 [1,3,12,0,6,0,9,13,11,10,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(34,p 0x21861418b20c50e62463105ca31478e41872083902),(7,p 0x21861418b1ac50c624631054931478e41872083902),(195,p 0x21861418b1ac50c624631054931478c41862083102),(7,p 0x10c30a0c58d62863124c931478c41862083102),(430,p 0x10c309cc58d62863124c831478c41852082902),(27,p 0x10c309cc58d628631244831468c41852082902),(215,p 0x8616cd62c631444831458a41852082902),(116,p 0x85b318c1e318a),(21,p 0x85b318c1a318a),(197,p 0x216cc630318c),(21,p 0x84d6b4318c),(23,p 0x739c)] ?_
  decide +kernel

theorem step60215 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,10,8,13,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step76767 : Forces 17 181 15 [1,3,12,0,6,0,9,0,11,10,8,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76768 : Forces 17 181 15 [1,3,12,14,6,0,9,0,11,10,8,0,13,0,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step76769 : Forces 17 181 15 [1,3,12,0,6,14,9,0,11,10,8,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step76770 : Forces 17 181 15 [1,3,12,0,6,0,9,14,11,10,8,0,13,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x85073509cc58d628631254931468a41852082902),(370,p 0x42839a6cd62c631444831468a41852082902),(370,p 0x739c)] ?_
  decide +kernel

theorem step76771 : Forces 17 181 15 [1,3,12,0,6,0,9,0,11,10,8,14,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76772 : Forces 17 181 15 [1,3,12,0,6,0,9,0,11,10,8,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step60216 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,10,8,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step76767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76768⟩, True.intro⟩, step76769⟩, True.intro⟩, step76770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76771⟩, True.intro⟩, step76772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60217 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,10,8,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step37044 : Forces 17 181 13 [1,3,12,0,6,0,9,0,11,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60212⟩, True.intro⟩, step60213⟩, True.intro⟩, step60214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60215⟩, step60216⟩, step60217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37045 : Forces 17 181 13 [1,3,0,12,6,0,9,0,11,10,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step37046 : Forces 17 181 13 [1,3,0,0,6,12,9,0,11,10,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step37047 : Forces 17 181 13 [1,3,0,0,6,0,9,12,11,10,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step37048 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,10,8,12,0,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x86141ac20d58f6a86b5264c41ca9462913c718838c2),(132,p 0x430a0d60e6ac6b5464b41c990628f34518828c2),(263,p 0x430a0d60e6ac6b545ca41c990628f34518828c2),(131,p 0x430a0d60e6ac6b545ca41c990628d2c518828c2),(922,p 0xe73818c6)] ?_
  decide +kernel

theorem step60218 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,10,8,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76773 : Forces 17 181 15 [1,3,13,0,6,0,9,0,11,10,8,0,12,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76774 : Forces 17 181 15 [1,3,13,14,6,0,9,0,11,10,8,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step76775 : Forces 17 181 15 [1,3,13,0,6,14,9,0,11,10,8,0,12,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step76776 : Forces 17 181 15 [1,3,13,0,6,0,9,14,11,10,8,0,12,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x85073509cc58d628631254931468a41852082902),(370,p 0x42839a6cd62c631444831468a41852082902),(370,p 0x739c)] ?_
  decide +kernel

theorem step76777 : Forces 17 181 15 [1,3,13,0,6,0,9,0,11,10,8,14,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76778 : Forces 17 181 15 [1,3,13,0,6,0,9,0,11,10,8,0,12,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step60219 : Forces 17 181 14 [1,3,13,0,6,0,9,0,11,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step76773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76774⟩, True.intro⟩, step76775⟩, True.intro⟩, step76776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76777⟩, True.intro⟩, step76778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60220 : Forces 17 181 14 [1,3,0,13,6,0,9,0,11,10,8,0,12,0,5,2] [] Required := by
  refine priced 10004 [(81,p 0x42839a84e62c6b1431892e5a0e54931441883c718838c2),(806,p 0x42839a84e62c6b1431892e520e4c8314398834518828c2),(81,p 0x10a0e69b318b2a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step60221 : Forces 17 181 14 [1,3,0,0,6,13,9,0,11,10,8,0,12,0,5,2] [] Required := by
  refine priced 10003 [(38,p 0x42839a85062c8314418936620e2d061682913c718838c2),(526,p 0x42839a85062c731435892e5a0e2d061482913c718838c2),(413,p 0x42839a6cc62c89083891c318818c2)] ?_
  decide +kernel

theorem step60222 : Forces 17 181 14 [1,3,0,0,6,0,9,13,11,10,8,0,12,0,5,2] [] Required := by
  refine priced 10004 [(99,p 0x42839a85062c831439891ac40c61cb9662913c718838c2),(545,p 0x10a0e6a1398b1ac50c624990628f34518828c2),(445,p 0x850734d98c58c62888e628b24418820c2),(50,p 0x42839a6cc62c88e628b1c318818c2)] ?_
  decide +kernel

theorem step60223 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,10,8,13,12,0,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step60224 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,10,8,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step37049 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step60218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60219⟩, step60220⟩, True.intro⟩, step60221⟩, True.intro⟩, step60222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60223⟩, True.intro⟩, step60224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60225 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,10,8,0,0,12,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step60226 : Forces 17 181 14 [1,3,13,0,6,0,9,0,11,10,8,0,0,12,5,2] [] Required := by
  refine collision 0 3 13 15 17 ?_
  decide +kernel

theorem step60227 : Forces 17 181 14 [1,3,0,13,6,0,9,0,11,10,8,0,0,12,5,2] [] Required := by
  refine collision 3 5 13 16 19 ?_
  decide +kernel

theorem step60228 : Forces 17 181 14 [1,3,0,0,6,13,9,0,11,10,8,0,0,12,5,2] [] Required := by
  refine collision 4 6 13 16 19 ?_
  decide +kernel

theorem step60229 : Forces 17 181 14 [1,3,0,0,6,0,9,13,11,10,8,0,0,12,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861398b1ac50c624a92628f2c518828c2),(513,p 0x85f358b18c50c624990628d2c518828c2),(256,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step60230 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,10,8,13,0,12,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step60231 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,10,8,0,13,12,5,2] [] Required := by
  refine priced 10001 [(299,p 0x109cc58d62863125cb41c990628f34518828c2),(298,p 0x109cc58d62863125ca41c990628f2c518828c2),(149,p 0xf9ac58c62863125ca41c990628f2c518828c2),(747,p 0x3663164c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step37050 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,10,8,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step60225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60226⟩, step60227⟩, True.intro⟩, step60228⟩, True.intro⟩, step60229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60230⟩, step60231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18432 : Forces 17 181 12 [1,3,0,0,6,0,9,0,11,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step37043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37044⟩, step37045⟩, True.intro⟩, step37046⟩, True.intro⟩, step37047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37048⟩, step37049⟩, step37050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18433 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,10,8,11,0,0,5,2] [] Required := by
  refine priced 10001 [(307,p 0x10c2835841ab20d51b64c41ca9462913c718838c2),(122,p 0x10c2835839ab1ad51964b41c990628f34518828c2),(123,p 0x10c2835839ab1ad5195ca41c990628f34518828c2),(123,p 0x10c2835835ab1ad5195ca41c890628d2c518828c2),(61,p 0x86139ac1ad5995ca41c890628d2c518828c2),(430,p 0x109ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step37051 : Forces 17 181 13 [1,3,0,0,6,0,9,0,0,10,8,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51964b41ca92628f34618830c2),(4,p 0x10a0e6a1418b1ac5195cb41ca90628f34618830c2),(12,p 0x10a0e6a1398b1ac5195ca41c990628f34518828c2),(8,p 0x10a0e69b318b18c51754941c88e628b24418820c2),(4,p 0x10738c98c59544841c78c62891c318818c2),(2,p 0x41ce18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step60232 : Forces 17 181 14 [1,3,12,0,6,0,9,0,0,10,8,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step60233 : Forces 17 181 14 [1,3,12,13,6,0,9,0,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step60234 : Forces 17 181 14 [1,3,12,0,6,13,9,0,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830a41488e41872083902),(810,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step60235 : Forces 17 181 14 [1,3,12,0,6,0,9,13,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 9996 [(246,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(106,p 0x42839a84e62c6b1464b4a05a4e4c831478a41852082902),(88,p 0x42839a84e62c6b145cb4a0524e44831468a41852082902),(440,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(423,p 0x1ee7094a4318c)] ?_
  decide +kernel

theorem step76779 : Forces 17 181 15 [1,3,12,0,6,0,9,0,13,10,8,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76780 : Forces 17 181 15 [1,3,12,14,6,0,9,0,13,10,8,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step76781 : Forces 17 181 15 [1,3,12,0,6,14,9,0,13,10,8,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step76782 : Forces 17 181 15 [1,3,12,0,6,0,9,14,13,10,8,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step76783 : Forces 17 181 15 [1,3,12,0,6,0,9,0,13,10,8,14,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76784 : Forces 17 181 15 [1,3,12,0,6,0,9,0,13,10,8,0,11,14,5,2] [] Required := by
  refine priced 10002 [(217,p 0x84e62c6b1431892e5a0e4c831478a41852082902),(218,p 0x84e62c6b1431892e520e44831468a41852082902),(217,p 0x3a6b16318a2e520e44731468a41852082902),(1305,p 0x6cc62c990838f1cc5162106)] ?_
  decide +kernel

theorem step60236 : Forces 17 181 14 [1,3,12,0,6,0,9,0,13,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76780⟩, True.intro⟩, step76781⟩, True.intro⟩, step76782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76783⟩, True.intro⟩, step76784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60237 : Forces 17 181 14 [1,3,12,0,6,0,9,0,0,10,8,13,11,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step60238 : Forces 17 181 14 [1,3,12,0,6,0,9,0,0,10,8,0,11,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step37052 : Forces 17 181 13 [1,3,12,0,6,0,9,0,0,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step60232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60233⟩, True.intro⟩, step60234⟩, True.intro⟩, step60235⟩, step60236⟩, True.intro⟩, True.intro⟩, step60237⟩, True.intro⟩, step60238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37053 : Forces 17 181 13 [1,3,0,12,6,0,9,0,0,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step37054 : Forces 17 181 13 [1,3,0,0,6,12,9,0,0,10,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step37055 : Forces 17 181 13 [1,3,0,0,6,0,9,12,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 10006 [(226,p 0x8507350a0c590628d98940b49cb9462913c718838c2),(75,p 0x85073509cc58d628c96940b49c990628f2c518828c2),(551,p 0x850734f9ac58d628b96940a49c890628d2c518828c2),(226,p 0x2141cd3663165c94a078e628b1c318818c2),(25,p 0x84e734631825291a318a1c318818c2)] ?_
  decide +kernel

theorem step60239 : Forces 17 181 14 [1,3,0,0,6,0,9,0,12,10,8,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76785 : Forces 17 181 15 [1,3,13,0,6,0,9,0,12,10,8,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76786 : Forces 17 181 15 [1,3,13,14,6,0,9,0,12,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step76787 : Forces 17 181 15 [1,3,13,0,6,14,9,0,12,10,8,0,11,0,5,2] [] Required := by
  refine priced 10003 [(84,p 0x2141cd428316418a1cc4992d0716830a41488e41872083902),(334,p 0x2141cd428316398a1ac4992d0716830a41488e41872083902),(84,p 0x2141cd428316398a1ac4992d0714830a41478e41862083102),(84,p 0x2141cd427316358a18c497290712830841478c41852082902),(795,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step76788 : Forces 17 181 15 [1,3,13,0,6,0,9,14,12,10,8,0,11,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x85073509cc58d628631254931468a41852082902),(370,p 0x42839a6cd62c631444831468a41852082902),(370,p 0x739c)] ?_
  decide +kernel

theorem step76789 : Forces 17 181 15 [1,3,13,0,6,0,9,0,12,10,8,14,11,0,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step76790 : Forces 17 181 15 [1,3,13,0,6,0,9,0,12,10,8,0,11,14,5,2] [] Required := by
  refine collision 8 11 12 15 30 ?_
  decide +kernel

theorem step60240 : Forces 17 181 14 [1,3,13,0,6,0,9,0,12,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76786⟩, True.intro⟩, step76787⟩, True.intro⟩, step76788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76789⟩, True.intro⟩, step76790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60241 : Forces 17 181 14 [1,3,0,13,6,0,9,0,12,10,8,0,11,0,5,2] [] Required := by
  refine priced 10004 [(81,p 0x42839a84e62c6b1431892e5a0e54931441883c718838c2),(806,p 0x42839a84e62c6b1431892e520e4c8314398834518828c2),(81,p 0x10a0e69b318b2a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step60242 : Forces 17 181 14 [1,3,0,0,6,13,9,0,12,10,8,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step60243 : Forces 17 181 14 [1,3,0,0,6,0,9,13,12,10,8,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step60244 : Forces 17 181 14 [1,3,0,0,6,0,9,0,12,10,8,13,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step60245 : Forces 17 181 14 [1,3,0,0,6,0,9,0,12,10,8,0,11,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step37056 : Forces 17 181 13 [1,3,0,0,6,0,9,0,12,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step60239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60240⟩, step60241⟩, True.intro⟩, step60242⟩, True.intro⟩, step60243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60244⟩, True.intro⟩, step60245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37057 : Forces 17 181 13 [1,3,0,0,6,0,9,0,0,10,8,12,11,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x850734839841cb20e51b64b41ca9462913c718838c2),(205,p 0x42839a41cc20e5995cb41c992628f34618830c2),(48,p 0x42839a41cc1ee5995cb41c992628f34618830c2),(84,p 0x42839a41cc1ce5995cb41c992628f34518828c2),(312,p 0x2141cd20e6195ca41c890628d2c518828c2),(72,p 0x2141cd1ce6175ca41c890628d2c518828c2),(48,p 0x109ee6954c841c78e628b1c318818c2),(97,p 0x109ce6954c841c78e628b1c318818c2),(72,p 0x20e71521081a318a1c318818c2),(24,p 0x20e71321081a318a1c318818c2),(48,p 0x839c4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step37058 : Forces 17 181 13 [1,3,0,0,6,0,9,0,0,10,8,0,11,12,5,2] [] Required := by
  refine priced 5000 [(95,p 0x21418b20c51b64b41cb9462913c718838c2),(48,p 0x21418b1ac5195cb41c990628f34518828c2),(131,p 0x21398b1ac5175ca41c890628d2c518828c2),(107,p 0x1d358b18c5175ca41c890628d2c518828c2),(238,p 0xd98c5974c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step18434 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step37051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37052⟩, step37053⟩, True.intro⟩, step37054⟩, True.intro⟩, step37055⟩, step37056⟩, True.intro⟩, True.intro⟩, step37057⟩, True.intro⟩, step37058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18435 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step7689 : Forces 17 181 11 [1,3,0,0,6,0,9,0,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step18427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18428⟩, step18429⟩, True.intro⟩, step18430⟩, True.intro⟩, step18431⟩, step18432⟩, True.intro⟩, True.intro⟩, step18433⟩, step18434⟩, step18435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7690 : Forces 17 181 11 [1,3,0,0,6,0,9,0,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 10005 [(233,p 0x218506b083567db64c41ca9262913c718838c2),(232,p 0x218506b083566d964c41c992628f34618830c2),(116,p 0x218506b083566d964b41c990628f34518828c2),(117,p 0x218506b073566d95ca41c990628f34518828c2),(465,p 0x426b5a55321080c63091c318818c2)] ?_
  decide +kernel

end Pure17L181
