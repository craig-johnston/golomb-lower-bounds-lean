import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18238 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41ca92628f34618830c2),(4,p 0x21861418b1ac5195cb41ca90628f34618830c2),(12,p 0x21861398b1ac5195ca41c990628f34518828c2),(8,p 0x2185b318b18c51754941c88e628b24418820c2),(4,p 0x10b6c98c59544841c78c62891c318818c2),(2,p 0x42d98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step36704 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,8,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step36705 : Forces 17 181 13 [1,3,11,12,6,0,9,0,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step36706 : Forces 17 181 13 [1,3,11,0,6,12,9,0,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step36707 : Forces 17 181 13 [1,3,11,0,6,0,9,12,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step36708 : Forces 17 181 13 [1,3,11,0,6,0,9,0,12,8,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(61,p 0x86185062c83143589325a0e5ca31488e41872083902),(184,p 0x86185062c83143589325a0e54a31478e41872083902),(614,p 0x86174d62c6b1431892e520e44831468a41852082902),(491,p 0x216cc63042103463142108),(184,p 0x42d98c608420318c)] ?_
  decide +kernel

theorem step36709 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,8,10,12,0,0,5,2] [] Required := by
  refine priced 10001 [(367,p 0x86141ac20d5906a8db2620e54a31488e41872083902),(183,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(184,p 0x4309cd60d6accae520e44831468a41852082902),(459,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step59869 : Forces 17 181 14 [1,3,11,0,6,0,9,0,0,8,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step59870 : Forces 17 181 14 [1,3,11,13,6,0,9,0,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step59871 : Forces 17 181 14 [1,3,11,0,6,13,9,0,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830a41488e41872083902),(810,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step59872 : Forces 17 181 14 [1,3,11,0,6,0,9,13,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 9999 [(261,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(83,p 0x42839a84e62c6b1464b4a05a4e4c831468a41852082902),(404,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(131,p 0x42839a74d62c63145cb4a0524e44831468a41852082902),(368,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step59873 : Forces 17 181 14 [1,3,11,0,6,0,9,0,13,8,10,0,12,0,5,2] [] Required := by
  refine priced 10004 [(328,p 0x42839a85062c83143589325a0e5ca31488e41872083902),(82,p 0x42839a84d62c6b1431892e520e44831468a41852082902),(410,p 0x42839a74d62c6b1431892e520e44831468a41852082902),(1475,p 0x739c)] ?_
  decide +kernel

theorem step59874 : Forces 17 181 14 [1,3,11,0,6,0,9,0,0,8,10,13,12,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step59875 : Forces 17 181 14 [1,3,11,0,6,0,9,0,0,8,10,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step36710 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,8,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step59869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59870⟩, True.intro⟩, step59871⟩, True.intro⟩, step59872⟩, step59873⟩, True.intro⟩, True.intro⟩, step59874⟩, True.intro⟩, step59875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36711 : Forces 17 181 13 [1,3,11,0,6,0,9,0,0,8,10,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step18239 : Forces 17 181 12 [1,3,11,0,6,0,9,0,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36705⟩, True.intro⟩, step36706⟩, True.intro⟩, step36707⟩, step36708⟩, True.intro⟩, True.intro⟩, step36709⟩, step36710⟩, step36711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18240 : Forces 17 181 12 [1,3,0,11,6,0,9,0,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(39,p 0x10c30a0c58d628cae5a0e54931441883c718838c2),(39,p 0x10c30a0c58d628cae5a0e548314398834618830c2),(39,p 0x10c309cc58d628cae5a0e548314398834618830c2),(78,p 0x10c309cc58d628cae5a0e4c8314398834518828c2),(625,p 0x10c309cc58d628cae520e4c8314398834518828c2),(39,p 0x10c2d9ac58c628cae520e4c8314398834518828c2),(78,p 0x10c2d98c58c628cae520e44831439882c518828c2),(40,p 0x10c2d98c58c628cae520e44731431882c518828c2)] ?_
  decide +kernel

theorem step18241 : Forces 17 181 12 [1,3,0,0,6,11,9,0,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(66,p 0x10c30a0c590628eb25a0e2d0616829344818840c2),(166,p 0x10c30a0c590628eb25a0e2d061682913c718838c2),(67,p 0x10c30a0c590628db25a0e2d061682913c718838c2),(33,p 0x10c30a0c58d628cae5a0e2d061482913c718838c2),(232,p 0x10c30a0c58d628cae5a0e290610828f34618830c2),(33,p 0x10c309ec58d628cae5a0e290610828f34618830c2),(100,p 0x85d318c2a890838b1c318818c2),(447,p 0x216cc63099084091c318818c2)] ?_
  decide +kernel

theorem step18242 : Forces 17 181 12 [1,3,0,0,6,0,9,11,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(284,p 0x10c30a0c590628d98940c49cb9462913c718838c2),(35,p 0x10c309cc58d628c96940b49c990628f2c518828c2),(272,p 0x10c309ac58d628b96940a49c890628d2c518828c2),(260,p 0x10c2e9ac58c628b96940a49c890628d2c518828c2),(36,p 0x42e98c60a4a478c62891c318818c2),(177,p 0x42d98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step36712 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,8,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41ca92628f34618830c2),(4,p 0x10c30a0c58d62863125cb41ca90628f34618830c2),(12,p 0x10c309cc58d62863125ca41c990628f34518828c2),(8,p 0x8616cc62c631454941c88e628b24418820c2),(4,p 0x42db2631644841c78c62891c318818c2),(2,p 0x10b6631821080c63091c318818c2)] ?_
  decide +kernel

theorem step59876 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,8,10,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step59877 : Forces 17 181 14 [1,3,12,13,6,0,9,0,11,8,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step59878 : Forces 17 181 14 [1,3,12,0,6,13,9,0,11,8,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step59879 : Forces 17 181 14 [1,3,12,0,6,0,9,13,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10c309ac58d62863124c831468c41852082902),(527,p 0x86174d62c631444831468a41852082902),(1052,p 0x1d6cc630318c),(527,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step59880 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,8,10,13,0,0,5,2] [] Required := by
  refine priced 10005 [(154,p 0x430a0d6106ac835439a932620e54a31488e41872083902),(154,p 0x430a0d6106ac835439a932620e54a31478e41872083902),(154,p 0x430a0d6106ac735435a932620e54a31478e41872083902),(307,p 0x10c2735835ab2e520e44731458a41852082902),(923,p 0x739c)] ?_
  decide +kernel

theorem step76672 : Forces 17 181 15 [1,3,12,0,6,0,9,0,11,8,10,0,13,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76673 : Forces 17 181 15 [1,3,12,14,6,0,9,0,11,8,10,0,13,0,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step76674 : Forces 17 181 15 [1,3,12,0,6,14,9,0,11,8,10,0,13,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step76675 : Forces 17 181 15 [1,3,12,0,6,0,9,14,11,8,10,0,13,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76676 : Forces 17 181 15 [1,3,12,0,6,0,9,0,11,8,10,14,13,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76677 : Forces 17 181 15 [1,3,12,0,6,0,9,0,11,8,10,0,13,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step59881 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,8,10,0,13,0,5,2] [] Required := by
  refine splitGap ?_ step76672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76673⟩, True.intro⟩, step76674⟩, True.intro⟩, step76675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76676⟩, True.intro⟩, step76677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59882 : Forces 17 181 14 [1,3,12,0,6,0,9,0,11,8,10,0,0,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step36713 : Forces 17 181 13 [1,3,12,0,6,0,9,0,11,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59877⟩, True.intro⟩, step59878⟩, True.intro⟩, step59879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59880⟩, step59881⟩, step59882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36714 : Forces 17 181 13 [1,3,0,12,6,0,9,0,11,8,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step36715 : Forces 17 181 13 [1,3,0,0,6,12,9,0,11,8,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step36716 : Forces 17 181 13 [1,3,0,0,6,0,9,12,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c48c620a92628f34618830c2),(4,p 0x21861418b1ac50c624a90628f34618830c2),(12,p 0x21861398b1ac50c624990628f34518828c2),(8,p 0x10c2d98c58c62888e628b24418820c2),(4,p 0x85b64c62c78c62891c318818c2),(2,p 0x85b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step36717 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,8,10,12,0,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x86141ac20d58f6a86b5264c41ca9462913c718838c2),(132,p 0x430a0d60e6ac6b5464b41c990628f34518828c2),(263,p 0x430a0d60e6ac6b545ca41c990628f34518828c2),(131,p 0x430a0d60e6ac6b545ca41c990628d2c518828c2),(922,p 0xe73818c6)] ?_
  decide +kernel

theorem step59883 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,8,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631264b41ca92628f34618830c2),(4,p 0x8507350a0c58d62863125cb41ca90628f34618830c2),(12,p 0x85073509cc58d62863125ca41c990628f34518828c2),(8,p 0x42839a6cc62c631454941c88e628b24418820c2),(4,p 0x41ce32631644841c78c62891c318818c2),(2,p 0x10738631821080c63091c318818c2)] ?_
  decide +kernel

theorem step76678 : Forces 17 181 15 [1,3,13,0,6,0,9,0,11,8,10,0,12,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76679 : Forces 17 181 15 [1,3,13,14,6,0,9,0,11,8,10,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step76680 : Forces 17 181 15 [1,3,13,0,6,14,9,0,11,8,10,0,12,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step76681 : Forces 17 181 15 [1,3,13,0,6,0,9,14,11,8,10,0,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step76682 : Forces 17 181 15 [1,3,13,0,6,0,9,0,11,8,10,14,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76683 : Forces 17 181 15 [1,3,13,0,6,0,9,0,11,8,10,0,12,14,5,2] [] Required := by
  refine collision 8 10 13 15 19 ?_
  decide +kernel

theorem step59884 : Forces 17 181 14 [1,3,13,0,6,0,9,0,11,8,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step76678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76679⟩, True.intro⟩, step76680⟩, True.intro⟩, step76681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76682⟩, True.intro⟩, step76683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59885 : Forces 17 181 14 [1,3,0,13,6,0,9,0,11,8,10,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step59886 : Forces 17 181 14 [1,3,0,0,6,13,9,0,11,8,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step59887 : Forces 17 181 14 [1,3,0,0,6,0,9,13,11,8,10,0,12,0,5,2] [] Required := by
  refine priced 10004 [(99,p 0x42839a85062c831439891ac40c61cb9662913c718838c2),(545,p 0x10a0e6a1398b1ac50c624990628f34518828c2),(445,p 0x850734d98c58c62888e628b24418820c2),(50,p 0x42839a6cc62c88e628b1c318818c2)] ?_
  decide +kernel

theorem step59888 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,8,10,13,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664b41ca92628f34618830c2),(4,p 0x10a0e69073083965cb41ca90628f34618830c2),(12,p 0x10a0e69073073965ca41c990628f34518828c2),(8,p 0x42839a54941c88e628b24418820c2),(4,p 0x839c44841c78c62891c318818c2),(2,p 0x839c21080c63091c318818c2)] ?_
  decide +kernel

theorem step59889 : Forces 17 181 14 [1,3,0,0,6,0,9,0,11,8,10,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step36718 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,8,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step59883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59884⟩, step59885⟩, True.intro⟩, step59886⟩, True.intro⟩, step59887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59888⟩, True.intro⟩, step59889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36719 : Forces 17 181 13 [1,3,0,0,6,0,9,0,11,8,10,0,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step18243 : Forces 17 181 12 [1,3,0,0,6,0,9,0,11,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36713⟩, step36714⟩, True.intro⟩, step36715⟩, True.intro⟩, step36716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36717⟩, step36718⟩, step36719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18244 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10001 [(307,p 0x10c2835841ab20d51b64c41ca9462913c718838c2),(122,p 0x10c2835839ab1ad51964b41c990628f34518828c2),(123,p 0x10c2835839ab1ad5195ca41c990628f34518828c2),(123,p 0x10c2835835ab1ad5195ca41c890628d2c518828c2),(61,p 0x86139ac1ad5995ca41c890628d2c518828c2),(430,p 0x109ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step36720 : Forces 17 181 13 [1,3,0,0,6,0,9,0,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51964b41ca92628f34618830c2),(4,p 0x10a0e6a1418b1ac5195cb41ca90628f34618830c2),(12,p 0x10a0e6a1398b1ac5195ca41c990628f34518828c2),(8,p 0x10a0e69b318b18c51754941c88e628b24418820c2),(4,p 0x10738c98c59544841c78c62891c318818c2),(2,p 0x41ce18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step59890 : Forces 17 181 14 [1,3,12,0,6,0,9,0,0,8,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step59891 : Forces 17 181 14 [1,3,12,13,6,0,9,0,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step59892 : Forces 17 181 14 [1,3,12,0,6,13,9,0,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x42839a85062c7b146d92d0716830a41488e41872083902),(810,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step59893 : Forces 17 181 14 [1,3,12,0,6,0,9,13,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(261,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(83,p 0x42839a84e62c6b1464b4a05a4e4c831468a41852082902),(404,p 0x42839a7cd62c6b145cb4a0524e44831468a41852082902),(131,p 0x42839a74d62c63145cb4a0524e44831468a41852082902),(368,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step76684 : Forces 17 181 15 [1,3,12,0,6,0,9,0,13,8,10,0,11,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step76685 : Forces 17 181 15 [1,3,12,14,6,0,9,0,13,8,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step76686 : Forces 17 181 15 [1,3,12,0,6,14,9,0,13,8,10,0,11,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x2141cd428316418a1ac4992d0716830b41488e41872083902),(161,p 0x2141cd428316398a1ac4972d0716830a41488e41872083902),(161,p 0x2141cd427316358a18c497290712830841478c41852082902)] ?_
  decide +kernel

theorem step76687 : Forces 17 181 15 [1,3,12,0,6,0,9,14,13,8,10,0,11,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x85073509cc58d62863124c831478c41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step76688 : Forces 17 181 15 [1,3,12,0,6,0,9,0,13,8,10,14,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step76689 : Forces 17 181 15 [1,3,12,0,6,0,9,0,13,8,10,0,11,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step59894 : Forces 17 181 14 [1,3,12,0,6,0,9,0,13,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step76684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76685⟩, True.intro⟩, step76686⟩, True.intro⟩, step76687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76688⟩, True.intro⟩, step76689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59895 : Forces 17 181 14 [1,3,12,0,6,0,9,0,0,8,10,13,11,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x42839a41cc20e590728db25a0e54a31488e41872083902),(205,p 0x2141cd20e61072ccae5a0e4c931478c41862083102),(48,p 0x2141cd20e60f72ccae5a0e4c931478c41862083102),(84,p 0x2141cd20e60e72ccae5a0e4c931478c41852082902),(312,p 0x10a0e690730cae520e44831468a41852082902),(72,p 0x10a0e68e730bae520e44831468a41852082902),(48,p 0x84f734aa6420e3c73142908),(97,p 0x84e734aa6420e3c73142908),(72,p 0x20e71521081a318a),(24,p 0x20e71321081a318a),(48,p 0x839c4c8420318c)] ?_
  decide +kernel

theorem step59896 : Forces 17 181 14 [1,3,12,0,6,0,9,0,0,8,10,0,11,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step36721 : Forces 17 181 13 [1,3,12,0,6,0,9,0,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step59890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59891⟩, True.intro⟩, step59892⟩, True.intro⟩, step59893⟩, step59894⟩, True.intro⟩, True.intro⟩, step59895⟩, True.intro⟩, step59896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36722 : Forces 17 181 13 [1,3,0,12,6,0,9,0,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step36723 : Forces 17 181 13 [1,3,0,0,6,12,9,0,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step36724 : Forces 17 181 13 [1,3,0,0,6,0,9,12,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(167,p 0x8507350a0c590628d98940b49cb9462913c718838c2),(648,p 0x85073509cc58d628b96940b49c990628f2c518828c2),(55,p 0x850734e9ac58c628b96940a49c890628d2c518828c2),(56,p 0x2141cd3263165494a078e628b1c318818c2),(74,p 0x2139cd18c6094a478c62891c318818c2)] ?_
  decide +kernel

theorem step36725 : Forces 17 181 13 [1,3,0,0,6,0,9,0,12,8,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(247,p 0x8507350a0c5906286b1264b41cb9462913c718838c2),(420,p 0x850734f9ac58d62863125ca41c890628d2c518828c2),(123,p 0x42839a74d62c63145ca41c88e628d2c518828c2),(222,p 0x2141cd3663164c841c78e628b24318818c2),(124,p 0x2141cd3663164c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step36726 : Forces 17 181 13 [1,3,0,0,6,0,9,0,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 10001 [(120,p 0x850734839841cb20e51b64b41ca9462913c718838c2),(205,p 0x42839a41cc20e5995cb41c992628f34618830c2),(48,p 0x42839a41cc1ee5995cb41c992628f34618830c2),(84,p 0x42839a41cc1ce5995cb41c992628f34518828c2),(312,p 0x2141cd20e6195ca41c890628d2c518828c2),(72,p 0x2141cd1ce6175ca41c890628d2c518828c2),(48,p 0x109ee6954c841c78e628b1c318818c2),(97,p 0x109ce6954c841c78e628b1c318818c2),(72,p 0x20e71521081a318a1c318818c2),(24,p 0x20e71321081a318a1c318818c2),(48,p 0x839c4c8420318c1c318818c2)] ?_
  decide +kernel

theorem step36727 : Forces 17 181 13 [1,3,0,0,6,0,9,0,0,8,10,0,11,12,5,2] [] Required := by
  refine priced 10002 [(182,p 0x21418b20c51b64b41ca9462913c718838c2),(545,p 0x21398b1ac5195ca41c890628f2c518828c2),(728,p 0x18c6154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step18245 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step36720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36721⟩, step36722⟩, True.intro⟩, step36723⟩, True.intro⟩, step36724⟩, step36725⟩, True.intro⟩, True.intro⟩, step36726⟩, True.intro⟩, step36727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18246 : Forces 17 181 12 [1,3,0,0,6,0,9,0,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step7619 : Forces 17 181 11 [1,3,0,0,6,0,9,0,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step18238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18239⟩, step18240⟩, True.intro⟩, step18241⟩, True.intro⟩, step18242⟩, step18243⟩, True.intro⟩, True.intro⟩, step18244⟩, step18245⟩, step18246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7620 : Forces 17 181 11 [1,3,0,0,6,0,9,0,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 357 [(11,p 0x218506b10a0b51b64c41ca9462913c718838c2),(2,p 0x218506b0d98b5195ca41c992628f2c518828c2),(6,p 0x218506b0d98b5195ca41c890628f2c518828c2),(4,p 0x218506b0d98b5195ca41c890628d2c518828c2),(6,p 0x218506b0d98b51954a41c890628d2c518828c2),(8,p 0x84d6b45ad64c8420318c1c318818c2),(2,p 0x107385ad64c8420318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
