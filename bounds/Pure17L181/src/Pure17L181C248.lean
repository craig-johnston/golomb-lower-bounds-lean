import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18400 : Forces 17 181 12 [1,3,10,0,6,0,9,0,0,0,8,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36cb25a0e54931478c41862083102),(4,p 0x21861418b36cae5a0e54831478c41862083102),(12,p 0x21861398b36cae520e4c831478c41852082902),(8,p 0x2185b318b32baa4a0e44731458841842082102),(4,p 0x216d9318b2eaa2420e3c63142108),(2,p 0x85b318c2a99084063182108)] ?_
  decide +kernel

theorem step18401 : Forces 17 181 12 [1,3,10,11,6,0,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b6592d072a498a1cc40c61863083182),(4,p 0x10c30a0c59b6572d072a418a1cc40c61863083182),(12,p 0x430c273166d95ca41c99062873103186),(8,p 0x10c2d98c5995d5250722398a),(4,p 0x10b6c98c59755121071e318a),(2,p 0x42d98c6154c8420318c)] ?_
  decide +kernel

theorem step18402 : Forces 17 181 12 [1,3,10,0,6,11,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10005 [(167,p 0x10c30a0c59b6d92d0716830a41488e41872083902),(166,p 0x10c30a0c59b6572d0714830941478c41862083102),(334,p 0x10c30a0c59b6572d0714830841478c41862083102),(333,p 0x42db263165d544841c2108),(333,p 0x42d98c6154c84202108)] ?_
  decide +kernel

theorem step36963 : Forces 17 181 13 [1,3,10,0,6,0,9,11,0,0,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e54931478c41862083102),(4,p 0x10c30a0c59b64b4a05a4e54831478c41862083102),(12,p 0x10c309cc59b64b4a0524e4c831478c41852082902),(8,p 0x10c2d98c5995ca4a04a4e44731458841842082102),(4,p 0x216d9318b2e52523c63142108),(2,p 0x216cc630a9294863182108)] ?_
  decide +kernel

theorem step36964 : Forces 17 181 13 [1,3,10,12,6,0,9,11,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cdb262502d272a498a1cc40c61863083182),(4,p 0x86185062cdb25a502d272a418a1cc40c61863083182),(12,p 0x21861398b36c96940a49c99062873103186),(8,p 0x8616cc62ccae5250252722398a),(4,p 0x10b6c98c59729291e318a),(2,p 0x10b663185494a4318c)] ?_
  decide +kernel

theorem step36965 : Forces 17 181 13 [1,3,10,0,6,12,9,11,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10006 [(44,p 0x86185062cdb262502d2716930a49499041882084102),(393,p 0x86185062cdb262502d2714930949478c41862083102),(43,p 0x86185062cdb25a502d2714930949478c41862083102),(175,p 0x430c283166d92d2816938a49878c41862083102),(44,p 0x430c273166d92d2816938a49878c41862083102),(567,p 0x10b663185494a42108)] ?_
  decide +kernel

theorem step36966 : Forces 17 181 13 [1,3,10,0,6,0,9,11,12,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(267,p 0x86185062cd98a48c5205a8e54931478c41862083102),(266,p 0x86184f62cd98a48b5205a8e4c931478c41852082902),(134,p 0x86184e62cd98a48b5205a8e4c931468a41852082902),(266,p 0x86174d62cc96a48b520528e4c831468a41852082902),(667,p 0x739c)] ?_
  decide +kernel

theorem step36967 : Forces 17 181 13 [1,3,10,0,6,0,9,11,0,12,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step36968 : Forces 17 181 13 [1,3,10,0,6,0,9,11,0,0,8,12,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step36969 : Forces 17 181 13 [1,3,10,0,6,0,9,11,0,0,8,0,12,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x8507350a0c59b64b4a05a4e4c931478c41862083102),(1,p 0x39ce2a4a52)] ?_
  decide +kernel

theorem step36970 : Forces 17 181 13 [1,3,10,0,6,0,9,11,0,0,8,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step18403 : Forces 17 181 12 [1,3,10,0,6,0,9,11,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36964⟩, True.intro⟩, step36965⟩, True.intro⟩, True.intro⟩, step36966⟩, step36967⟩, True.intro⟩, step36968⟩, step36969⟩, step36970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36971 : Forces 17 181 13 [1,3,10,0,6,0,9,0,11,0,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step36972 : Forces 17 181 13 [1,3,10,12,6,0,9,0,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step36973 : Forces 17 181 13 [1,3,10,0,6,12,9,0,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 9996 [(127,p 0x86185062cd9aa4992d0716830a41488e41872083902),(190,p 0x86185062cd98a4992d0714830941478c41862083102),(127,p 0x86185062cd98a4972d0714830941478c41862083102),(254,p 0x86185062cd98a4972d0714830841478c41862083102),(64,p 0x216d9318b2e529244841c2108),(349,p 0x85b318c14a5084202108),(381,p 0x74d6b45294)] ?_
  decide +kernel

theorem step36974 : Forces 17 181 13 [1,3,10,0,6,0,9,12,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(267,p 0x86185062cd98a48c5205a8e54931478c41862083102),(266,p 0x86184f62cd98a48b5205a8e4c931478c41852082902),(134,p 0x86184e62cd98a48b5205a8e4c931468a41852082902),(266,p 0x86174d62cc96a48b520528e4c831468a41852082902),(667,p 0x739c)] ?_
  decide +kernel

theorem step96158 : Forces 17 181 16 [1,3,10,0,6,0,9,0,11,12,8,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step96159 : Forces 17 181 16 [1,3,10,15,6,0,9,0,11,12,8,0,0,0,5,2] [] Required := by
  refine collision 2 5 8 11 31 ?_
  decide +kernel

theorem step96160 : Forces 17 181 16 [1,3,10,0,6,15,9,0,11,12,8,0,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x430c28316358a1ac4992d0714830a41478e41872083902),(555,p 0x42db2631644841c2108),(556,p 0x42d98c6084202108)] ?_
  decide +kernel

theorem step96161 : Forces 17 181 16 [1,3,10,0,6,0,9,15,11,12,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(127,p 0x430c28316418a1ac48c620630e5ca31488e41872083902),(510,p 0x10c2f9ac58d62863124c831468a41852082902),(318,p 0x10c2e9ac58c628631244831468a41852082902),(383,p 0x42db263163c63142108),(637,p 0x3a6b5a)] ?_
  decide +kernel

theorem step96162 : Forces 17 181 16 [1,3,10,0,6,0,9,0,11,12,8,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step121161 : Forces 17 181 17 [1,3,10,0,6,0,9,0,11,12,8,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step121162 : Forces 17 181 17 [1,3,10,16,6,0,9,0,11,12,8,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step121163 : Forces 17 181 17 [1,3,10,0,6,16,9,0,11,12,8,0,15,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step121164 : Forces 17 181 17 [1,3,10,0,6,0,9,16,11,12,8,0,15,0,5,2] [] Required := by
  refine priced 10004 [(274,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(365,p 0x85073509ac58d62863124c831468a41852082902),(229,p 0x42839a6cd62c631444831468a41852082902)] ?_
  decide +kernel

theorem step121165 : Forces 17 181 17 [1,3,10,0,6,0,9,0,11,12,8,16,15,0,5,2] [] Required := by
  refine collision 8 11 11 13 31 ?_
  decide +kernel

theorem step121166 : Forces 17 181 17 [1,3,10,0,6,0,9,0,11,12,8,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step96163 : Forces 17 181 16 [1,3,10,0,6,0,9,0,11,12,8,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step121161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121162⟩, True.intro⟩, step121163⟩, True.intro⟩, step121164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121165⟩, True.intro⟩, step121166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96164 : Forces 17 181 16 [1,3,10,0,6,0,9,0,11,12,8,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 15 20 ?_
  decide +kernel

theorem step76742 : Forces 17 181 15 [1,3,10,0,6,0,9,0,11,12,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96159⟩, True.intro⟩, step96160⟩, True.intro⟩, step96161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96162⟩, step96163⟩, step96164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60131 : Forces 17 181 14 [1,3,10,0,6,0,9,0,11,12,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76742
  decide +kernel

theorem step36975 : Forces 17 181 13 [1,3,10,0,6,0,9,0,11,12,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step60131
  decide +kernel

theorem step36976 : Forces 17 181 13 [1,3,10,0,6,0,9,0,11,0,8,12,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86141ac20d59b3149325a0e4c931478c41862083102),(1,p 0xe7385294)] ?_
  decide +kernel

theorem step36977 : Forces 17 181 13 [1,3,10,0,6,0,9,0,11,0,8,0,12,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x8507350a0c59b31492e5a0e4c931478c41862083102),(416,p 0x85073509cc59b31492e5a0e4c931478c41852082902),(834,p 0xe7385294)] ?_
  decide +kernel

theorem step36978 : Forces 17 181 13 [1,3,10,0,6,0,9,0,11,0,8,0,0,12,5,2] [] Required := by
  refine priced 9998 [(333,p 0x430a0c59b31492e5a0e4c931478e41862083102),(667,p 0x42d9ac5992d492a4a0e44731458a41852082902),(1667,p 0x1b318c14a508420318c),(333,p 0x318c14a508420318c),(333,p 0xc6305294)] ?_
  decide +kernel

theorem step18404 : Forces 17 181 12 [1,3,10,0,6,0,9,0,11,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36972⟩, True.intro⟩, step36973⟩, True.intro⟩, step36974⟩, True.intro⟩, step36975⟩, True.intro⟩, step36976⟩, step36977⟩, step36978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36979 : Forces 17 181 13 [1,3,10,0,6,0,9,0,0,11,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step36980 : Forces 17 181 13 [1,3,10,12,6,0,9,0,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step36981 : Forces 17 181 13 [1,3,10,0,6,12,9,0,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 9999 [(215,p 0x86185062c6b146d72d0716830a41488e41872083902),(430,p 0x86185062c6b146572d0714830841478c41862083102),(645,p 0x10b6c98c59544841c2108),(108,p 0x10b663184c84202108)] ?_
  decide +kernel

theorem step36982 : Forces 17 181 13 [1,3,10,0,6,0,9,12,0,11,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step96165 : Forces 17 181 16 [1,3,10,0,6,0,9,0,12,11,8,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step96166 : Forces 17 181 16 [1,3,10,15,6,0,9,0,12,11,8,0,0,0,5,2] [] Required := by
  refine collision 2 5 8 11 31 ?_
  decide +kernel

theorem step96167 : Forces 17 181 16 [1,3,10,0,6,15,9,0,12,11,8,0,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x430c28316358a1ac4992d0714830a41478e41872083902),(555,p 0x42db2631644841c2108),(556,p 0x42d98c6084202108)] ?_
  decide +kernel

theorem step96168 : Forces 17 181 16 [1,3,10,0,6,0,9,15,12,11,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(127,p 0x430c28316418a1ac48c620630e5ca31488e41872083902),(510,p 0x10c2f9ac58d62863124c831468a41852082902),(318,p 0x10c2e9ac58c628631244831468a41852082902),(383,p 0x42db263163c63142108),(637,p 0x3a6b5a)] ?_
  decide +kernel

theorem step96169 : Forces 17 181 16 [1,3,10,0,6,0,9,0,12,11,8,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step121167 : Forces 17 181 17 [1,3,10,0,6,0,9,0,12,11,8,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step121168 : Forces 17 181 17 [1,3,10,16,6,0,9,0,12,11,8,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d072a498a1cc40c61863083182),(4,p 0x2141cd428316358a18c4972d072a418a1cc40c61863083182),(12,p 0x85073509cc58d62863125ca41c99062873103186),(8,p 0x10a0e69b318b18c515250722398a),(4,p 0x10738c98c59121071e318a),(2,p 0x41ce18c608420318c)] ?_
  decide +kernel

theorem step121169 : Forces 17 181 17 [1,3,10,0,6,16,9,0,12,11,8,0,15,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step121170 : Forces 17 181 17 [1,3,10,0,6,0,9,16,12,11,8,0,15,0,5,2] [] Required := by
  refine priced 10004 [(274,p 0x2141cd428316418a1ac48c620630e5ca31488e41872083902),(365,p 0x85073509ac58d62863124c831468a41852082902),(229,p 0x42839a6cd62c631444831468a41852082902)] ?_
  decide +kernel

theorem step121171 : Forces 17 181 17 [1,3,10,0,6,0,9,0,12,11,8,16,15,0,5,2] [] Required := by
  refine collision 8 11 11 13 31 ?_
  decide +kernel

theorem step121172 : Forces 17 181 17 [1,3,10,0,6,0,9,0,12,11,8,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step96170 : Forces 17 181 16 [1,3,10,0,6,0,9,0,12,11,8,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step121167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121168⟩, True.intro⟩, step121169⟩, True.intro⟩, step121170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121171⟩, True.intro⟩, step121172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121173 : Forces 17 181 17 [1,3,10,0,6,0,9,0,12,11,8,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step121174 : Forces 17 181 17 [1,3,10,16,6,0,9,0,12,11,8,0,0,15,5,2] [] Required := by
  refine collision 3 5 13 16 22 ?_
  decide +kernel

theorem step121175 : Forces 17 181 17 [1,3,10,0,6,16,9,0,12,11,8,0,0,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step121176 : Forces 17 181 17 [1,3,10,0,6,0,9,16,12,11,8,0,0,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x42e9ac58c628631244831468a41852082902),(2,p 0x6cc630318c)] ?_
  decide +kernel

theorem step121177 : Forces 17 181 17 [1,3,10,0,6,0,9,0,12,11,8,16,0,15,5,2] [] Required := by
  refine priced 9999 [(78,p 0x10a0d6106ac835435a932620e5ca31488e41872083902),(469,p 0x10a0d6106ac735435a9325a0e54931478e41862083102),(234,p 0x42735835ab2e520e44731468a41852082902)] ?_
  decide +kernel

theorem step121178 : Forces 17 181 17 [1,3,10,0,6,0,9,0,12,11,8,0,16,15,5,2] [] Required := by
  refine collision 8 11 12 14 31 ?_
  decide +kernel

theorem step96171 : Forces 17 181 16 [1,3,10,0,6,0,9,0,12,11,8,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step121173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121174⟩, True.intro⟩, step121175⟩, True.intro⟩, step121176⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121177⟩, step121178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76743 : Forces 17 181 15 [1,3,10,0,6,0,9,0,12,11,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step96165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96166⟩, True.intro⟩, step96167⟩, True.intro⟩, step96168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96169⟩, step96170⟩, step96171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60132 : Forces 17 181 14 [1,3,10,0,6,0,9,0,12,11,8,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76743
  decide +kernel

theorem step36983 : Forces 17 181 13 [1,3,10,0,6,0,9,0,12,11,8,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step60132
  decide +kernel

theorem step36984 : Forces 17 181 13 [1,3,10,0,6,0,9,0,0,11,8,12,0,0,5,2] [] Required := by
  refine priced 10001 [(367,p 0x86141ac20d5906a8db2620e54a31488e41872083902),(183,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(184,p 0x4309cd60d6accae520e44831468a41852082902),(459,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step96172 : Forces 17 181 16 [1,3,10,0,6,0,9,0,0,11,8,0,12,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step96173 : Forces 17 181 16 [1,3,10,15,6,0,9,0,0,11,8,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step96174 : Forces 17 181 16 [1,3,10,0,6,15,9,0,0,11,8,0,12,0,5,2] [] Required := by
  refine priced 9997 [(392,p 0x42839a85062c83146d92d0714830a41488e41872083902),(196,p 0x42839a85062c73146d72d0714830a41488e41872083902),(785,p 0x39ce264210)] ?_
  decide +kernel

theorem step121179 : Forces 17 181 17 [1,3,10,0,6,0,9,15,0,11,8,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x42839a6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x839c64c62c52523c63142108),(2,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step121180 : Forces 17 181 17 [1,3,10,16,6,0,9,15,0,11,8,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d272a498a1cc40c61863083182),(4,p 0x2141cd428316358a325a502d272a418a1cc40c61863083182),(12,p 0x85073509cc58d628c96940a49c99062873103186),(8,p 0x2141cd366316318a2e5250252722398a),(4,p 0x41ce32631629291e318a),(2,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step121181 : Forces 17 181 17 [1,3,10,0,6,16,9,15,0,11,8,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd4283163d8a3662502d2716930a49488e41872083902)] ?_
  decide +kernel

theorem step150919 : Forces 17 181 18 [1,3,10,0,6,0,9,15,16,11,8,0,12,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(4,p 0x8507350a0c58d628631254831478c41862083102),(12,p 0x85073509cc58d62863124c831478c41852082902),(8,p 0x42839a6cc62c631444731458841842082102),(4,p 0x41ce3263163c63142108),(2,p 0x41ce18c6063182108)] ?_
  decide +kernel

theorem step150920 : Forces 17 181 18 [1,3,10,17,6,0,9,15,16,11,8,0,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 27 ?_
  decide +kernel

theorem step150921 : Forces 17 181 18 [1,3,10,0,6,17,9,15,16,11,8,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd4283163d8a1ac48c62088e41872083902)] ?_
  decide +kernel

theorem step150922 : Forces 17 181 18 [1,3,10,0,6,0,9,15,16,11,8,17,12,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x10a0e690730839654931478c41862083102),(416,p 0x10a0e69073073964c831478c41852082902)] ?_
  decide +kernel

theorem step150923 : Forces 17 181 18 [1,3,10,0,6,0,9,15,16,11,8,0,12,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step121182 : Forces 17 181 17 [1,3,10,0,6,0,9,15,16,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step150919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150920⟩, True.intro⟩, step150921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150922⟩, True.intro⟩, step150923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121183 : Forces 17 181 17 [1,3,10,0,6,0,9,15,0,11,8,16,12,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step150924 : Forces 17 181 18 [1,3,10,0,6,0,9,15,0,11,8,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x64c62c52523c63142108),(2,p 0x318c1294863182108)] ?_
  decide +kernel

theorem step150925 : Forces 17 181 18 [1,3,10,17,6,0,9,15,0,11,8,0,12,16,5,2] [] Required := by
  refine collision 3 5 13 16 23 ?_
  decide +kernel

theorem step150926 : Forces 17 181 18 [1,3,10,0,6,17,9,15,0,11,8,0,12,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step150927 : Forces 17 181 18 [1,3,10,0,6,0,9,15,17,11,8,0,12,16,5,2] [] Required := by
  refine collision 8 10 12 14 28 ?_
  decide +kernel

theorem step150928 : Forces 17 181 18 [1,3,10,0,6,0,9,15,0,11,8,17,12,16,5,2] [] Required := by
  refine priced 10004 [(328,p 0x6cc4a05a4e54931488e41872083902),(492,p 0x64b4a0524e44831468a41852082902),(655,p 0x94a4318c)] ?_
  decide +kernel

theorem step121184 : Forces 17 181 17 [1,3,10,0,6,0,9,15,0,11,8,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step150924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150925⟩, True.intro⟩, step150926⟩, True.intro⟩, True.intro⟩, step150927⟩, True.intro⟩, True.intro⟩, step150928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96175 : Forces 17 181 16 [1,3,10,0,6,0,9,15,0,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step121179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121180⟩, True.intro⟩, step121181⟩, True.intro⟩, True.intro⟩, step121182⟩, True.intro⟩, True.intro⟩, step121183⟩, True.intro⟩, step121184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121185 : Forces 17 181 17 [1,3,10,0,6,0,9,0,15,11,8,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step121186 : Forces 17 181 17 [1,3,10,16,6,0,9,0,15,11,8,0,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step121187 : Forces 17 181 17 [1,3,10,0,6,16,9,0,15,11,8,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd4283163d8a1ac4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step150929 : Forces 17 181 18 [1,3,10,0,6,0,9,16,15,11,8,0,12,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(4,p 0x8507350a0c58d628631254831478c41862083102),(12,p 0x85073509cc58d62863124c831478c41852082902),(8,p 0x42839a6cc62c631444731458841842082102),(4,p 0x41ce3263163c63142108),(2,p 0x41ce18c6063182108)] ?_
  decide +kernel

theorem step150930 : Forces 17 181 18 [1,3,10,17,6,0,9,16,15,11,8,0,12,0,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step150931 : Forces 17 181 18 [1,3,10,0,6,17,9,16,15,11,8,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step150932 : Forces 17 181 18 [1,3,10,0,6,0,9,16,15,11,8,17,12,0,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step150933 : Forces 17 181 18 [1,3,10,0,6,0,9,16,15,11,8,0,12,17,5,2] [] Required := by
  refine collision 8 11 12 15 34 ?_
  decide +kernel

theorem step121188 : Forces 17 181 17 [1,3,10,0,6,0,9,16,15,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step150929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150930⟩, True.intro⟩, step150931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150932⟩, True.intro⟩, step150933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121189 : Forces 17 181 17 [1,3,10,0,6,0,9,0,15,11,8,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x10a0e690730839641ca32620e54a31488e41872083902),(384,p 0x42839a41cc2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step150934 : Forces 17 181 18 [1,3,10,0,6,0,9,0,15,11,8,0,12,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step150935 : Forces 17 181 18 [1,3,10,17,6,0,9,0,15,11,8,0,12,16,5,2] [] Required := by
  refine collision 3 5 13 16 23 ?_
  decide +kernel

theorem step150936 : Forces 17 181 18 [1,3,10,0,6,17,9,0,15,11,8,0,12,16,5,2] [] Required := by
  refine collision 4 6 13 16 23 ?_
  decide +kernel

theorem step150937 : Forces 17 181 18 [1,3,10,0,6,0,9,17,15,11,8,0,12,16,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step150938 : Forces 17 181 18 [1,3,10,0,6,0,9,0,15,11,8,17,12,16,5,2] [] Required := by
  refine priced 9997 [(476,p 0x2e5a0e4c931478c41862083102),(476,p 0x2a4a0e3c731458a41852082902),(1905,p 0x8420318c)] ?_
  decide +kernel

theorem step121190 : Forces 17 181 17 [1,3,10,0,6,0,9,0,15,11,8,0,12,16,5,2] [] Required := by
  refine splitGap ?_ step150934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150935⟩, True.intro⟩, step150936⟩, True.intro⟩, step150937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96176 : Forces 17 181 16 [1,3,10,0,6,0,9,0,15,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step121185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121186⟩, True.intro⟩, step121187⟩, True.intro⟩, step121188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121189⟩, True.intro⟩, step121190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96177 : Forces 17 181 16 [1,3,10,0,6,0,9,0,0,11,8,15,12,0,5,2] [] Required := by
  refine priced 200 [(3,p 0x42839a41cc20e590728db2620e5ca31488e41872083902),(4,p 0x42839a41cc20e590728db25a0e54931488e41872083902),(9,p 0x2141cd20e60e72ccae520e44831468a41852082902),(5,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step121191 : Forces 17 181 17 [1,3,10,0,6,0,9,0,0,11,8,0,12,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c58d628cb25a0e54931478c41862083102),(4,p 0x10a0c58d628cae5a0e54831478c41862083102),(12,p 0x109cc58d628cae520e4c831478c41852082902),(8,p 0xd98c58c628baa4a0e44731458841842082102),(4,p 0x64c62caa2420e3c63142108),(2,p 0xc63099084063182108)] ?_
  decide +kernel

theorem step121192 : Forces 17 181 17 [1,3,10,16,6,0,9,0,0,11,8,0,12,15,5,2] [] Required := by
  refine collision 3 5 13 16 22 ?_
  decide +kernel

theorem step121193 : Forces 17 181 17 [1,3,10,0,6,16,9,0,0,11,8,0,12,15,5,2] [] Required := by
  refine collision 4 6 13 16 22 ?_
  decide +kernel

theorem step150939 : Forces 17 181 18 [1,3,10,0,6,0,9,16,0,11,8,0,12,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x64c62c52523c63142108),(2,p 0x318c1294863182108)] ?_
  decide +kernel

theorem step150940 : Forces 17 181 18 [1,3,10,17,6,0,9,16,0,11,8,0,12,15,5,2] [] Required := by
  refine collision 2 4 12 14 27 ?_
  decide +kernel

theorem step150941 : Forces 17 181 18 [1,3,10,0,6,17,9,16,0,11,8,0,12,15,5,2] [] Required := by
  refine collision 4 7 12 15 32 ?_
  decide +kernel

theorem step170692 : Forces 17 181 19 [1,3,10,0,6,0,9,16,17,11,8,0,12,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21418b1ac50c624631054931478c41862083102),(4,p 0x10a0c58d628631254831478c41862083102),(12,p 0x109cc58d62863124c831478c41852082902),(8,p 0x6cc62c631444731458841842082102),(4,p 0x3263163c63142108),(2,p 0x18c6063182108)] ?_
  decide +kernel

theorem step170693 : Forces 17 181 19 [1,3,10,18,6,0,9,16,17,11,8,0,12,15,5,2] [] Required := by
  refine collision 2 5 12 16 34 ?_
  decide +kernel

theorem step170694 : Forces 17 181 19 [1,3,10,0,6,18,9,16,17,11,8,0,12,15,5,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step170695 : Forces 17 181 19 [1,3,10,0,6,0,9,16,17,11,8,18,12,15,5,2] [] Required := by
  refine collision 7 11 11 16 52 ?_
  decide +kernel

theorem step150942 : Forces 17 181 18 [1,3,10,0,6,0,9,16,17,11,8,0,12,15,5,2] [] Required := by
  refine splitGap ?_ step170692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170693⟩, True.intro⟩, step170694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150943 : Forces 17 181 18 [1,3,10,0,6,0,9,16,0,11,8,17,12,15,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step121194 : Forces 17 181 17 [1,3,10,0,6,0,9,16,0,11,8,0,12,15,5,2] [] Required := by
  refine splitGap ?_ step150939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150940⟩, True.intro⟩, step150941⟩, True.intro⟩, True.intro⟩, step150942⟩, True.intro⟩, True.intro⟩, step150943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121195 : Forces 17 181 17 [1,3,10,0,6,0,9,0,16,11,8,0,12,15,5,2] [] Required := by
  refine collision 8 10 12 14 27 ?_
  decide +kernel

theorem step121196 : Forces 17 181 17 [1,3,10,0,6,0,9,0,0,11,8,16,12,15,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e54931478c41862083102),(4,p 0xcae5a0e54831478c41862083102),(12,p 0xcae520e4c831478c41852082902),(8,p 0xbaa4a0e44731458841842082102),(4,p 0xaa2420e3c63142108),(2,p 0x99084063182108)] ?_
  decide +kernel

theorem step96178 : Forces 17 181 16 [1,3,10,0,6,0,9,0,0,11,8,0,12,15,5,2] [] Required := by
  refine splitGap ?_ step121191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121192⟩, True.intro⟩, step121193⟩, True.intro⟩, step121194⟩, step121195⟩, True.intro⟩, True.intro⟩, step121196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76744 : Forces 17 181 15 [1,3,10,0,6,0,9,0,0,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step96172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96173⟩, True.intro⟩, step96174⟩, True.intro⟩, step96175⟩, step96176⟩, True.intro⟩, True.intro⟩, step96177⟩, True.intro⟩, step96178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60133 : Forces 17 181 14 [1,3,10,0,6,0,9,0,0,11,8,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step76744
  decide +kernel

theorem step36985 : Forces 17 181 13 [1,3,10,0,6,0,9,0,0,11,8,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step60133
  decide +kernel

theorem step36986 : Forces 17 181 13 [1,3,10,0,6,0,9,0,0,11,8,0,0,12,5,2] [] Required := by
  refine collision 9 11 13 16 19 ?_
  decide +kernel

theorem step18405 : Forces 17 181 12 [1,3,10,0,6,0,9,0,0,11,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36980⟩, True.intro⟩, step36981⟩, True.intro⟩, step36982⟩, step36983⟩, True.intro⟩, True.intro⟩, step36984⟩, step36985⟩, step36986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18406 : Forces 17 181 12 [1,3,10,0,6,0,9,0,0,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(95,p 0x10c2835841ab3adb2620e54931488e41872083902),(476,p 0x10c2835841ab36cb25a0e4c931478e41862083102),(191,p 0x10c2835839ab36cae520e44831468a41852082902),(286,p 0x426b5a5d344841c318c),(285,p 0x39ce2a4a52)] ?_
  decide +kernel

theorem step18407 : Forces 17 181 12 [1,3,10,0,6,0,9,0,0,0,8,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x10a0e6a1418b36cae5a0e4c931478c41862083102),(1,p 0xe738aa64210)] ?_
  decide +kernel

theorem step18408 : Forces 17 181 12 [1,3,10,0,6,0,9,0,0,0,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a99084063182108)] ?_
  decide +kernel

theorem step7684 : Forces 17 181 11 [1,3,10,0,6,0,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step18400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18401⟩, True.intro⟩, step18402⟩, True.intro⟩, step18403⟩, step18404⟩, step18405⟩, True.intro⟩, step18406⟩, step18407⟩, step18408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7685 : Forces 17 181 11 [1,3,0,10,6,0,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(31,p 0x21861418b36cae5a0e549314418844718838c2),(154,p 0x21861418b36cae5a0e548314398834618830c2),(31,p 0x21861398b36cae5a0e4c8314398834618830c2),(124,p 0x21861398b36cae5a0e4c8314398834518828c2),(462,p 0x21861398b36cae520e4c8314398834518828c2),(31,p 0x2185b358b32cae520e4c8314398834518828c2),(124,p 0x2185b318b32cae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step7686 : Forces 17 181 11 [1,3,0,0,6,10,9,0,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(117,p 0x21861418b3adb25a0e2d061482913c718838c2),(117,p 0x21861418b36cb25a0e290612828f34618830c2),(117,p 0x21861418b36cae5a0e290612828f34618830c2),(351,p 0x21861418b36cae5a0e290610828f34618830c2),(234,p 0x2174c630baa89083891c318818c2),(175,p 0x85b318c2a99084091c318818c2)] ?_
  decide +kernel

theorem step18409 : Forces 17 181 12 [1,3,0,0,6,0,9,10,0,0,8,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36c98940b49ca92628f34618830c2),(4,p 0x21861418b36c96940b49ca90628f34618830c2),(12,p 0x21861398b36c96940a49c990628f34518828c2),(8,p 0x2185b318b32b94940949c88e628b24418820c2),(4,p 0x42db263165ca4a478c62891c318818c2),(2,p 0x42d98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step36987 : Forces 17 181 13 [1,3,11,0,6,0,9,10,0,0,8,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e54931478c41862083102),(4,p 0x10c30a0c59b64b4a05a4e54831478c41862083102),(12,p 0x10c309cc59b64b4a0524e4c831478c41852082902),(8,p 0x10c2d98c5995ca4a04a4e44731458841842082102),(4,p 0x216d9318b2e52523c63142108),(2,p 0x216cc630a9294863182108)] ?_
  decide +kernel

theorem step36988 : Forces 17 181 13 [1,3,11,12,6,0,9,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cdb262502d272a498a1cc40c61863083182),(4,p 0x86185062cdb25a502d272a418a1cc40c61863083182),(12,p 0x21861398b36c96940a49c99062873103186),(8,p 0x8616cc62ccae5250252722398a),(4,p 0x10b6c98c59729291e318a),(2,p 0x10b663185494a4318c)] ?_
  decide +kernel

theorem step36989 : Forces 17 181 13 [1,3,11,0,6,12,9,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10006 [(44,p 0x86185062cdb262502d2716930a49499041882084102),(393,p 0x86185062cdb262502d2714930949478c41862083102),(43,p 0x86185062cdb25a502d2714930949478c41862083102),(175,p 0x430c283166d92d2816938a49878c41862083102),(44,p 0x430c273166d92d2816938a49878c41862083102),(567,p 0x10b663185494a42108)] ?_
  decide +kernel

theorem step36990 : Forces 17 181 13 [1,3,11,0,6,0,9,10,12,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(267,p 0x86185062cd98a48c5205a8e54931478c41862083102),(266,p 0x86184f62cd98a48b5205a8e4c931478c41852082902),(134,p 0x86184e62cd98a48b5205a8e4c931468a41852082902),(266,p 0x86174d62cc96a48b520528e4c831468a41852082902),(667,p 0x739c)] ?_
  decide +kernel

theorem step36991 : Forces 17 181 13 [1,3,11,0,6,0,9,10,0,12,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(114,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(172,p 0x86185062c83146cc4a0624e54a31488e41872083902),(343,p 0x8617cd62c6b145cb4a0524e44831468a41852082902),(228,p 0x86174d62c63145cb4a0524e44831468a41852082902),(457,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step36992 : Forces 17 181 13 [1,3,11,0,6,0,9,10,0,0,8,12,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86141ac20d59b64c4a05a4e4c931478c41862083102),(370,p 0x84d6b4b9294863182108)] ?_
  decide +kernel

theorem step60134 : Forces 17 181 14 [1,3,11,0,6,0,9,10,0,0,8,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b64c4a05a4e54931478c41862083102),(4,p 0x8507350a0c59b64b4a05a4e54831478c41862083102),(12,p 0x85073509cc59b64b4a0524e4c831478c41852082902),(8,p 0x850734d98c5995ca4a04a4e44731458841842082102),(4,p 0x20e719318b2e52523c63142108),(2,p 0x20e70c630a9294863182108)] ?_
  decide +kernel

theorem step60135 : Forces 17 181 14 [1,3,11,13,6,0,9,10,0,0,8,0,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step60136 : Forces 17 181 14 [1,3,11,0,6,13,9,10,0,0,8,0,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step60137 : Forces 17 181 14 [1,3,11,0,6,0,9,10,13,0,8,0,12,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42839a85062cd98a48b5205a8e54931478c41862083102),(513,p 0x42839a84e62cd98a48b5205a8e4c931478a41852082902),(257,p 0x2141cd366b165cb524529044731458a41842082102)] ?_
  decide +kernel

theorem step121197 : Forces 17 181 17 [1,3,11,0,6,0,9,10,0,13,8,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x42839a6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x839c64c62c52523c63142108),(2,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step121198 : Forces 17 181 17 [1,3,11,16,6,0,9,10,0,13,8,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d272a498a1cc40c61863083182),(4,p 0x2141cd428316358a325a502d272a418a1cc40c61863083182),(12,p 0x85073509cc58d628c96940a49c99062873103186),(8,p 0x2141cd366316318a2e5250252722398a),(4,p 0x41ce32631629291e318a),(2,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step121199 : Forces 17 181 17 [1,3,11,0,6,16,9,10,0,13,8,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd4283163d8a3662502d2716930a49488e41872083902)] ?_
  decide +kernel

theorem step121200 : Forces 17 181 17 [1,3,11,0,6,0,9,10,16,13,8,0,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x85073509cc58d62863124c931478c41852082902),(1,p 0x42839a84d62c6b144c831468a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step121201 : Forces 17 181 17 [1,3,11,0,6,0,9,10,0,13,8,16,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x2141cd20e61072c83946cc4a0624e54a31488e41872083902),(384,p 0x850734839864b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step121202 : Forces 17 181 17 [1,3,11,0,6,0,9,10,0,13,8,0,12,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step96179 : Forces 17 181 16 [1,3,11,0,6,0,9,10,0,13,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step121197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121198⟩, True.intro⟩, step121199⟩, True.intro⟩, True.intro⟩, step121200⟩, True.intro⟩, True.intro⟩, step121201⟩, True.intro⟩, step121202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76745 : Forces 17 181 15 [1,3,11,0,6,0,9,10,0,13,8,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step96179
  decide +kernel

theorem step60138 : Forces 17 181 14 [1,3,11,0,6,0,9,10,0,13,8,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step76745
  decide +kernel

theorem step60139 : Forces 17 181 14 [1,3,11,0,6,0,9,10,0,0,8,13,12,0,5,2] [] Required := by
  refine priced 10002 [(75,p 0x42839a41cc20e5a16cc4a05a4e54931488e41862083102),(149,p 0x42839a41cc20e59f64c4a05a4e54931478c41862083102),(75,p 0x42839a41cc20e59b64c4a05a4e54931478c41862083102),(74,p 0x42839a41cc20e59b64c4a05a4e4c931478c41862083102),(149,p 0x42839a41cc20e59b64b4a05a4e4c931478c41862083102),(112,p 0x42839a41cc20e59b64b4a0524e4c831478c41852082902),(75,p 0x42839a41cc1ce59b64b4a0524e4c831478c41852082902),(112,p 0x42839a41cc1ce59b64b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step60140 : Forces 17 181 14 [1,3,11,0,6,0,9,10,0,0,8,0,12,13,5,2] [] Required := by
  refine priced 9998 [(548,p 0x10a0c59b64b4a05a4e4c931478c41862083102),(137,p 0x109cc59b5cb4a0524e44831468a41852082902),(68,p 0x109cc59b5cb4a0524e44831458a41852082902),(137,p 0xe9ac5995cb4a0524e44831458a41852082902),(685,p 0x5494a4318c),(343,p 0x5294)] ?_
  decide +kernel

theorem step36993 : Forces 17 181 13 [1,3,11,0,6,0,9,10,0,0,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step60134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60135⟩, True.intro⟩, step60136⟩, True.intro⟩, True.intro⟩, step60137⟩, step60138⟩, True.intro⟩, step60139⟩, True.intro⟩, step60140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36994 : Forces 17 181 13 [1,3,11,0,6,0,9,10,0,0,8,0,0,12,5,2] [] Required := by
  refine collision 6 8 13 16 19 ?_
  decide +kernel

theorem step18410 : Forces 17 181 12 [1,3,11,0,6,0,9,10,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step36987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36988⟩, True.intro⟩, step36989⟩, True.intro⟩, True.intro⟩, step36990⟩, step36991⟩, True.intro⟩, step36992⟩, step36993⟩, step36994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18411 : Forces 17 181 12 [1,3,0,11,6,0,9,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(33,p 0x10c30a0c59d6cc4a0624e5ca314498844818840c2),(164,p 0x10c309cc59b64b4a05a4e4c8314398834518828c2),(624,p 0x10c309cc59b64b4a0524e4c8314398834518828c2),(164,p 0x10c2d98c5995cb4a0524e44831439882c518828c2),(17,p 0x10b663185494a4318c1c318818c2)] ?_
  decide +kernel

theorem step18412 : Forces 17 181 12 [1,3,0,0,6,11,9,10,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10007 [(77,p 0x10c30a0c59d6cc4a05a4e2d2616929344818840c2),(383,p 0x10c30a0c59b64c4a05a4e292612928f34618830c2),(230,p 0x86185062cdb25a502d2714930f34618830c2),(421,p 0x216cc630b9294891c318818c2)] ?_
  decide +kernel

theorem step18413 : Forces 17 181 12 [1,3,0,0,6,0,9,10,11,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(524,p 0x10c30a0c59b314918a40b51ca92628f34618830c2),(113,p 0x10c309cc5992d4916a40b51c990628d2c518828c2),(187,p 0x10c2e9ac5992d4916a40a51c890628b2c518828c2),(75,p 0x8616cd62cb96a48a52088e628b2c418820c2),(37,p 0x8616cc62cb96a48a52078e628b24318818c2),(113,p 0x10b66318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step18414 : Forces 17 181 12 [1,3,0,0,6,0,9,10,0,11,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step18415 : Forces 17 181 12 [1,3,0,0,6,0,9,10,0,0,8,11,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step18416 : Forces 17 181 12 [1,3,0,0,6,0,9,10,0,0,8,0,11,0,5,2] [] Required := by
  refine priced 200 [(2,p 0x10a0e6a1418b42d98940b49cb9462913c718838c2),(3,p 0x10a0e6a1418b36c96940b49c992628f34618830c2),(5,p 0x10a0e6a1418b36c96940b49c992628f34518828c2),(2,p 0x10a0e6a1398b36b96940a49c990628d2c518828c2),(6,p 0x10a0e69d358b32b96940a49c890628d2c518828c2),(4,p 0x41ce18c61725291a318a1c318818c2)] ?_
  decide +kernel

theorem step36995 : Forces 17 181 13 [1,3,0,0,6,0,9,10,0,0,8,0,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b36c98940b49ca92628f34618830c2),(4,p 0x861418b36c96940b49ca90628f34618830c2),(12,p 0x861398b36c96940a49c990628f34518828c2),(8,p 0x85b318b32b94940949c88e628b24418820c2),(4,p 0xdb263165ca4a478c62891c318818c2),(2,p 0xd98c61525290c63091c318818c2)] ?_
  decide +kernel

theorem step36996 : Forces 17 181 13 [1,3,12,0,6,0,9,10,0,0,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step36997 : Forces 17 181 13 [1,3,0,12,6,0,9,10,0,0,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 13 16 18 ?_
  decide +kernel

theorem step36998 : Forces 17 181 13 [1,3,0,0,6,12,9,10,0,0,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step36999 : Forces 17 181 13 [1,3,0,0,6,0,9,10,12,0,8,0,0,11,5,2] [] Required := by
  refine priced 9999 [(190,p 0x430a0c59b314918a40b51c992628f2c518828c2),(191,p 0x4309cc599314916a40b51c992628f2c518828c2),(381,p 0x4309ac599314916a40b51c992628f2c518828c2),(190,p 0x4309ac5992d4916a40a51c992628f2c518828c2),(477,p 0x366318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step60141 : Forces 17 181 14 [1,3,0,0,6,0,9,10,0,12,8,0,0,11,5,2] [13] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step60142 : Forces 17 181 14 [1,3,13,0,6,0,9,10,0,12,8,0,0,11,5,2] [] Required := by
  refine collision 1 3 13 15 16 ?_
  decide +kernel

theorem step60143 : Forces 17 181 14 [1,3,0,13,6,0,9,10,0,12,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step60144 : Forces 17 181 14 [1,3,0,0,6,13,9,10,0,12,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step60145 : Forces 17 181 14 [1,3,0,0,6,0,9,10,13,12,8,0,0,11,5,2] [] Required := by
  refine priced 10003 [(513,p 0x861398b1ac50c624a92628f2c518828c2),(513,p 0x85f358b18c50c624990628d2c518828c2),(256,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step60146 : Forces 17 181 14 [1,3,0,0,6,0,9,10,0,12,8,13,0,11,5,2] [] Required := by
  refine priced 9999 [(370,p 0x2141ac20d5906a8d98940c49ca9462913c718838c2),(371,p 0x10a0d60d6acc96940a49c890628d2c518828c2),(370,p 0x6b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step60147 : Forces 17 181 14 [1,3,0,0,6,0,9,10,0,12,8,0,13,11,5,2] [] Required := by
  refine priced 10002 [(190,p 0x10a0c590628d98940b49cb9462913c718838c2),(48,p 0x10a0c590628d98940b49ca94629134618830c2),(333,p 0x109cc58d628b96940a49c890628d2c518828c2),(239,p 0xe9ac58c628b96940a49c890628d2c518828c2),(476,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step37000 : Forces 17 181 13 [1,3,0,0,6,0,9,10,0,12,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step60141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60142⟩, step60143⟩, True.intro⟩, step60144⟩, True.intro⟩, True.intro⟩, step60145⟩, True.intro⟩, True.intro⟩, step60146⟩, step60147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37001 : Forces 17 181 13 [1,3,0,0,6,0,9,10,0,0,8,12,0,11,5,2] [] Required := by
  refine priced 10004 [(541,p 0x42835841ab36c98940b49c992629134618830c2),(180,p 0x42835841ab36c98940b49c992628f2c518828c2),(630,p 0x1ad69525290c63091c318818c2)] ?_
  decide +kernel

theorem step37002 : Forces 17 181 13 [1,3,0,0,6,0,9,10,0,0,8,0,12,11,5,2] [] Required := by
  refine priced 10000 [(476,p 0x21398b32b96940a49c992628f2c518828c2),(476,p 0x21398b32b96940a49c890628d2c518828c2),(477,p 0xd98c5975494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step18417 : Forces 17 181 12 [1,3,0,0,6,0,9,10,0,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step36995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36996⟩, step36997⟩, True.intro⟩, step36998⟩, True.intro⟩, True.intro⟩, step36999⟩, step37000⟩, True.intro⟩, step37001⟩, step37002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7687 : Forces 17 181 11 [1,3,0,0,6,0,9,10,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step18409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18410⟩, step18411⟩, True.intro⟩, step18412⟩, True.intro⟩, True.intro⟩, step18413⟩, step18414⟩, True.intro⟩, step18415⟩, step18416⟩, step18417⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
