import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25900 : Forces 17 181 12 [1,3,10,0,8,0,9,0,0,0,6,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36cb25a0e54931478c41862083102),(4,p 0x21861418b36cae5a0e54831478c41862083102),(12,p 0x21861398b36cae520e4c831478c41852082902),(8,p 0x2185b318b32baa4a0e44731458841842082102),(4,p 0x216d9318b2eaa2420e3c63142108),(2,p 0x85b318c2a99084063182108)] ?_
  decide +kernel

theorem step25901 : Forces 17 181 12 [1,3,10,11,8,0,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b6592d072a498a1cc40c61863083182),(4,p 0x10c30a0c59b6572d072a418a1cc40c61863083182),(12,p 0x430c273166d95ca41c99062873103186),(8,p 0x10c2d98c5995d5250722398a),(4,p 0x10b6c98c59755121071e318a),(2,p 0x42d98c6154c8420318c)] ?_
  decide +kernel

theorem step25902 : Forces 17 181 12 [1,3,10,0,8,11,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x10c30a0c59d6d72d0716830a41488e41872083902),(294,p 0x10c30a0c59b6d72d0714830941478e41872083902),(294,p 0x10b6c98c5974c84202108),(294,p 0x85b64c62cba64210),(295,p 0x216cc630aa64210),(294,p 0xd6b44a52)] ?_
  decide +kernel

theorem step47984 : Forces 17 181 13 [1,3,10,0,8,0,9,11,0,0,6,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b64c4a05a4e54931478c41862083102),(4,p 0x10c30a0c59b64b4a05a4e54831478c41862083102),(12,p 0x10c309cc59b64b4a0524e4c831478c41852082902),(8,p 0x10c2d98c5995ca4a04a4e44731458841842082102),(4,p 0x216d9318b2e52523c63142108),(2,p 0x216cc630a9294863182108)] ?_
  decide +kernel

theorem step47985 : Forces 17 181 13 [1,3,10,12,8,0,9,11,0,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step47986 : Forces 17 181 13 [1,3,10,0,8,12,9,11,0,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step47987 : Forces 17 181 13 [1,3,10,0,8,0,9,11,12,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(248,p 0x86185062cd98a48c5205a8e54931478c41862083102),(311,p 0x86185062cd98a48b5205a8e4c931478c41852082902),(248,p 0x86174d62cc96a48b520528e4c831468a41852082902),(125,p 0x86174d62cc96a48b520528e44831458a41852082902),(124,p 0x216d9318b2e52923c63142108),(310,p 0x739c)] ?_
  decide +kernel

theorem step47988 : Forces 17 181 13 [1,3,10,0,8,0,9,11,0,12,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(267,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(89,p 0x86185062c6b1464b4a05a4e4c831478c41852082902),(444,p 0x86174d62c6b145cb4a0524e44831468a41852082902),(489,p 0x85b318c1294863182108),(178,p 0x3ed98c6094a4318c),(89,p 0x6b5a)] ?_
  decide +kernel

theorem step47989 : Forces 17 181 13 [1,3,10,0,8,0,9,11,0,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x86141ac20d59d64c4a05a4e54931478c41862083102),(171,p 0x86141ac20d59b64c4a05a4e54931478c41862083102),(257,p 0x86141ac20d59b64c4a05a4e4c831478c41862083102),(85,p 0x86135ac1ad5995ca4a04a4e44831468a41852082902),(257,p 0x84d6b4b9294863182108),(85,p 0x84d6b4a9294863182108)] ?_
  decide +kernel

theorem step47990 : Forces 17 181 13 [1,3,10,0,8,0,9,11,0,0,6,0,12,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x8507350a0c59b64b4a05a4e4c931478c41862083102),(769,p 0x39ce2a4a52),(770,p 0x5294)] ?_
  decide +kernel

theorem step47991 : Forces 17 181 13 [1,3,10,0,8,0,9,11,0,0,6,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a9294863182108)] ?_
  decide +kernel

theorem step25903 : Forces 17 181 12 [1,3,10,0,8,0,9,11,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step47984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47985⟩, True.intro⟩, step47986⟩, True.intro⟩, True.intro⟩, step47987⟩, step47988⟩, True.intro⟩, step47989⟩, step47990⟩, step47991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47992 : Forces 17 181 13 [1,3,10,0,8,0,9,0,11,0,6,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step47993 : Forces 17 181 13 [1,3,10,12,8,0,9,0,11,0,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step47994 : Forces 17 181 13 [1,3,10,0,8,12,9,0,11,0,6,0,0,0,5,2] [] Required := by
  refine priced 10007 [(152,p 0x86185062ce9aa4992d0716830941488e41872083902),(151,p 0x86185062cd98a4992d0714830941478e41872083902),(51,p 0x86185062cd98a4992d0714830941478c41862083102),(303,p 0x86185062cd98a4972d0714830941478c41862083102),(404,p 0x216d9318b2e529244841c2108),(101,p 0x74d6b45294),(656,p 0x3a6b5a)] ?_
  decide +kernel

theorem step47995 : Forces 17 181 13 [1,3,10,0,8,0,9,12,11,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(248,p 0x86185062cd98a48c5205a8e54931478c41862083102),(311,p 0x86185062cd98a48b5205a8e4c931478c41852082902),(248,p 0x86174d62cc96a48b520528e4c831468a41852082902),(125,p 0x86174d62cc96a48b520528e44831458a41852082902),(124,p 0x216d9318b2e52923c63142108),(310,p 0x739c)] ?_
  decide +kernel

theorem step104895 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,12,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step104896 : Forces 17 181 16 [1,3,10,15,8,0,9,0,11,12,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step104897 : Forces 17 181 16 [1,3,10,0,8,15,9,0,11,12,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step104898 : Forces 17 181 16 [1,3,10,0,8,0,9,15,11,12,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0x21861418b1ac50d624631054931478c41862083102),(454,p 0x10c2e9ac58c62863124c831468a41852082902),(455,p 0x3a6b5a)] ?_
  decide +kernel

theorem step104899 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,12,6,15,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac735435a932620e5c931478e41872083902),(357,p 0x430a0d6106ac6b5435a9325a0e4c831478c41862083102),(119,p 0x10c2735835ab2e4a0e44731458a41852082902),(238,p 0x84d6b499083873182108),(358,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step132542 : Forces 17 181 17 [1,3,10,0,8,0,9,0,11,12,6,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step132543 : Forces 17 181 17 [1,3,10,16,8,0,9,0,11,12,6,0,15,0,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step132544 : Forces 17 181 17 [1,3,10,0,8,16,9,0,11,12,6,0,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd428316398a1ac4992d0716830941478e41872083902),(1,p 0xe7384210)] ?_
  decide +kernel

theorem step132545 : Forces 17 181 17 [1,3,10,0,8,0,9,16,11,12,6,0,15,0,5,2] [] Required := by
  refine priced 9997 [(545,p 0x10a0e6a1418b1ac50d62463104c931478c41862083102),(364,p 0x42839a6cd62c631444731458a41852082902),(1091,p 0xe738318c)] ?_
  decide +kernel

theorem step132546 : Forces 17 181 17 [1,3,10,0,8,0,9,0,11,12,6,16,15,0,5,2] [] Required := by
  refine priced 10006 [(50,p 0x10a0e690730839641ca325a0e5c931488e41872083902),(214,p 0x850734839841cb325a0e54931478e41862083102),(66,p 0x850734839841cb325a0e54931478c41862083102),(124,p 0x850734839841cb2e5a0e4c831478c41862083102),(157,p 0x850734839841cb2e5a0e4c831478c41852082902),(33,p 0x2141cd2e4a0e44731468a41852082902),(297,p 0x2141cd2a4a0e44731458841842082102),(181,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step132547 : Forces 17 181 17 [1,3,10,0,8,0,9,0,11,12,6,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step104900 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,12,6,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step132542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132543⟩, True.intro⟩, step132544⟩, True.intro⟩, step132545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132546⟩, True.intro⟩, step132547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132548 : Forces 17 181 17 [1,3,10,0,8,0,9,0,11,12,6,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step132549 : Forces 17 181 17 [1,3,10,16,8,0,9,0,11,12,6,0,0,15,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step132550 : Forces 17 181 17 [1,3,10,0,8,16,9,0,11,12,6,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step132551 : Forces 17 181 17 [1,3,10,0,8,0,9,16,11,12,6,0,0,15,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x216cd62c631444731458a41852082902),(556,p 0xdb263163c63142108),(555,p 0x36c98c5863182108),(2222,p 0x6cc630318c)] ?_
  decide +kernel

theorem step132552 : Forces 17 181 17 [1,3,10,0,8,0,9,0,11,12,6,16,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step158010 : Forces 17 181 18 [1,3,10,0,8,0,9,0,11,12,6,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step158011 : Forces 17 181 18 [1,3,10,17,8,0,9,0,11,12,6,0,16,15,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step177010 : Forces 17 181 20 [1,3,10,0,8,17,9,0,11,12,6,0,16,15,5,2] [19] Required := by
  refine priced 282 [(4,p 0x428316358a18c4992d0714830941478c41862083102),(4,p 0x428316358a18c4972d0714830841478c41862083102),(12,p 0x427316358a18c497290712830841478c41852082902),(8,p 0xd98c58c628a92838841858841842082102),(4,p 0x32631644841c2108),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step177011 : Forces 17 181 20 [1,3,10,19,8,17,9,0,11,12,6,0,16,15,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step177956 : Forces 17 181 22 [1,3,10,0,8,17,9,19,11,12,6,0,16,15,5,2] [21] Required := by
  refine priced 282 [(4,p 0x428316358a18c48c62078c41862083102),(4,p 0x21418b1ac50c62478c41862083102),(12,p 0x21398b1ac50c62478c41852082902),(8,p 0xd98c58c62858841842082102),(4,p 0x64c62c2108),(2,p 0xc6302108)] ?_
  decide +kernel

theorem step177957 : Forces 17 181 22 [1,3,10,21,8,17,9,19,11,12,6,0,16,15,5,2] [] Required := by
  refine collision 2 4 12 14 31 ?_
  decide +kernel

theorem step177958 : Forces 17 181 22 [1,3,10,0,8,17,9,19,11,12,6,21,16,15,5,2] [] Required := by
  refine collision 6 11 11 15 57 ?_
  decide +kernel

theorem step177853 : Forces 17 181 21 [1,3,10,0,8,17,9,19,11,12,6,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step177956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177012 : Forces 17 181 20 [1,3,10,0,8,17,9,19,11,12,6,0,16,15,5,2] [] Required := by
  refine advance 13 15 ?_ step177853
  decide +kernel

theorem step177013 : Forces 17 181 20 [1,3,10,0,8,17,9,0,11,12,6,19,16,15,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step172648 : Forces 17 181 19 [1,3,10,0,8,17,9,0,11,12,6,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step177010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158012 : Forces 17 181 18 [1,3,10,0,8,17,9,0,11,12,6,0,16,15,5,2] [] Required := by
  refine advance 9 11 ?_ step172648
  decide +kernel

theorem step158013 : Forces 17 181 18 [1,3,10,0,8,0,9,17,11,12,6,0,16,15,5,2] [] Required := by
  refine priced 8 [(1,p 0xd9ac58c628631244731458a41852082902),(2,p 0xc630318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step158014 : Forces 17 181 18 [1,3,10,0,8,0,9,0,11,12,6,17,16,15,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step132553 : Forces 17 181 17 [1,3,10,0,8,0,9,0,11,12,6,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step158010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158011⟩, True.intro⟩, step158012⟩, True.intro⟩, step158013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104901 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,12,6,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step132548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132549⟩, True.intro⟩, step132550⟩, True.intro⟩, step132551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132552⟩, step132553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84586 : Forces 17 181 15 [1,3,10,0,8,0,9,0,11,12,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104896⟩, True.intro⟩, step104897⟩, True.intro⟩, step104898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104899⟩, step104900⟩, step104901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68121 : Forces 17 181 14 [1,3,10,0,8,0,9,0,11,12,6,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step84586
  decide +kernel

theorem step47996 : Forces 17 181 13 [1,3,10,0,8,0,9,0,11,12,6,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step68121
  decide +kernel

theorem step47997 : Forces 17 181 13 [1,3,10,0,8,0,9,0,11,0,6,12,0,0,5,2] [] Required := by
  refine priced 10002 [(109,p 0x86141ac20d59d3549325a0e54931478e41862083102),(110,p 0x86141ac20d59b3549325a0e54931478c41862083102),(218,p 0x86141ac20d59b3149325a0e54931478c41862083102),(109,p 0x86141ac20d59b3149325a0e4c931478c41862083102),(110,p 0x86141ac20d59b3149325a0e4c831478c41862083102),(109,p 0x86139ac1ad59931492e4a0e44731468a41852082902),(383,p 0x426b5a294a1084063182108),(109,p 0xe7385294)] ?_
  decide +kernel

theorem step47998 : Forces 17 181 13 [1,3,10,0,8,0,9,0,11,0,6,0,12,0,5,2] [] Required := by
  refine priced 9998 [(638,p 0x8507350a0c59b35492e5a0e4c931478c41862083102),(213,p 0x850734d9ac5992d492a4a0e44731458a41852082902),(638,p 0x39ce14a508420318c),(426,p 0x1ce70a5284210)] ?_
  decide +kernel

theorem step104902 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,0,6,0,0,12,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step104903 : Forces 17 181 16 [1,3,10,15,8,0,9,0,11,0,6,0,0,12,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step104904 : Forces 17 181 16 [1,3,10,0,8,15,9,0,11,0,6,0,0,12,5,2] [] Required := by
  refine priced 9997 [(357,p 0x2185062cd98a4972d0712830941478e41862083102),(357,p 0x2185062cd98a4972d0712830941478c41862083102),(357,p 0x6d9318b2e52924c841c2108),(358,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step132554 : Forces 17 181 17 [1,3,10,0,8,0,9,15,11,0,6,0,0,12,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e54931478c41862083102),(4,p 0x2185062cd98a48b5205a8e54831478c41862083102),(12,p 0x2184e62cd98a48b520528e4c831478c41852082902),(8,p 0x10b6631664b524529044731458841842082102),(4,p 0x6d9318b2e52923c63142108),(2,p 0x1b318c14a5063182108)] ?_
  decide +kernel

theorem step132555 : Forces 17 181 17 [1,3,10,16,8,0,9,15,11,0,6,0,0,12,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step132556 : Forces 17 181 17 [1,3,10,0,8,16,9,15,11,0,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step132557 : Forces 17 181 17 [1,3,10,0,8,0,9,15,11,16,6,0,0,12,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x216cd62c631444731458a41852082902),(556,p 0xdb263163c63142108),(555,p 0x36c98c5863182108),(2222,p 0x6cc630318c)] ?_
  decide +kernel

theorem step132558 : Forces 17 181 17 [1,3,10,0,8,0,9,15,11,0,6,16,0,12,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106acd98a48c5205a8e4c931478c41862083102),(715,p 0x35ad16a5063182108)] ?_
  decide +kernel

theorem step132559 : Forces 17 181 17 [1,3,10,0,8,0,9,15,11,0,6,0,16,12,5,2] [] Required := by
  refine collision 6 9 12 16 35 ?_
  decide +kernel

theorem step104905 : Forces 17 181 16 [1,3,10,0,8,0,9,15,11,0,6,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step132554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132555⟩, True.intro⟩, step132556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132557⟩, True.intro⟩, step132558⟩, step132559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104906 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,15,6,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step104907 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,0,6,15,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step104908 : Forces 17 181 16 [1,3,10,0,8,0,9,0,11,0,6,0,15,12,5,2] [] Required := by
  refine priced 9998 [(588,p 0x10a0c59b31492e5a0e4c931478c41862083102),(294,p 0xd9ac5992d492a4a0e44731458a41852082902),(883,p 0x318c16a508420318c)] ?_
  decide +kernel

theorem step84587 : Forces 17 181 15 [1,3,10,0,8,0,9,0,11,0,6,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step104902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104903⟩, True.intro⟩, step104904⟩, True.intro⟩, step104905⟩, True.intro⟩, step104906⟩, True.intro⟩, step104907⟩, step104908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68122 : Forces 17 181 14 [1,3,10,0,8,0,9,0,11,0,6,0,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step84587
  decide +kernel

theorem step47999 : Forces 17 181 13 [1,3,10,0,8,0,9,0,11,0,6,0,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step68122
  decide +kernel

theorem step25904 : Forces 17 181 12 [1,3,10,0,8,0,9,0,11,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step47992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step47993⟩, True.intro⟩, step47994⟩, True.intro⟩, step47995⟩, True.intro⟩, step47996⟩, True.intro⟩, step47997⟩, step47998⟩, step47999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48000 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,11,6,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step48001 : Forces 17 181 13 [1,3,10,12,8,0,9,0,0,11,6,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step48002 : Forces 17 181 13 [1,3,10,0,8,12,9,0,0,11,6,0,0,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0x86185062c73146d92d0716830b41488e41872083902),(435,p 0x86185062c6b146572d0714830841478c41862083102),(218,p 0x10b6c98c59544841c2108),(434,p 0x10b663184c84202108)] ?_
  decide +kernel

theorem step48003 : Forces 17 181 13 [1,3,10,0,8,0,9,12,0,11,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(267,p 0x86185062c83146cc4a0624e5ca31488e41872083902),(89,p 0x86185062c6b1464b4a05a4e4c831478c41852082902),(444,p 0x86174d62c6b145cb4a0524e44831468a41852082902),(489,p 0x85b318c1294863182108),(178,p 0x3ed98c6094a4318c),(89,p 0x6b5a)] ?_
  decide +kernel

theorem step104909 : Forces 17 181 16 [1,3,10,0,8,0,9,0,12,11,6,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step104910 : Forces 17 181 16 [1,3,10,15,8,0,9,0,12,11,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step104911 : Forces 17 181 16 [1,3,10,0,8,15,9,0,12,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step104912 : Forces 17 181 16 [1,3,10,0,8,0,9,15,12,11,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(455,p 0x21861418b1ac50d624631054931478c41862083102),(454,p 0x10c2e9ac58c62863124c831468a41852082902),(455,p 0x3a6b5a)] ?_
  decide +kernel

theorem step104913 : Forces 17 181 16 [1,3,10,0,8,0,9,0,12,11,6,15,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac735435a932620e5c931478e41872083902),(357,p 0x430a0d6106ac6b5435a9325a0e4c831478c41862083102),(119,p 0x10c2735835ab2e4a0e44731458a41852082902),(238,p 0x84d6b499083873182108),(358,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step104914 : Forces 17 181 16 [1,3,10,0,8,0,9,0,12,11,6,0,15,0,5,2] [] Required := by
  refine priced 51 [(2,p 0x42839a85062c8314358932620e5ca31488e41872083902),(1,p 0x42839a74d62c6b1431892e520e44731468a41852082902),(1,p 0x2141cd366b16318a2e4a0e44731458a41852082902)] ?_
  decide +kernel

theorem step132560 : Forces 17 181 17 [1,3,10,0,8,0,9,0,12,11,6,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step132561 : Forces 17 181 17 [1,3,10,16,8,0,9,0,12,11,6,0,0,15,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step132562 : Forces 17 181 17 [1,3,10,0,8,16,9,0,12,11,6,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step132563 : Forces 17 181 17 [1,3,10,0,8,0,9,16,12,11,6,0,0,15,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x216cd62c631444731458a41852082902),(556,p 0xdb263163c63142108),(555,p 0x36c98c5863182108),(2222,p 0x6cc630318c)] ?_
  decide +kernel

theorem step132564 : Forces 17 181 17 [1,3,10,0,8,0,9,0,12,11,6,16,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step172649 : Forces 17 181 19 [1,3,10,0,8,0,9,0,12,11,6,0,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step172650 : Forces 17 181 19 [1,3,10,18,8,0,9,0,12,11,6,0,16,15,5,2] [] Required := by
  refine collision 2 5 12 15 36 ?_
  decide +kernel

theorem step177014 : Forces 17 181 20 [1,3,10,0,8,18,9,0,12,11,6,0,16,15,5,2] [19] Required := by
  refine priced 282 [(4,p 0x428316358a18c4992d0714830941478c41862083102),(4,p 0x428316358a18c4972d0714830841478c41862083102),(12,p 0x427316358a18c497290712830841478c41852082902),(8,p 0xd98c58c628a92838841858841842082102),(4,p 0x32631644841c2108),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step177015 : Forces 17 181 20 [1,3,10,19,8,18,9,0,12,11,6,0,16,15,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step177016 : Forces 17 181 20 [1,3,10,0,8,18,9,19,12,11,6,0,16,15,5,2] [] Required := by
  refine collision 7 9 12 14 31 ?_
  decide +kernel

theorem step177017 : Forces 17 181 20 [1,3,10,0,8,18,9,0,12,11,6,19,16,15,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step172651 : Forces 17 181 19 [1,3,10,0,8,18,9,0,12,11,6,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step177014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172652 : Forces 17 181 19 [1,3,10,0,8,0,9,18,12,11,6,0,16,15,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cd62c631444731458a41852082902),(3,p 0xc630318c)] ?_
  decide +kernel

theorem step172653 : Forces 17 181 19 [1,3,10,0,8,0,9,0,12,11,6,18,16,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step158015 : Forces 17 181 18 [1,3,10,0,8,0,9,0,12,11,6,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step172649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172650⟩, True.intro⟩, step172651⟩, True.intro⟩, step172652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132565 : Forces 17 181 17 [1,3,10,0,8,0,9,0,12,11,6,0,16,15,5,2] [] Required := by
  refine advance 9 11 ?_ step158015
  decide +kernel

theorem step104915 : Forces 17 181 16 [1,3,10,0,8,0,9,0,12,11,6,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step132560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132561⟩, True.intro⟩, step132562⟩, True.intro⟩, step132563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132564⟩, step132565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84588 : Forces 17 181 15 [1,3,10,0,8,0,9,0,12,11,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104910⟩, True.intro⟩, step104911⟩, True.intro⟩, step104912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104913⟩, step104914⟩, step104915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68123 : Forces 17 181 14 [1,3,10,0,8,0,9,0,12,11,6,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step84588
  decide +kernel

theorem step48004 : Forces 17 181 13 [1,3,10,0,8,0,9,0,12,11,6,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step68123
  decide +kernel

theorem step48005 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,11,6,12,0,0,5,2] [] Required := by
  refine priced 9999 [(397,p 0x86141ac20d5906a8db2620e54931488e41872083902),(133,p 0x86141ac20d58d6a8db2620e4c831478c41862083102),(132,p 0x4309ad60d6accae520e44731458a41852082902),(133,p 0x2135ad2689083863182108),(331,p 0x84d6b499084063182108),(132,p 0x3e6b5a4c8420318c),(133,p 0x4210)] ?_
  decide +kernel

theorem step48006 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,11,6,0,12,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x8507350a0c590628db25a0e54931488e41872083902),(85,p 0x850734d9ac58c628baa4a0e44731458a41852082902),(678,p 0x39ce264210)] ?_
  decide +kernel

theorem step48007 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,11,6,0,0,12,5,2] [] Required := by
  refine collision 9 11 13 15 17 ?_
  decide +kernel

theorem step25905 : Forces 17 181 12 [1,3,10,0,8,0,9,0,0,11,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48001⟩, True.intro⟩, step48002⟩, True.intro⟩, step48003⟩, step48004⟩, True.intro⟩, True.intro⟩, step48005⟩, step48006⟩, step48007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25906 : Forces 17 181 12 [1,3,10,0,8,0,9,0,0,0,6,11,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x10c2835841ab3adb25a0e54931478e41872083902),(337,p 0x10c2835841ab3adb25a0e4c931478e41872083902),(113,p 0x10c2835841ab36cb25a0e4c931478c41862083102),(112,p 0x10c2835841ab36cb25a0e4c831468a41852082902),(113,p 0x84d6b4ba689083863182108),(224,p 0x2135ad2a99084063182108),(450,p 0xe738aa64210)] ?_
  decide +kernel

theorem step48008 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,0,6,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36cb25a0e54931478c41862083102),(4,p 0x10a0e6a1418b36cae5a0e54831478c41862083102),(12,p 0x10a0e6a1398b36cae520e4c831478c41852082902),(8,p 0x10a0e69b318b32baa4a0e44731458841842082102),(4,p 0x20e719318b2eaa2420e3c63142108),(2,p 0x839c318c2a99084063182108)] ?_
  decide +kernel

theorem step48009 : Forces 17 181 13 [1,3,10,12,8,0,9,0,0,0,6,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b6592d072a498a1cc40c61863083182),(4,p 0x8507350a0c59b6572d072a418a1cc40c61863083182),(12,p 0x2141cd4273166d95ca41c99062873103186),(8,p 0x850734d98c5995d5250722398a),(4,p 0x10738c98c59755121071e318a),(2,p 0x41ce18c6154c8420318c)] ?_
  decide +kernel

theorem step48010 : Forces 17 181 13 [1,3,10,0,8,12,9,0,0,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x8507350a0c59b6572d0714830941478e41862083102),(666,p 0x41ce3263165d544841c2108)] ?_
  decide +kernel

theorem step48011 : Forces 17 181 13 [1,3,10,0,8,0,9,12,0,0,6,0,11,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x8507350a0c59b64b4a05a4e4c931478c41862083102),(769,p 0x39ce2a4a52),(770,p 0x5294)] ?_
  decide +kernel

theorem step48012 : Forces 17 181 13 [1,3,10,0,8,0,9,0,12,0,6,0,11,0,5,2] [] Required := by
  refine priced 9998 [(638,p 0x8507350a0c59b35492e5a0e4c931478c41862083102),(213,p 0x850734d9ac5992d492a4a0e44731458a41852082902),(638,p 0x39ce14a508420318c),(426,p 0x1ce70a5284210)] ?_
  decide +kernel

theorem step104916 : Forces 17 181 16 [1,3,10,0,8,0,9,0,0,12,6,0,11,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step104917 : Forces 17 181 16 [1,3,10,15,8,0,9,0,0,12,6,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step104918 : Forces 17 181 16 [1,3,10,0,8,15,9,0,0,12,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(488,p 0x42839a85062c83146d92d0714830941478e41872083902),(244,p 0x42839a6cd62c63145d5250710830841468a41852082902),(1219,p 0x39ce264210)] ?_
  decide +kernel

theorem step132566 : Forces 17 181 17 [1,3,10,0,8,0,9,15,0,12,6,0,11,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x42839a6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x839c64c62c52523c63142108),(2,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step132567 : Forces 17 181 17 [1,3,10,16,8,0,9,15,0,12,6,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step132568 : Forces 17 181 17 [1,3,10,0,8,16,9,15,0,12,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step158016 : Forces 17 181 18 [1,3,10,0,8,0,9,15,16,12,6,0,11,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(4,p 0x8507350a0c58d628631254831478c41862083102),(12,p 0x85073509cc58d62863124c831478c41852082902),(8,p 0x42839a6cc62c631444731458841842082102),(4,p 0x41ce3263163c63142108),(2,p 0x41ce18c6063182108)] ?_
  decide +kernel

theorem step158017 : Forces 17 181 18 [1,3,10,17,8,0,9,15,16,12,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step158018 : Forces 17 181 18 [1,3,10,0,8,17,9,15,16,12,6,0,11,0,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step158019 : Forces 17 181 18 [1,3,10,0,8,0,9,15,16,12,6,17,11,0,5,2] [] Required := by
  refine collision 8 10 11 13 28 ?_
  decide +kernel

theorem step158020 : Forces 17 181 18 [1,3,10,0,8,0,9,15,16,12,6,0,11,17,5,2] [] Required := by
  refine collision 6 8 13 16 24 ?_
  decide +kernel

theorem step132569 : Forces 17 181 17 [1,3,10,0,8,0,9,15,16,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step158016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158017⟩, True.intro⟩, step158018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158019⟩, True.intro⟩, step158020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132570 : Forces 17 181 17 [1,3,10,0,8,0,9,15,0,12,6,16,11,0,5,2] [] Required := by
  refine priced 9998 [(571,p 0x10a0e690730839664c4a05a4e4c831478c41862083102),(286,p 0x10a0e6907307b9664b4a05a4e4c831468a41852082902)] ?_
  decide +kernel

theorem step132571 : Forces 17 181 17 [1,3,10,0,8,0,9,15,0,12,6,0,11,16,5,2] [] Required := by
  refine priced 13 [(1,p 0x85062c6b1464b4a05a4e4c831478c41862083102),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step104919 : Forces 17 181 16 [1,3,10,0,8,0,9,15,0,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step132566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132567⟩, True.intro⟩, step132568⟩, True.intro⟩, True.intro⟩, step132569⟩, True.intro⟩, True.intro⟩, step132570⟩, True.intro⟩, step132571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104920 : Forces 17 181 16 [1,3,10,0,8,0,9,0,15,12,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(55,p 0x42839a85062c7b143589325a0e5ca31488e41872083902),(494,p 0x42839a85062c731435892e5a0e4c931478c41862083102),(330,p 0x2141cd366b16318a2a4a0e44731458a41852082902),(824,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step104921 : Forces 17 181 16 [1,3,10,0,8,0,9,0,0,12,6,15,11,0,5,2] [] Required := by
  refine priced 9996 [(263,p 0x42839a41cc20e590728db25a0e54931478c41862083102),(132,p 0x2141cd20e61072ccb25a0e54931478c41862083102),(263,p 0x2141cd20e61072ccae5a0e4c831478c41862083102),(131,p 0x2141cd20e60e72ccae520e4c831478c41852082902)] ?_
  decide +kernel

theorem step104922 : Forces 17 181 16 [1,3,10,0,8,0,9,0,0,12,6,0,11,15,5,2] [] Required := by
  refine priced 9997 [(504,p 0x10a0c58e628cae5a0e4c831478c41862083102),(84,p 0x109cc58d628cae520e44831468a41852082902),(336,p 0xe9ac58c628baa4a0e44731458a41852082902),(1681,p 0x4c8420318c)] ?_
  decide +kernel

theorem step84589 : Forces 17 181 15 [1,3,10,0,8,0,9,0,0,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step104917⟩, True.intro⟩, step104918⟩, True.intro⟩, step104919⟩, step104920⟩, True.intro⟩, True.intro⟩, step104921⟩, True.intro⟩, step104922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68124 : Forces 17 181 14 [1,3,10,0,8,0,9,0,0,12,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step84589
  decide +kernel

theorem step48013 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,12,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step68124
  decide +kernel

theorem step48014 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,0,6,12,11,0,5,2] [] Required := by
  refine priced 10001 [(49,p 0x850734839841cb42db25a0e54931478c41862083102),(145,p 0x850734839841cb36cb25a0e54931478c41862083102),(49,p 0x850734839841cb36cb25a0e54831478c41862083102),(267,p 0x850734839841cb36cae5a0e54831478c41862083102),(48,p 0x850734839841cb36cae5a0e4c831478c41852082902),(219,p 0x850734839839cb36cae520e4c831478c41852082902),(48,p 0x850734839839cb36cae520e4c831468a41852082902),(122,p 0x42739a5d344841c318c)] ?_
  decide +kernel

theorem step48015 : Forces 17 181 13 [1,3,10,0,8,0,9,0,0,0,6,0,11,12,5,2] [] Required := by
  refine priced 10001 [(769,p 0x21398b36baa4a0e44831468a41852082902),(385,p 0x1d358b32ba64a0e44731458a41852082902),(2692,p 0x154c8420318c)] ?_
  decide +kernel

theorem step25907 : Forces 17 181 12 [1,3,10,0,8,0,9,0,0,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step48008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48009⟩, True.intro⟩, step48010⟩, True.intro⟩, step48011⟩, step48012⟩, step48013⟩, True.intro⟩, step48014⟩, True.intro⟩, step48015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25908 : Forces 17 181 12 [1,3,10,0,8,0,9,0,0,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a99084063182108)] ?_
  decide +kernel

theorem step10524 : Forces 17 181 11 [1,3,10,0,8,0,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step25900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25901⟩, True.intro⟩, step25902⟩, True.intro⟩, step25903⟩, step25904⟩, step25905⟩, True.intro⟩, step25906⟩, step25907⟩, step25908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10525 : Forces 17 181 11 [1,3,0,10,8,0,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(60,p 0x21861418b3edb2620e5ca31449883c718838c2),(29,p 0x21861418b36cae5a0e548314398834618830c2),(715,p 0x21861398b36cae520e4c8314398834518828c2),(148,p 0x2185b318b32bae520e44731439882c518828c2),(30,p 0x21759318b32baa4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step10526 : Forces 17 181 11 [1,3,0,0,8,10,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(127,p 0x21861418b42eb25a0e2d061682913c718838c2),(106,p 0x21861418b36cb25a0e2d061482913c718838c2),(42,p 0x21861418b36cb25a0e290612828f34618830c2),(106,p 0x21861418b36cae5a0e290612828f34618830c2),(275,p 0x21861418b36cae5a0e290610828f34618830c2),(21,p 0x10c2d98c5975d3210710830b1c318818c2),(21,p 0x10c2c98c597553210710830b1c318818c2),(22,p 0x86164c62cbaa990838b1c318818c2),(412,p 0x85b318c2a99084091c318818c2)] ?_
  decide +kernel

end Pure17L181
