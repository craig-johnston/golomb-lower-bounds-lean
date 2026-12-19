import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11000 : Forces 20 259 16 [1,3,6,0,0,0,11,12,0,0,0,13,0,8,0,0,14,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0fbad98940b49caa688e41872083902),(1,p 0x13ce9bdc8cf6b0fbad98940b49caa678e41862083102),(1,p 0x13ce83dc7cf6b0eb6c96940a49c9a268a41852082902),(1,p 0x13c27bdc74e6b0db2a94940949c89a58841842082102),(1,p 0x213def1ad6975494a46962108)] ?_
  decide +kernel

theorem step11001 : Forces 20 259 16 [1,3,6,15,0,0,11,12,0,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine collision 2 4 16 19 21 ?_
  decide +kernel

theorem step11002 : Forces 20 259 16 [1,3,6,0,15,0,11,12,0,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 10003 [(326,p 0x9e74dee4683587dd6cc4a0624e54931488e41872083902),(109,p 0x9e741ee3e7b5875b64b4a0524e4c831468a41852082902),(435,p 0x9e341ee3e73586d95ca4a04a4e44731458a41852082902),(434,p 0x213def1cd6975494a4318c),(653,p 0x213def1ad6975494a4318c)] ?_
  decide +kernel

theorem step11003 : Forces 20 259 16 [1,3,6,0,0,15,11,12,0,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 10002 [(192,p 0x9e74dee4683587dd6cc4a05a4e29262678e41872083902),(385,p 0x9e74dee4283587dd6cc4a05a4e29262678e41862083102),(192,p 0x2784f7b8e9cd6195d525281a48841842082102),(193,p 0x257cf7b8e9cd6195d525281a48841842082102),(192,p 0x213def1ad6975494a4294a)] ?_
  decide +kernel

theorem step14635 : Forces 20 259 17 [1,3,6,0,0,0,11,12,15,0,0,13,0,8,0,0,14,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587dd354918a40b51caa688e41872083902),(1,p 0x9e74dee467b587dd354918a40b51caa678e41862083102),(1,p 0x9e741ee3e7b5875b314916a40a51c9a268a41852082902),(1,p 0x4f09ef71d39ac36c94a48a52089a58841842082102),(1,p 0x84f7bc6b5a5ca5286962108)] ?_
  decide +kernel

theorem step14636 : Forces 20 259 17 [1,3,6,16,0,0,11,12,15,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a294a1a294a)] ?_
  decide +kernel

theorem step14637 : Forces 20 259 17 [1,3,6,0,16,0,11,12,15,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 10003 [(278,p 0x4f3a6f72741ac3ee9aa48c5205a8e54931488e41872083902),(139,p 0x4f3a6f7233dac3ee9aa48c5205a8e54931478e41862083102),(416,p 0x4f0a0f71f39ac36c96a48a520528e44731458a41852082902),(834,p 0x84f7bc6b5a5ca528318c)] ?_
  decide +kernel

theorem step14638 : Forces 20 259 17 [1,3,6,0,0,16,11,12,15,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine collision 5 7 7 9 27 ?_
  decide +kernel

theorem step14639 : Forces 20 259 17 [1,3,6,0,0,0,11,12,15,16,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 9998 [(9,p 0x4f3a6f72745ac3e7ad439691ab40c59cbaa89041882084102),(384,p 0x4f3a6f7213dac3a72d4316918b40b59caa678c41862083102),(257,p 0x13c283dc7ce6b0d98b50b5a489e58a41852082902),(173,p 0x9e13dee3a735864b5a889a58841842082102),(330,p 0x8df3dee3a6b5864b5a879648841842082102),(585,p 0x85f3dee1cd68b5ac6962108),(1190,p 0x84f7bc6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step14640 : Forces 20 259 17 [1,3,6,0,0,0,11,12,15,0,16,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 10000 [(119,p 0x4f3a6f72341ac1ed59d354918a40c51caa688e41872083902),(257,p 0x4f3a6f7213dac1ed59d314918a40b51caa678c41862083102),(416,p 0x4f1a0f71f39ac1cd5992d4914a40a51c99e58a41852082902),(198,p 0x9e13dee3a73585ca52489a48841842082102),(20,p 0x8df3dee3a6b585ca52479648841842082102),(436,p 0x85f3dee1cd68a5286962108),(495,p 0x84f7bc6b5a294a1a294a)] ?_
  decide +kernel

theorem step14641 : Forces 20 259 17 [1,3,6,0,0,0,11,12,15,0,0,13,16,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde5ca5286962108)] ?_
  decide +kernel

theorem step14642 : Forces 20 259 17 [1,3,6,0,0,0,11,12,15,0,0,13,0,8,16,0,14,5,2] [] Required := by
  refine priced 25 [(1,p 0x4e9c1e4e0e4283587dd354918a40b51caa678e41862083102),(1,p 0x4e9c1e460e3e7b58759314914a40a51c9a268a41852082902),(1,p 0x42103a6b5865529491e5922106)] ?_
  decide +kernel

theorem step14643 : Forces 20 259 17 [1,3,6,0,0,0,11,12,15,0,0,13,0,8,0,16,14,5,2] [] Required := by
  refine priced 9999 [(526,p 0x2745ee3e7b58759314914a40a51c9a268a41852082902),(1053,p 0x10a0f71d39ac36c94a48a52089e58841842082102),(526,p 0x3def1ad697294a1a294a)] ?_
  decide +kernel

theorem step11004 : Forces 20 259 16 [1,3,6,0,0,0,11,12,15,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step14635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14636⟩, step14637⟩, step14638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14639⟩, step14640⟩, True.intro⟩, step14641⟩, True.intro⟩, step14642⟩, step14643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14644 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,15,0,13,0,8,0,0,14,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x9e74dee467b587ce5a8d98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x9e13dee3a73586cc5a8a94940949c89a58841842082102),(1,p 0x427bde35ad16b5894a46962108)] ?_
  decide +kernel

theorem step14645 : Forces 20 259 17 [1,3,6,16,0,0,11,12,0,15,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78d6b45ad625291a294a)] ?_
  decide +kernel

theorem step14646 : Forces 20 259 17 [1,3,6,0,16,0,11,12,0,15,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 10004 [(58,p 0x4f3a6f72745ac3e7ad474d4a0624e54a31488e41872083902),(231,p 0x4f3a6f72341ac3e72d46cc4a05a4e54931478e41872083902),(116,p 0x4f3a6f72141ac3e72d46cc4a05a4e54931478e41862083102),(173,p 0x4f1a0f71f39ac3662d45ca4a04a4e44731458a41852082902),(289,p 0x4f0a0f71f39ac3662d45ca4a04a4e44731458a41852082902),(925,p 0x427bde35ad16b5894a4318c)] ?_
  decide +kernel

theorem step14647 : Forces 20 259 17 [1,3,6,0,0,16,11,12,0,15,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 9995 [(74,p 0x4f3a6f7274dac427ad474d4a0624e2d262a89041882084102),(298,p 0x4f3a6f72341ac3e72d46cc4a0624e29262678e41872083902),(148,p 0x4f3a6f72341ac3e72d46cc4a05a4e29262678e41872083902),(38,p 0x2784f7b8e9cd61b316a2a525025271a58841842082102),(297,p 0x2784f7b8e9cd619316a2a4a5025271a48841842082102),(74,p 0x427bde35ad16b5894a4294a),(75,p 0x1ef78d6b44a52)] ?_
  decide +kernel

theorem step14648 : Forces 20 259 17 [1,3,6,0,0,0,11,12,16,15,0,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 9998 [(9,p 0x4f3a6f72745ac3e7ad439691ab40c59cbaa89041882084102),(384,p 0x4f3a6f7213dac3a72d4316918b40b59caa678c41862083102),(257,p 0x13c283dc7ce6b0d98b50b5a489e58a41852082902),(173,p 0x9e13dee3a735864b5a889a58841842082102),(330,p 0x8df3dee3a6b5864b5a879648841842082102),(585,p 0x85f3dee1cd68b5ac6962108),(1190,p 0x84f7bc6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step14649 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,15,16,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 9997 [(119,p 0x4f3a6f72745ac20d58f6a8e9a940c49cbaa89041882084102),(357,p 0x4f3a6f7213dac1ed58e6a8c98940b49caa278c41862083102),(119,p 0x278507b8f9cd60e6acb94940949c89e58a41852082902),(238,p 0x278507b8f9cd60d6acb94940949c89e58a41842082102),(119,p 0x13c27bdc74e6b0a92940949c89a58841842082102),(358,p 0x84f7bc6b5a25291a294a)] ?_
  decide +kernel

theorem step14650 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,15,0,13,16,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def16b5894a46962108)] ?_
  decide +kernel

theorem step14651 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,15,0,13,0,8,16,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x842035ad16b5894a46962108)] ?_
  decide +kernel

theorem step14652 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,15,0,13,0,8,0,16,14,5,2] [] Required := by
  refine priced 10002 [(228,p 0x274dee4e83587ce5a8d98940b49caa688e41872083902),(48,p 0x274dee427b5874e5a8c98940b49caa278c41862083102),(163,p 0x274dee427b5874e5a8c96940a49c9a268a41852082902),(179,p 0x2341ee3e735874c5a8b94940a49c89e58a41852082902),(520,p 0x2141ee3a735864c5a8a94940949c89e58841842082102),(472,p 0xd6b45ad625291a294a)] ?_
  decide +kernel

theorem step11005 : Forces 20 259 16 [1,3,6,0,0,0,11,12,0,15,0,13,0,8,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step14644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14645⟩, step14646⟩, step14647⟩, True.intro⟩, True.intro⟩, step14648⟩, True.intro⟩, step14649⟩, True.intro⟩, step14650⟩, True.intro⟩, step14651⟩, step14652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14653 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,0,15,13,0,8,0,0,14,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83583dab3ad98940b49caa688e41872083902),(1,p 0x9e74dee467b583dab3ad98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5839ab36c96940a49c9a268a41852082902),(1,p 0x9e13dee3a735835ab32a94940949c89a58841842082102),(1,p 0x84f7bc6b5a5494a46962108)] ?_
  decide +kernel

theorem step14654 : Forces 20 259 17 [1,3,6,16,0,0,11,12,0,0,15,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def1ad69525291a294a)] ?_
  decide +kernel

theorem step14655 : Forces 20 259 17 [1,3,6,0,16,0,11,12,0,0,15,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 10002 [(345,p 0x4f3a6f72341ac1ed59d6cc4a0624e54931488e41872083902),(172,p 0x4f1a0f71f39ac1cd5995ca4a0524e44731458a41852082902),(345,p 0x4f1a0f71f39ac1cd5995ca4a04a4e44731458a41852082902),(1207,p 0x84f7bc6b5a5494a4318c)] ?_
  decide +kernel

theorem step14656 : Forces 20 259 17 [1,3,6,0,0,16,11,12,0,0,15,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 100 [(1,p 0x4f3a6f72745ac20d59f74d4a0624e2d262a89041882084102),(3,p 0x4f3a6f72741ac1ed59d6cc4a0624e2d262688e41872083902),(1,p 0x4f3a6f72341ac1ed59d6cc4a0624e2d262688e41872083902),(3,p 0x13c27bdc74e6b0baa4a5025271a48841842082102)] ?_
  decide +kernel

theorem step14657 : Forces 20 259 17 [1,3,6,0,0,0,11,12,16,0,15,13,0,8,0,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step14658 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,16,15,13,0,8,0,0,14,5,2] [] Required := by
  refine priced 9997 [(119,p 0x4f3a6f72745ac20d58f6a8e9a940c49cbaa89041882084102),(357,p 0x4f3a6f7213dac1ed58e6a8c98940b49caa278c41862083102),(119,p 0x278507b8f9cd60e6acb94940949c89e58a41852082902),(238,p 0x278507b8f9cd60d6acb94940949c89e58a41842082102),(119,p 0x13c27bdc74e6b0a92940949c89a58841842082102),(358,p 0x84f7bc6b5a25291a294a)] ?_
  decide +kernel

theorem step14659 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,0,15,13,16,8,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde5494a46962108)] ?_
  decide +kernel

theorem step14660 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,0,15,13,0,8,16,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x108406b5a5494a46962108)] ?_
  decide +kernel

theorem step14661 : Forces 20 259 17 [1,3,6,0,0,0,11,12,0,0,15,13,0,8,0,16,14,5,2] [] Required := by
  refine priced 10001 [(147,p 0x274dee4a83583dab3ad98940c49caa688e41872083902),(221,p 0x274dee427b583dab3ac98940b49caa678c41862083102),(220,p 0x274dee427b5839ab36c96940a49c9a268c41852082902),(74,p 0x2341ee3e735839ab32b94940949c89e58a41852082902),(367,p 0x213dee3a735835ab32a92940949c89a58841842082102),(442,p 0x1ad69525291a294a)] ?_
  decide +kernel

theorem step11006 : Forces 20 259 16 [1,3,6,0,0,0,11,12,0,0,15,13,0,8,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step14653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14654⟩, step14655⟩, step14656⟩, True.intro⟩, True.intro⟩, step14657⟩, step14658⟩, True.intro⟩, True.intro⟩, step14659⟩, True.intro⟩, step14660⟩, step14661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11007 : Forces 20 259 16 [1,3,6,0,0,0,11,12,0,0,0,13,15,8,0,0,14,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step11008 : Forces 20 259 16 [1,3,6,0,0,0,11,12,0,0,0,13,0,8,15,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 23 ?_
  decide +kernel

theorem step11009 : Forces 20 259 16 [1,3,6,0,0,0,11,12,0,0,0,13,0,8,0,15,14,5,2] [] Required := by
  refine priced 9999 [(526,p 0x4e9bdc84f6b0eb6c96940a49c9a268a41852082902),(1053,p 0x427bdc74e6b0cb2a92940949c89e58841842082102),(526,p 0x6b5a5d525291a294a)] ?_
  decide +kernel

theorem step7580 : Forces 20 259 15 [1,3,6,0,0,0,11,12,0,0,0,13,0,8,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step11000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11001⟩, step11002⟩, step11003⟩, True.intro⟩, True.intro⟩, step11004⟩, step11005⟩, step11006⟩, True.intro⟩, step11007⟩, True.intro⟩, step11008⟩, step11009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5030 : Forces 20 259 14 [1,3,6,0,0,0,11,12,0,0,0,0,13,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x4f3ce9bdc4ded42fbae9a940b49caa688e41872083902),(42,p 0x4f3ce9bdc4ded42fbad98940b49caa688e41872083902),(28,p 0x4f3ce9bdc41ed3eebac96940b49c9a268c41862083102),(65,p 0x4f3c283dc3ded3aeb2b94940949c89a58a41852082902),(75,p 0x4f3c27bdc3ded3adb2b94940949c89a58841842082102),(66,p 0x4f3c27bdc3ded3adaeb94940949c89a58841842082102),(75,p 0x279e13dee3adaea94940949c89a58841842082102),(47,p 0x13c27bde6575c94a46962108),(215,p 0x13c27bde6575494a46962108),(47,p 0x13a108195d525291a294a),(56,p 0x4e84206575494a4294a)] ?_
  decide +kernel

theorem step5031 : Forces 20 259 14 [1,3,6,0,0,0,11,12,0,0,0,0,0,8,13,0,0,5,2] [] Required := by
  refine priced 10006 [(94,p 0x4f3a707938393c2fbad98940b49caa688e41872083902),(379,p 0x4f3a707938391c2fbad98940b49caa678e41862083102),(33,p 0x4f3a707938390befbac98940b49caa678c41862083102),(32,p 0x4f3a707938390befbac98940b49caa278c41862083102),(24,p 0x4f3a707938390befbac98940b49c9a278c41862083102),(33,p 0x4f3a707938390befb6c98940b49c9a278c41862083102),(56,p 0x4f3a70790838fbedb2b94940a49c99e58a41852082902),(14,p 0x4f3a30790838fbadb2b94940949c89a58a41852082902),(140,p 0x4e842075b6575494a079648841842082102),(394,p 0x13a1081b6575494a46962108)] ?_
  decide +kernel

theorem step5032 : Forces 20 259 14 [1,3,6,0,0,0,11,12,0,0,0,0,0,8,0,13,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x4e9c609d37b93c2fbad98940c49caa688e41872083902),(128,p 0x4e9c609d37b90beebac96940b49c9a268c41852082902),(256,p 0x4e9c608507b8ebadb2b94940949c89e58a41842082102),(128,p 0x4e9c6084f7b8ebadb2a94940949c89a58841842082102),(129,p 0x9c626d95d525291a294a)] ?_
  decide +kernel

theorem step5033 : Forces 20 259 14 [1,3,6,0,0,0,11,12,0,0,0,0,0,8,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef79b6575494a46962108)] ?_
  decide +kernel

end Pure20L259
