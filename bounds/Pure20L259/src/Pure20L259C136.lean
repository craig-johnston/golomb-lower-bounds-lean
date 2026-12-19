import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9510 : Forces 20 259 16 [1,3,6,0,0,0,11,14,0,0,8,0,0,12,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9e13d8b3ad98940b49caa688e41872083902),(1,p 0x13ce9bdc8df3d8b3ad98940b49caa678e41862083102),(1,p 0x13ce83dc7df398b36c96940a49c9a268a41852082902),(1,p 0x13c27bdc75d358b32a94940949c89a58841842082102),(1,p 0x213def3663185494a46962108)] ?_
  decide +kernel

theorem step9511 : Forces 20 259 16 [1,3,6,15,0,0,11,14,0,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step9512 : Forces 20 259 16 [1,3,6,0,15,0,11,14,0,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(178,p 0x9e74dee46f9ec59d6cc4a05a4e54931488e41872083902),(213,p 0x9e74dee42f9ec59d64c4a05a4e4c831478c41862083102),(107,p 0x9e741ee3ef9cc59b64b4a0524e4c831468a41852082902),(107,p 0x9e741ee3ee9cc59b5cb4a0524e4c831468a41852082902),(285,p 0x9e341ee3ee9cc5995ca4a04a4e44831458a41852082902),(818,p 0x213def3663185494a4318c)] ?_
  decide +kernel

theorem step9513 : Forces 20 259 16 [1,3,6,0,0,15,11,14,0,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcd98c6152529162108)] ?_
  decide +kernel

theorem step13006 : Forces 20 259 17 [1,3,6,0,0,0,11,14,15,0,8,0,0,12,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4f09ec59d354918a40b51caa688e41872083902),(1,p 0x9e74dee46f9ec59d354918a40b51caa678e41862083102),(1,p 0x9e741ee3ef9cc59b314916a40a51c9a268a41852082902),(1,p 0x4f09ef71d74d62cc94a48a52089a58841842082102),(1,p 0x84f7bcd98c60a5286962108)] ?_
  decide +kernel

theorem step13007 : Forces 20 259 17 [1,3,6,16,0,0,11,14,15,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step13008 : Forces 20 259 17 [1,3,6,0,16,0,11,14,15,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10004 [(217,p 0x4f3a6f7237cf62ce9aa48c5205a8e54931488e41872083902),(218,p 0x4f3a6f7237cf62ce98a48c5205a8e4c931478c41862083102),(217,p 0x278d07b8fba731664b5245a9044731458a41852082902),(218,p 0x278507b8fba731664b524529044731458a41852082902),(1087,p 0x84f7bcd98c60a528318c)] ?_
  decide +kernel

theorem step13009 : Forces 20 259 17 [1,3,6,0,0,16,11,14,15,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 9999 [(94,p 0x4f3a6f7257cf62ce9aa48c5205a8e2d462688e41872083902),(378,p 0x4f3a6f7237cf62ce9aa48c5205a8e29462678e41862083102),(94,p 0x4f3a6f7217cf62ce98a48c5205a8e29462678e41862083102),(283,p 0x9e13dee3ad98c59729491a48841842082102),(660,p 0x84f7bceb26316294a162108)] ?_
  decide +kernel

theorem step13010 : Forces 20 259 17 [1,3,6,0,0,0,11,14,15,16,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x4f3a6f72784f62c7314358918c40c61cba688e41872083902),(21,p 0x279d37b93be7b16398a1ac48c620ba688e41872083902),(267,p 0x279d37b91be7b16398a1ac48c620aa678e41862083102),(80,p 0x279d37b91be7b16398a1ac48c6209a678e41862083102),(32,p 0x279d37b91be7b16398a18c48c6209a278c41862083102),(55,p 0x13ce8bdc7df398b1ac50c6249a268a41852082902),(184,p 0x9e741ee3ee9cc58d6289a268a41852082902),(29,p 0x9e741ee3ee9cc58d62899e68a41852082902),(182,p 0x9e13dee3ee9ac58c62889e58841842082102),(11,p 0x4f09ef71f6cd62c89a58841842082102),(10,p 0x4f09ef71f6cd62c89a48841842082102),(11,p 0x4f09ef71d6cd62c89a48841842082102),(44,p 0x46f9ef71d6cd62c79648841842082102),(42,p 0x109ef79d64c62c7962108),(45,p 0x109ef79b64c62c6962108)] ?_
  decide +kernel

theorem step13011 : Forces 20 259 17 [1,3,6,0,0,0,11,14,15,0,8,16,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def1ad68a5286962108)] ?_
  decide +kernel

theorem step15994 : Forces 20 259 18 [1,3,6,0,0,0,11,14,15,0,8,0,16,12,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a40b51caa688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a40b51caa678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a40a51c9a268a41852082902),(1,p 0x13c27bdc74d62cc94a48a52089a58841842082102),(1,p 0x213def18c60a5286962108)] ?_
  decide +kernel

theorem step15995 : Forces 20 259 18 [1,3,6,17,0,0,11,14,15,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6318294a1a294a)] ?_
  decide +kernel

theorem step15996 : Forces 20 259 18 [1,3,6,0,17,0,11,14,15,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine priced 10008 [(313,p 0x279d37b893da7cf62ce9aa48c5205a8e54931478e41872083902),(312,p 0x13c67bdc3ded3a731664b524529044731458a41852082902),(313,p 0x13c67bdc3ded3a6b1664b524529044731458a41852082902),(1562,p 0x213def18c60a528318c)] ?_
  decide +kernel

theorem step15997 : Forces 20 259 18 [1,3,6,0,0,17,11,14,15,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 28 ?_
  decide +kernel

theorem step15998 : Forces 20 259 18 [1,3,6,0,0,0,11,14,15,17,8,0,16,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step15999 : Forces 20 259 18 [1,3,6,0,0,0,11,14,15,0,8,17,16,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step16000 : Forces 20 259 18 [1,3,6,0,0,0,11,14,15,0,8,0,16,12,17,0,13,5,2] [] Required := by
  refine collision 7 9 13 15 29 ?_
  decide +kernel

theorem step16001 : Forces 20 259 18 [1,3,6,0,0,0,11,14,15,0,8,0,16,12,0,17,13,5,2] [] Required := by
  refine priced 10000 [(833,p 0x13a0f70f7b4e9cc5992d4916a40a51c9a258a41852082902),(834,p 0x213dee366b165ca52489a48841842082102),(833,p 0xf7bc6318294a1a294a)] ?_
  decide +kernel

theorem step13012 : Forces 20 259 17 [1,3,6,0,0,0,11,14,15,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step15994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15995⟩, step15996⟩, step15997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15998⟩, True.intro⟩, step15999⟩, True.intro⟩, True.intro⟩, step16000⟩, step16001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13013 : Forces 20 259 17 [1,3,6,0,0,0,11,14,15,0,8,0,0,12,16,0,13,5,2] [] Required := by
  refine priced 10004 [(439,p 0x4e9c1e4e0e46f9ec59d354918a40b51caa678e41862083102),(109,p 0x4e9c1e4e0e42f9ec59b314916a40b51c9a278c41862083102),(154,p 0x4e9c1e4e0e42f9ec59b314916a40b51c9a268a41852082902),(87,p 0x46103ad98c58b52879648841842082102),(88,p 0x46103ac98c58b52879648841842082102),(88,p 0x42103ac98c58b52879648841842082102),(351,p 0x1b318c1a294a)] ?_
  decide +kernel

theorem step13014 : Forces 20 259 17 [1,3,6,0,0,0,11,14,15,0,8,0,0,12,0,16,13,5,2] [] Required := by
  refine collision 7 9 15 17 29 ?_
  decide +kernel

theorem step9514 : Forces 20 259 16 [1,3,6,0,0,0,11,14,15,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13007⟩, step13008⟩, step13009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13010⟩, True.intro⟩, step13011⟩, step13012⟩, True.intro⟩, step13013⟩, step13014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9515 : Forces 20 259 16 [1,3,6,0,0,0,11,14,0,15,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcd98c6094a46962108)] ?_
  decide +kernel

theorem step9516 : Forces 20 259 16 [1,3,6,0,0,0,11,14,0,0,8,15,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a5494a46962108)] ?_
  decide +kernel

theorem step13015 : Forces 20 259 17 [1,3,6,0,0,0,11,14,0,0,8,0,15,12,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6a13d8b3ad98940b49caa688e41872083902),(1,p 0x9e74dee22f69f3d8b3ad98940b49caa678e41862083102),(1,p 0x9e741ee1ef69f398b36c96940a49c9a268a41852082902),(1,p 0x4f09ef71d358b32a94940949c89a58841842082102),(1,p 0x84f7bc63185494a46962108)] ?_
  decide +kernel

theorem step13016 : Forces 20 259 17 [1,3,6,16,0,0,11,14,0,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 25 ?_
  decide +kernel

theorem step13017 : Forces 20 259 17 [1,3,6,0,16,0,11,14,0,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine priced 10005 [(174,p 0x4f3a6f7137b50a0c59f74d4a0624e5ca31489041882084102),(87,p 0x4f3a6f7137b4f9ec59d6cc4a05a4e54931488e41872083902),(174,p 0x4f3a0f70f7b4e9cc59b5cb4a0524e4c831468a41852082902),(435,p 0x4f1a0f70f7b4e9cc5995ca4a04a4e44731458a41852082902),(869,p 0x84f7bc63185494a4318c)] ?_
  decide +kernel

theorem step13018 : Forces 20 259 17 [1,3,6,0,0,16,11,14,0,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step16002 : Forces 20 259 18 [1,3,6,0,0,0,11,14,16,0,8,0,15,12,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a40b51caa688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a40b51caa678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a40a51c9a268a41852082902),(1,p 0x13c27bdc74d62cc94a48a52089a58841842082102),(1,p 0x213def18c60a5286962108)] ?_
  decide +kernel

theorem step16003 : Forces 20 259 18 [1,3,6,17,0,0,11,14,16,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine collision 0 4 12 14 27 ?_
  decide +kernel

theorem step16004 : Forces 20 259 18 [1,3,6,0,17,0,11,14,16,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine priced 10008 [(313,p 0x279d37b893da7cf62ce9aa48c5205a8e54931478e41872083902),(312,p 0x13c67bdc3ded3a731664b524529044731458a41852082902),(313,p 0x13c67bdc3ded3a6b1664b524529044731458a41852082902),(1562,p 0x213def18c60a528318c)] ?_
  decide +kernel

theorem step16005 : Forces 20 259 18 [1,3,6,0,0,17,11,14,16,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine priced 10006 [(303,p 0x279d37b89bda84f62ce9ca48d520628e2d462688e41872083902),(152,p 0x279d37b89bda84f62ce9aa48c5205a8e2d462688e41872083902),(454,p 0x4f09ef70f7b4e9ac5972d491e58841842082102)] ?_
  decide +kernel

theorem step16006 : Forces 20 259 18 [1,3,6,0,0,0,11,14,16,17,8,0,15,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step16007 : Forces 20 259 18 [1,3,6,0,0,0,11,14,16,0,8,17,15,12,0,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step16008 : Forces 20 259 18 [1,3,6,0,0,0,11,14,16,0,8,0,15,12,17,0,13,5,2] [] Required := by
  refine priced 10005 [(170,p 0x274e0f2707138350a0c59f39491aa40c51cba688e41872083902),(76,p 0x274e0f27071383509ec59d354918a40b51caa688e41872083902),(397,p 0x274e0f270710834f9ec59d314916a40b51c9a278c41862083102),(19,p 0x274e0f270710834f9ec59b314916a40b51c9a268a41852082902),(245,p 0x42103263162d4a1e5922106)] ?_
  decide +kernel

theorem step16009 : Forces 20 259 18 [1,3,6,0,0,0,11,14,16,0,8,0,15,12,0,17,13,5,2] [] Required := by
  refine collision 7 9 15 17 30 ?_
  decide +kernel

theorem step13019 : Forces 20 259 17 [1,3,6,0,0,0,11,14,16,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16003⟩, step16004⟩, step16005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16006⟩, True.intro⟩, step16007⟩, True.intro⟩, True.intro⟩, step16008⟩, step16009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13020 : Forces 20 259 17 [1,3,6,0,0,0,11,14,0,16,8,0,15,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def18c6094a46962108)] ?_
  decide +kernel

theorem step13021 : Forces 20 259 17 [1,3,6,0,0,0,11,14,0,0,8,16,15,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde5494a46962108)] ?_
  decide +kernel

theorem step13022 : Forces 20 259 17 [1,3,6,0,0,0,11,14,0,0,8,0,15,12,16,0,13,5,2] [] Required := by
  refine priced 10006 [(55,p 0x4e9c1e4e0e2706a13d8b3ee9a940c49cba688e41872083902),(139,p 0x4e9c1e4e0e2706a13d8b3ad98940b49caa678e41872083902),(194,p 0x4e9c1e4e0e27069f3d8b3ad98940b49caa678e41872083902),(305,p 0x4e9c1e460e21069f398b36c96940a49c9a268a41852082902),(249,p 0x10840d98c5974c94a079648841842082102),(360,p 0x18c61525291a294a)] ?_
  decide +kernel

theorem step13023 : Forces 20 259 17 [1,3,6,0,0,0,11,14,0,0,8,0,15,12,0,16,13,5,2] [] Required := by
  refine priced 10003 [(310,p 0x274dee26f6a13d8b3ad98940c49cba688e41872083902),(22,p 0x274dee26f6a13d8b3ad98940b49caa678e41872083902),(133,p 0x274dee20f69f398b36c96940b49c9a268a41852082902),(265,p 0x2341ee1ef69d398b32b94940949c89e58a41852082902),(177,p 0x109ef71d358b2eb92940949c89a58841842082102),(177,p 0x3def3263165c94a47962108),(288,p 0x18c61525291a294a)] ?_
  decide +kernel

theorem step9517 : Forces 20 259 16 [1,3,6,0,0,0,11,14,0,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13016⟩, step13017⟩, step13018⟩, True.intro⟩, True.intro⟩, step13019⟩, step13020⟩, True.intro⟩, step13021⟩, True.intro⟩, True.intro⟩, step13022⟩, step13023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9518 : Forces 20 259 16 [1,3,6,0,0,0,11,14,0,0,8,0,0,12,15,0,13,5,2] [] Required := by
  refine priced 9999 [(162,p 0x9d383c9c1c9e1418b3ee9a940c49cba689041872083902),(40,p 0x9d383c9c1c8df3d8b3ad98940b49caa678e41862083102),(122,p 0x9d383c9c1c85f3d8b36c98940b49c9a678c41862083102),(202,p 0x9d383c9c1c85f3d8b36c96940b49c9a278c41862083102),(122,p 0x9d383c9c1c85f3d8b36c96940b49c9a268c41852082902),(40,p 0x9d383c841c7df398b36c96940a49c9a268a41852082902),(365,p 0x10840eb263165d325281e5922106),(40,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step9519 : Forces 20 259 16 [1,3,6,0,0,0,11,14,0,0,8,0,0,12,0,15,13,5,2] [] Required := by
  refine priced 10007 [(101,p 0x4e9bdc9e13d8b3ad98940b49caa688e41872083902),(251,p 0x4e9bdc85f398b3ac96940b49c9a278c41862083102),(201,p 0x4e8bdc85d398b36c96940a49c9a268a41852082902),(151,p 0x4e83dc7dd398b32b96940949c8a258a41852082902),(251,p 0x427bdc75b358b2ea92940949c89a48841842082102),(251,p 0x213dee3ad98c5975494a079a48841842082102),(201,p 0x3def36c98c59525291a294a),(704,p 0xd98c61525291a294a)] ?_
  decide +kernel

theorem step6540 : Forces 20 259 15 [1,3,6,0,0,0,11,14,0,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step9510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9511⟩, step9512⟩, step9513⟩, True.intro⟩, True.intro⟩, step9514⟩, step9515⟩, True.intro⟩, step9516⟩, step9517⟩, True.intro⟩, step9518⟩, step9519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9520 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,8,0,0,12,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9e13d8b3a6a9264b41caa688e41872083902),(1,p 0x13ce9bdc8df3d8b3a6a9264b41caa678e41862083102),(1,p 0x13ce83dc7df398b3662925ca41c9a268a41852082902),(1,p 0x13c27bdc75d358b32529254941c89a58841842082102),(1,p 0x109ef79b318c14a5084206962108)] ?_
  decide +kernel

theorem step9521 : Forces 20 259 16 [1,3,6,15,0,0,11,0,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde6cc630529421081a294a)] ?_
  decide +kernel

theorem step9522 : Forces 20 259 16 [1,3,6,0,15,0,11,0,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10002 [(393,p 0x9e74dee42f9ec59d3549325a0e4c931478e41872083902),(113,p 0x9e741ee3ef9cc59b31492e520e4c831468a41852082902),(56,p 0x9e741ee3ee9cc5992d492e520e4c731458a41852082902),(225,p 0x9e741ee3ee9cc5992d492e4a0e44731458a41852082902),(56,p 0x9e13dee3ae9ac5992d49264a0e44731458a41852082902),(1067,p 0x109ef79b318c14a508420318c)] ?_
  decide +kernel

theorem step9523 : Forces 20 259 16 [1,3,6,0,0,15,11,0,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10003 [(77,p 0x9e74dee4709ec59d3549325a0e29062678e41872083902),(486,p 0x9e74dee46f9ec59d3549325a0e29062678e41862083102),(49,p 0x9e341ee3ee9ac5992d49264a0e21061e58841842082102),(260,p 0x9e13dee3ae9ac5972d49264a0e21061e58841842082102),(63,p 0x9e13dee3ad98c5972949264a0e21061a48841842082102),(42,p 0x11be7bdc75b318b16a51321071648841842082102),(134,p 0x7bde6cc6304210)] ?_
  decide +kernel

theorem step13024 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,8,0,0,12,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4f09ec59d354918a40b51caa688e41872083902),(1,p 0x9e74dee46f9ec59d354918a40b51caa678e41862083102),(1,p 0x9e741ee3ef9cc59b314916a40a51c9a268a41852082902),(1,p 0x4f09ef71d74d62cc94a48a52089a58841842082102),(1,p 0x84f7bcd98c60a5286962108)] ?_
  decide +kernel

theorem step13025 : Forces 20 259 17 [1,3,6,16,0,0,11,15,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step13026 : Forces 20 259 17 [1,3,6,0,16,0,11,15,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10004 [(217,p 0x4f3a6f7237cf62ce9aa48c5205a8e54931488e41872083902),(218,p 0x4f3a6f7237cf62ce98a48c5205a8e4c931478c41862083102),(217,p 0x278d07b8fba731664b5245a9044731458a41852082902),(218,p 0x278507b8fba731664b524529044731458a41852082902),(1087,p 0x84f7bcd98c60a528318c)] ?_
  decide +kernel

theorem step13027 : Forces 20 259 17 [1,3,6,0,0,16,11,15,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 9999 [(94,p 0x4f3a6f7257cf62ce9aa48c5205a8e2d462688e41872083902),(378,p 0x4f3a6f7237cf62ce9aa48c5205a8e29462678e41862083102),(94,p 0x4f3a6f7217cf62ce98a48c5205a8e29462678e41862083102),(283,p 0x9e13dee3ad98c59729491a48841842082102),(660,p 0x84f7bceb26316294a162108)] ?_
  decide +kernel

theorem step13028 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,16,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x4f3a6f72784f62c7314358918c40c61cba688e41872083902),(21,p 0x279d37b93be7b16398a1ac48c620ba688e41872083902),(267,p 0x279d37b91be7b16398a1ac48c620aa678e41862083102),(80,p 0x279d37b91be7b16398a1ac48c6209a678e41862083102),(32,p 0x279d37b91be7b16398a18c48c6209a278c41862083102),(55,p 0x13ce8bdc7df398b1ac50c6249a268a41852082902),(184,p 0x9e741ee3ee9cc58d6289a268a41852082902),(29,p 0x9e741ee3ee9cc58d62899e68a41852082902),(182,p 0x9e13dee3ee9ac58c62889e58841842082102),(11,p 0x4f09ef71f6cd62c89a58841842082102),(10,p 0x4f09ef71f6cd62c89a48841842082102),(11,p 0x4f09ef71d6cd62c89a48841842082102),(44,p 0x46f9ef71d6cd62c79648841842082102),(42,p 0x109ef79d64c62c7962108),(45,p 0x109ef79b64c62c6962108)] ?_
  decide +kernel

theorem step13029 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,8,16,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def1ad68a5286962108)] ?_
  decide +kernel

theorem step16010 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,8,0,16,12,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a40b51caa688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a40b51caa678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a40a51c9a268a41852082902),(1,p 0x13c27bdc74d62cc94a48a52089a58841842082102),(1,p 0x213def18c60a5286962108)] ?_
  decide +kernel

theorem step16011 : Forces 20 259 18 [1,3,6,17,0,0,11,15,14,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step16012 : Forces 20 259 18 [1,3,6,0,17,0,11,15,14,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine priced 10008 [(313,p 0x279d37b893da7cf62ce9aa48c5205a8e54931478e41872083902),(312,p 0x13c67bdc3ded3a731664b524529044731458a41852082902),(313,p 0x13c67bdc3ded3a6b1664b524529044731458a41852082902),(1562,p 0x213def18c60a528318c)] ?_
  decide +kernel

theorem step16013 : Forces 20 259 18 [1,3,6,0,0,17,11,15,14,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 28 ?_
  decide +kernel

theorem step16014 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,17,8,0,16,12,0,0,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x279d37b89bda84f62c7314358918c40c61cba688e41872083902),(21,p 0x13ce9bdc4ded3e7b16398a1ac48c620ba688e41872083902),(267,p 0x13ce9bdc45ed3e7b16398a1ac48c620aa678e41862083102),(80,p 0x13ce9bdc45ed3e7b16398a1ac48c6209a678e41862083102),(32,p 0x13ce9bdc45ed3e7b16398a18c48c6209a278c41862083102),(55,p 0x9e745ee1ef69f398b1ac50c6249a268a41852082902),(184,p 0x4f3a0f70f7b4e9cc58d6289a268a41852082902),(29,p 0x4f3a0f70f7b4e9cc58d62899e68a41852082902),(182,p 0x4f09ef70f7b4e9ac58c62889e58841842082102),(11,p 0x2784f7b87bda6cd62c89a58841842082102),(10,p 0x2784f7b87bda6cd62c89a48841842082102),(11,p 0x13c27bdc6cd62c89a48841842082102),(44,p 0x11be7bdc6cd62c79648841842082102),(42,p 0x427bde64c62c7962108),(45,p 0x427bde64c62c6962108)] ?_
  decide +kernel

theorem step16015 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,8,17,16,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78a5286962108)] ?_
  decide +kernel

theorem step16016 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,8,0,16,12,17,0,13,5,2] [] Required := by
  refine collision 7 9 13 15 29 ?_
  decide +kernel

theorem step16017 : Forces 20 259 18 [1,3,6,0,0,0,11,15,14,0,8,0,16,12,0,17,13,5,2] [] Required := by
  refine priced 10000 [(833,p 0x13a0f70f7b4e9cc5992d4916a40a51c9a258a41852082902),(834,p 0x213dee366b165ca52489a48841842082102),(833,p 0xf7bc6318294a1a294a)] ?_
  decide +kernel

theorem step13030 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,8,0,16,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16011⟩, step16012⟩, step16013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16014⟩, True.intro⟩, step16015⟩, True.intro⟩, True.intro⟩, step16016⟩, step16017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13031 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,8,0,0,12,16,0,13,5,2] [] Required := by
  refine priced 10004 [(439,p 0x4e9c1e4e0e46f9ec59d354918a40b51caa678e41862083102),(109,p 0x4e9c1e4e0e42f9ec59b314916a40b51c9a278c41862083102),(154,p 0x4e9c1e4e0e42f9ec59b314916a40b51c9a268a41852082902),(87,p 0x46103ad98c58b52879648841842082102),(88,p 0x46103ac98c58b52879648841842082102),(88,p 0x42103ac98c58b52879648841842082102),(351,p 0x1b318c1a294a)] ?_
  decide +kernel

theorem step13032 : Forces 20 259 17 [1,3,6,0,0,0,11,15,14,0,8,0,0,12,0,16,13,5,2] [] Required := by
  refine collision 7 9 15 17 29 ?_
  decide +kernel

theorem step9524 : Forces 20 259 16 [1,3,6,0,0,0,11,15,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13025⟩, step13026⟩, step13027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13028⟩, True.intro⟩, step13029⟩, step13030⟩, True.intro⟩, step13031⟩, step13032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9525 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,15,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcd98c6084206962108)] ?_
  decide +kernel

theorem step9526 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,8,15,0,12,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad14a5084206962108)] ?_
  decide +kernel

theorem step9527 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,8,0,15,12,0,0,13,5,2] [] Required := by
  refine priced 10003 [(227,p 0x9e74dee26f6a13d8b3a729264c41cba688e41872083902),(228,p 0x9e74dee22f69f3d8b3a6a9264b41caa678e41862083102),(227,p 0x9e341ee1ef69d398b325a9254941c89e58a41852082902),(227,p 0x9e13dee1ef69d358b2e5a924c941c89a58841842082102),(227,p 0x109ef78c630529421081a294a)] ?_
  decide +kernel

theorem step9528 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,8,0,0,12,15,0,13,5,2] [] Required := by
  refine priced 102 [(5,p 0x9d383c9c1c8df3d8b3a6a9264b41caa678e41862083102),(1,p 0x9d383c9c1c85f3d8b3662925cb41c9a278c41862083102),(1,p 0x9d383c841c7df398b3262925c941c99e68a41852082902),(2,p 0x4e841e7dd358b2e5a924c941c89a58841842082102)] ?_
  decide +kernel

theorem step9529 : Forces 20 259 16 [1,3,6,0,0,0,11,0,14,0,8,0,0,12,0,15,13,5,2] [] Required := by
  refine priced 10002 [(22,p 0x4e9bdc9e13d8b3a6a9264b41caa678e41862083102),(424,p 0x4e9bdc8df3d8b3a6a9264b41caa678e41862083102),(22,p 0x4e9bdc8df3d8b3a6a9264b41caa278c41862083102),(87,p 0x4e9bdc85f398b3662925cb41c9a278c41862083102),(76,p 0x4e83dc7dd358b325a9254941c89a58841842082102),(392,p 0x427bdc75b358b2e5a924c941c79a58841842082102),(490,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step6541 : Forces 20 259 15 [1,3,6,0,0,0,11,0,14,0,8,0,0,12,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step9520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9521⟩, step9522⟩, step9523⟩, True.intro⟩, step9524⟩, True.intro⟩, step9525⟩, True.intro⟩, step9526⟩, step9527⟩, True.intro⟩, step9528⟩, step9529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6542 : Forces 20 259 15 [1,3,6,0,0,0,11,0,0,14,8,0,0,12,0,0,13,5,2] [] Required := by
  refine priced 10003 [(73,p 0x13ce9bdc9e13d8b1ec51d6cc41cba689041872083902),(120,p 0x13ce9bdc8df3d8b1cc51b64b41caa678e41862083102),(156,p 0x13ce9bdc85f3d8b1cc51b64b41caa278c41862083102),(53,p 0x13ce9bdc85f3d8b1cc51964b41caa278c41862083102),(87,p 0x13ce9bdc85f398b1cc5195cb41caa278c41862083102),(156,p 0x13ce9bdc85f398b1cc5195cb41c9a278c41862083102),(33,p 0x13c283dc7dd398b1ac51754941c89e58a41852082902),(133,p 0x13c27bdc7dd358b18c51754941c89a58841842082102),(17,p 0x9df3dee3ad98c5954c841c79a48841842082102),(136,p 0x10840e98c61344841c6962108),(139,p 0x421036631821081a294a)] ?_
  decide +kernel

end Pure20L259
