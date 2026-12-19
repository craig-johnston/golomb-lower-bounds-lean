import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9860 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,0,8,0,11,0,14,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13a707a74dcd427b1675b31282eaa688e41872083902),(1,p 0x13a707a745cd3e7b1675b31282eaa678e41862083102),(1,p 0x13a707a13dcd3e73166d92d282a9a268a41852082902),(1,p 0x13a1079f39cd3a6b1665529282689a58841842082102),(1,p 0x842039ce18c61525291e6962108)] ?_
  decide +kernel

theorem step9861 : Forces 20 259 16 [1,3,6,15,0,0,0,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e73863185494a479a294a)] ?_
  decide +kernel

theorem step9862 : Forces 20 259 16 [1,3,6,0,15,0,0,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3ad98941754931488e41872083902),(133,p 0x9d383d3a2e69f3d8b3ad98941754931478e41862083102),(400,p 0x9d383d09ee69f398b36c9694154c831468a41852082902)] ?_
  decide +kernel

theorem step13528 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,0,11,0,14,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3ad98941728e62688e41872083902),(1,p 0x9d383d3a2e69f3d8b3ad98941728e62678e41862083102),(1,p 0x9d383d09ee69f398b36c96941524e62268a41852082902),(1,p 0x9d083cf9ce69d358b32a94941320e61a58841842082102),(1,p 0x10840739c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step13529 : Forces 20 259 17 [1,3,6,16,0,15,0,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70c630a92948739c294a)] ?_
  decide +kernel

theorem step13530 : Forces 20 259 17 [1,3,6,0,16,15,0,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d6cc4a0b94730939488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d6cc4a0b94730939478e41862083102),(400,p 0x4e9c1e84f734f9cc59b64b4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step16482 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734f9cc59b64b4a0524e25262268a41852082902),(1,p 0x27420f3e739a74d62ccaa525025271a58841842082102),(1,p 0x842039ce18c6152529162108)] ?_
  decide +kernel

theorem step16483 : Forces 20 259 18 [1,3,6,17,0,15,16,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e73863185494a4294a)] ?_
  decide +kernel

theorem step16484 : Forces 20 259 18 [1,3,6,0,17,15,16,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10004 [(244,p 0x274e0f4e9b9a84f62ceb662502d2714930949488e41872083902),(488,p 0x13a707a13dcd3e73166d92d2814938949868c41862083102),(1463,p 0x10840739c318c2a4a52)] ?_
  decide +kernel

theorem step18000 : Forces 20 259 20 [1,3,6,0,0,15,16,12,17,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step18001 : Forces 20 259 20 [1,3,6,19,0,15,16,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step18002 : Forces 20 259 20 [1,3,6,0,19,15,16,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(385,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51888e41872083902),(384,p 0x274e0f427b9a74e62cd96a48b52068a41852082902),(1154,p 0x42101ce70c6305294),(385,p 0xe7386318)] ?_
  decide +kernel

theorem step18003 : Forces 20 259 20 [1,3,6,0,0,15,16,12,17,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10003 [(323,p 0x4e9c1e9d373509ec58e6286b1235882688e41872083902),(242,p 0x274e0f42839a7ce62c6b1431892268a41852082902),(201,p 0x274e0f427b9a7ce62c6b1431892268a41852082902),(40,p 0x9d083cf9ee69b358b1a58841842082102),(81,p 0x10840f9ce69b318b1648841842082102)] ?_
  decide +kernel

theorem step18004 : Forces 20 259 20 [1,3,6,0,0,15,16,12,17,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x9d383d0a0e68f73073966cc5245a9029472268c41852082902),(1,p 0x739c)] ?_
  decide +kernel

theorem step18005 : Forces 20 259 20 [1,3,6,0,0,15,16,12,17,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine priced 9995 [(526,p 0x13a707938389c1a84f62ce9aa48d5205a8e2d462688e41872083902),(132,p 0x9d083cd9ac59729491a48841842082102),(131,p 0x8d083cd9ac59729491a48841842082102),(264,p 0xc6305294),(263,p 0x6318)] ?_
  decide +kernel

theorem step18006 : Forces 20 259 20 [1,3,6,0,0,15,16,12,17,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17532 : Forces 20 259 19 [1,3,6,0,0,15,16,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step18000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18001⟩, step18002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18003⟩, True.intro⟩, step18004⟩, True.intro⟩, step18005⟩, True.intro⟩, step18006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16485 : Forces 20 259 18 [1,3,6,0,0,15,16,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17532
  decide +kernel

theorem step16486 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 9999 [(208,p 0x274e0f4e8b9a7cf62c73146cc4a05a4e29262278e41862083102),(209,p 0x274e0f4e8b9a7cf62c73146cc4a05a4e29262278c41862083102),(208,p 0x274e0f46839a7ce62c6b1464b4a0524e25262268c41862083102),(208,p 0x274e0f427b9a7ce62c6b1464b4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step16487 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step16488 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 31 ?_
  decide +kernel

theorem step16489 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine collision 5 7 14 16 31 ?_
  decide +kernel

theorem step13531 : Forces 20 259 17 [1,3,6,0,0,15,16,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16483⟩, step16484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16485⟩, step16486⟩, True.intro⟩, step16487⟩, True.intro⟩, step16488⟩, True.intro⟩, step16489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13532 : Forces 20 259 17 [1,3,6,0,0,15,0,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(351,p 0x4e9c1e9d1734f9ec59d354918a41728e62678c41862083102),(263,p 0x4e9c1e8d0734f9cc59b314916a41524e62268c41862083102),(146,p 0x4e9c1e84f734f9cc59b314916a41524e62268c41852082902),(117,p 0x27420f3e7b9a6cd62cb96a49320e61a58841842082102),(59,p 0x27420f3e739a6cd62cb94a49320e61a48841842082102),(292,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step13533 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,16,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70c6304a521ce7162108)] ?_
  decide +kernel

theorem step13534 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,16,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce2a4a521ce7162108)] ?_
  decide +kernel

theorem step13535 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,0,11,16,14,0,13,5,2] [] Required := by
  refine priced 9997 [(247,p 0x4e9c1e4e0e2706a1418b3ee9a94192ce62689041872083902),(123,p 0x4e9c1e4e0e2706a13d8b3ad9a94172ce62688e41872083902),(247,p 0x4e9c1e4e0e21069f3d8b36c96941724e62268c41862083102),(124,p 0x23081b318b2e99294111ce61648841842082102)] ?_
  decide +kernel

theorem step13536 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,0,8,0,11,0,14,16,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x13a6e6a13d8b3ad9894192ce62688e41872083902),(21,p 0x13a6e69f3d8b3ad9894172ce62688e41872083902),(267,p 0x13a2e69f3d8b3ad98941728e62678e41862083102),(80,p 0x13a2e69f3d8b3ad98941724e62678e41862083102),(32,p 0x13a2e69f3d8b3ac98941724e62278c41862083102),(55,p 0x119ee69f398b36c96941524e62268a41852082902),(184,p 0x109ee69d398b36b96941324e62268a41852082902),(29,p 0x109ee69d398b36b96941324e61e68a41852082902),(182,p 0xf9ee69d358b32b92941320e61e58841842082102),(11,p 0xf9ee69b358b2ea92941320e61a58841842082102),(10,p 0xf9ee69b358b2ea92941320e61a48841842082102),(11,p 0xf9ce69b358b2ea92941320e61a48841842082102),(44,p 0xf9ce69b358b2e99294111ce61648841842082102),(42,p 0xe9ce699318b2e99294111ce6162108),(45,p 0x1ce719318b2a4a5220e7162108)] ?_
  decide +kernel

theorem step9863 : Forces 20 259 16 [1,3,6,0,0,15,0,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step13528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13529⟩, step13530⟩, True.intro⟩, step13531⟩, True.intro⟩, step13532⟩, step13533⟩, True.intro⟩, step13534⟩, True.intro⟩, step13535⟩, True.intro⟩, step13536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13537 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,0,11,0,14,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3ad98940b49caa688e41872083902),(1,p 0x9d383d3a2e69f3d8b3ad98940b49caa678e41862083102),(1,p 0x9d383d09ee69f398b36c96940a49c9a268a41852082902),(1,p 0x9d083cf9ce69d358b32a94940949c89a58841842082102),(1,p 0x21080e73863185494a46962108)] ?_
  decide +kernel

theorem step13538 : Forces 20 259 17 [1,3,6,16,0,0,15,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce18c61525291a294a)] ?_
  decide +kernel

theorem step13539 : Forces 20 259 17 [1,3,6,0,16,0,15,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d6cc4a05a4e54931488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e54931478e41862083102),(400,p 0x4e9c1e84f734f9cc59b64b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step16490 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734f9cc59b64b4a0524e25262268a41852082902),(1,p 0x27420f3e739a74d62ccaa525025271a58841842082102),(1,p 0x842039ce18c6152529162108)] ?_
  decide +kernel

theorem step16491 : Forces 20 259 18 [1,3,6,17,0,16,15,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step16492 : Forces 20 259 18 [1,3,6,0,17,16,15,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10004 [(244,p 0x274e0f4e9b9a84f62ceb662502d2714930949488e41872083902),(488,p 0x13a707a13dcd3e73166d92d2814938949868c41862083102),(1463,p 0x10840739c318c2a4a52)] ?_
  decide +kernel

theorem step18007 : Forces 20 259 20 [1,3,6,0,0,16,15,12,17,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step18008 : Forces 20 259 20 [1,3,6,19,0,16,15,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step18009 : Forces 20 259 20 [1,3,6,0,19,16,15,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(385,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51888e41872083902),(384,p 0x274e0f427b9a74e62cd96a48b52068a41852082902),(1154,p 0x42101ce70c6305294),(385,p 0xe7386318)] ?_
  decide +kernel

theorem step18010 : Forces 20 259 20 [1,3,6,0,0,16,15,12,17,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step18011 : Forces 20 259 20 [1,3,6,0,0,16,15,12,17,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step18012 : Forces 20 259 20 [1,3,6,0,0,16,15,12,17,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 44 ?_
  decide +kernel

theorem step18013 : Forces 20 259 20 [1,3,6,0,0,16,15,12,17,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17533 : Forces 20 259 19 [1,3,6,0,0,16,15,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step18007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18008⟩, step18009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18010⟩, True.intro⟩, step18011⟩, True.intro⟩, step18012⟩, True.intro⟩, step18013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16493 : Forces 20 259 18 [1,3,6,0,0,16,15,12,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17533
  decide +kernel

theorem step16494 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 9999 [(208,p 0x274e0f4e8b9a7cf62c73146cc4a05a4e29262278e41862083102),(209,p 0x274e0f4e8b9a7cf62c73146cc4a05a4e29262278c41862083102),(208,p 0x274e0f46839a7ce62c6b1464b4a0524e25262268c41862083102),(208,p 0x274e0f427b9a7ce62c6b1464b4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step16495 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(877,p 0x274e0f427b9a3dcc1ce59b5cb4a04a4e25262268a41852082902),(176,p 0x9d183cf9ee68e730cae4a5025271a48841842082102),(351,p 0x23420f3e739a5d525281a48841842082102),(1052,p 0x739c5494a4294a)] ?_
  decide +kernel

theorem step16496 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 31 ?_
  decide +kernel

theorem step16497 : Forces 20 259 18 [1,3,6,0,0,16,15,12,0,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine collision 5 7 14 16 31 ?_
  decide +kernel

theorem step13540 : Forces 20 259 17 [1,3,6,0,0,16,15,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16491⟩, step16492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16493⟩, step16494⟩, True.intro⟩, step16495⟩, True.intro⟩, step16496⟩, True.intro⟩, step16497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16498 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a40b51caa688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a40b51caa678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a40a51c9a268a41852082902),(1,p 0x27420f3e739a74d62cc94a48a52089a58841842082102),(1,p 0x842039ce18c60a5286962108)] ?_
  decide +kernel

theorem step16499 : Forces 20 259 18 [1,3,6,17,0,0,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step16500 : Forces 20 259 18 [1,3,6,0,17,0,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(273,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e54931488e41872083902),(91,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e54931478e41862083102),(454,p 0x274e0f427b9a7ce62cd98a48b520528e4c831468a41852082902),(91,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step18014 : Forces 20 259 20 [1,3,6,0,0,17,15,12,16,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step18015 : Forces 20 259 20 [1,3,6,19,0,17,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step18016 : Forces 20 259 20 [1,3,6,0,19,17,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(385,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51888e41872083902),(384,p 0x274e0f427b9a74e62cd96a48b52068a41852082902),(1154,p 0x42101ce70c6305294),(385,p 0xe7386318)] ?_
  decide +kernel

theorem step18017 : Forces 20 259 20 [1,3,6,0,0,17,15,12,16,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step18018 : Forces 20 259 20 [1,3,6,0,0,17,15,12,16,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step18019 : Forces 20 259 20 [1,3,6,0,0,17,15,12,16,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine collision 5 8 12 15 44 ?_
  decide +kernel

theorem step18020 : Forces 20 259 20 [1,3,6,0,0,17,15,12,16,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine collision 5 7 15 17 32 ?_
  decide +kernel

theorem step17534 : Forces 20 259 19 [1,3,6,0,0,17,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step18014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18015⟩, step18016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18017⟩, True.intro⟩, step18018⟩, True.intro⟩, step18019⟩, True.intro⟩, step18020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16501 : Forces 20 259 18 [1,3,6,0,0,17,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17534
  decide +kernel

theorem step16502 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(417,p 0x13a707a745cd3e7b16398a1ac48c620aa678e41862083102),(416,p 0x9d383d09ee69f398b1ac50c6249a268a41852082902),(417,p 0x42101ce7063182108)] ?_
  decide +kernel

theorem step16503 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 28 ?_
  decide +kernel

theorem step16504 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 7 9 12 14 28 ?_
  decide +kernel

theorem step16505 : Forces 20 259 18 [1,3,6,0,0,0,15,12,16,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine priced 9999 [(111,p 0x8d0734f9cc59b314916a40a51c9a258a41852082902),(889,p 0x84f734e9ac5992d4916a40a51c99e58a41852082902),(222,p 0x427b9a6cd62cb96a48a52089a58841842082102),(222,p 0x1f39cd366b165ca52489a48841842082102),(1778,p 0x739c318c1a294a)] ?_
  decide +kernel

theorem step13541 : Forces 20 259 17 [1,3,6,0,0,0,15,12,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16499⟩, step16500⟩, step16501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16502⟩, True.intro⟩, step16503⟩, True.intro⟩, step16504⟩, True.intro⟩, step16505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13542 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,16,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce18c6094a46962108)] ?_
  decide +kernel

theorem step13543 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,16,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step13544 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,0,11,16,14,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step13545 : Forces 20 259 17 [1,3,6,0,0,0,15,12,0,0,8,0,11,0,14,16,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x13a6e6a13d8b3ad98940c49cba688e41872083902),(21,p 0x13a6e69f3d8b3ad98940b49cba688e41872083902),(267,p 0x13a2e69f3d8b3ad98940b49caa678e41862083102),(80,p 0x13a2e69f3d8b3ad98940b49c9a678e41862083102),(32,p 0x13a2e69f3d8b3ac98940b49c9a278c41862083102),(55,p 0x119ee69f398b36c96940a49c9a268a41852082902),(184,p 0x109ee69d398b36b96940949c9a268a41852082902),(29,p 0x109ee69d398b36b96940949c99e68a41852082902),(182,p 0xf9ee69d358b32b92940949c89e58841842082102),(11,p 0xf9ee69b358b2ea92940949c89a58841842082102),(10,p 0xf9ee69b358b2ea92940949c89a48841842082102),(11,p 0xf9ce69b358b2ea92940949c89a48841842082102),(44,p 0x7ce734d9ac5974c94a079648841842082102),(42,p 0x74e734c98c5974c94a07962108),(45,p 0x39ce3263165494a46962108)] ?_
  decide +kernel

theorem step9864 : Forces 20 259 16 [1,3,6,0,0,0,15,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step13537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13538⟩, step13539⟩, step13540⟩, True.intro⟩, True.intro⟩, step13541⟩, step13542⟩, True.intro⟩, step13543⟩, True.intro⟩, step13544⟩, True.intro⟩, step13545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9865 : Forces 20 259 16 [1,3,6,0,0,0,0,12,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(185,p 0x9d383d3a2e69f3d8b3a6a9231482eaa678e41862083102),(371,p 0x9d383d2a0e69f3d8b3662922d482e9a268c41862083102),(277,p 0x9d383d09ee69f398b3662922d482a9a268a41852082902),(93,p 0x4e841e7cf734d9ac5972d492689a58841842082102),(185,p 0x739c318c1e318c)] ?_
  decide +kernel

theorem step9866 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,15,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e738631825291e6962108)] ?_
  decide +kernel

theorem step9867 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,0,8,15,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce71525291e6962108)] ?_
  decide +kernel

theorem step9868 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,0,8,0,11,15,14,0,13,5,2] [] Required := by
  refine priced 9999 [(21,p 0x9d383c9c1c4e0d427b1675b31282eaa688e41872083902),(453,p 0x9d383c9c1c460d3e7b1675b31282eaa678e41862083102),(206,p 0x9d383c9c1c460d3e7b167592d282e9a268c41862083102),(104,p 0x23420f366b165d325282279648841842082102),(103,p 0x42103663165d325282279648841842082102),(144,p 0x18c6094a479a294a)] ?_
  decide +kernel

theorem step9869 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,0,8,0,11,0,14,15,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x274dcd427b1675b312832ba688e41872083902),(21,p 0x274dcd3e7b1675b31282eba688e41872083902),(267,p 0x2745cd3e7b1675b31282eaa678e41862083102),(80,p 0x2745cd3e7b1675b31282e9a678e41862083102),(32,p 0x2745cd3e7b1675931282e9a278c41862083102),(55,p 0x233dcd3e73166d92d282a9a268a41852082902),(184,p 0x213dcd3a73166d72d28269a268a41852082902),(29,p 0x213dcd3a73166d72d282699e68a41852082902),(182,p 0x1f3dcd3a6b1665725282689e58841842082102),(11,p 0x1f3dcd366b165d525282689a58841842082102),(10,p 0x1f3dcd366b165d525282689a48841842082102),(11,p 0x1f39cd366b165d525282689a48841842082102),(44,p 0x1f39cd366b165d325282279648841842082102),(42,p 0x1d39cd3263165d32528227962108),(45,p 0xe738c98c5952529226962108)] ?_
  decide +kernel

theorem step6765 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step9860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9861⟩, step9862⟩, step9863⟩, step9864⟩, True.intro⟩, step9865⟩, step9866⟩, True.intro⟩, step9867⟩, True.intro⟩, step9868⟩, True.intro⟩, step9869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6766 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,0,8,0,11,0,0,14,13,5,2] [] Required := by
  refine priced 10002 [(48,p 0x9e74dcd427b1675b31282eaa268c41862083102),(64,p 0x9e741cd3e73166d92d282e9a268c41862083102),(96,p 0x9e341cd3a73166d72d282e9a268a41852082902),(64,p 0x9e341cd3a73166d72d282a9a268a41852082902),(601,p 0x9e13dcd3a73166d72d28269a268a41852082902),(48,p 0x85f39cd3a6b165d729282689a58841842082102),(280,p 0x85f39cd3a6b165d525282279a48841842082102),(48,p 0x85f39cd3663165d525282279a48841842082102),(256,p 0x85f39cd3663165d325282279a2108),(497,p 0x739c5494a479a294a)] ?_
  decide +kernel

theorem step4566 : Forces 20 259 14 [1,3,6,0,0,0,0,0,12,0,8,0,11,0,0,0,0,5,2] [13] Required := by
  refine priced 46 [(1,p 0x9e79e74dcd427b1674d524caeaa688e41872083902),(1,p 0x9e79e745cd3e7b1674d524caeaa678e41862083102),(1,p 0x9e79e13dcd3e73166cc524baa9a268a41852082902),(1,p 0x9e785f39cd3a6b1664a524aa689a58841842082102),(1,p 0x2785f39ce18c60a52889e6962108)] ?_
  decide +kernel

theorem step4567 : Forces 20 259 14 [1,3,6,13,0,0,0,0,12,0,8,0,11,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(14,p 0x4f3cf3a6e6a1418b3e72926d95d320a41051872883942),(228,p 0x4f3cf3a6e6a13d8b3a6a926d75d320a40e51872883942),(42,p 0x4f3cf3a6e6a13d8b3a6a926d755320a40e51872883942),(29,p 0x4f3cf3a4e69f3d8b3a6a926575531ca40e51862883142),(128,p 0x4f3cf0a0e69f398b3662925d54d118a40c51852882942),(185,p 0x4f3cf09ee69f398b365a925d34cf18a40a51852882942),(256,p 0x13cf0be7b9a74d62cc96a4954d13c52902946),(28,p 0x9e785f3dcd3a6b1664b5249a689e2948),(15,p 0x9e785f3dcd3a6b165ca5249a689a2948),(14,p 0x279e17ce734d9ac5972949268a2314a),(213,p 0x9e17ce7386318294a2279a294a)] ?_
  decide +kernel

theorem step4568 : Forces 20 259 14 [1,3,6,0,13,0,0,0,12,0,8,0,11,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(131,p 0x4f3cf3a6e6a13d8b3a6a9265754931488e41872083902),(11,p 0x4f3cf3a2e69f3d8b3a6a9265754931478e41872083902),(273,p 0x4f3cf3a2e69f3d8b3a6a9265754931478e41862083102),(11,p 0x4f3cf3a2e69f398b3a6a9265754931478e41862083102),(296,p 0x4f3cf09ee69f398b3662925d54c831468a41852082902),(51,p 0x4f3cb09ee69d398b325a9255344731458a41852082902),(68,p 0x4f3c2f9ce69d358b2e5a9255344731458a41852082902),(228,p 0x2742101ce70c63089e318c)] ?_
  decide +kernel

end Pure20L259
