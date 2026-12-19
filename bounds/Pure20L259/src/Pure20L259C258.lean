import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10900 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,0,11,0,8,0,14,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13a707a74dcd427b1675b64b41caa688e41872083902),(1,p 0x13a707a745cd3e7b1675b64b41caa678e41862083102),(1,p 0x13a707a13dcd3e73166d95ca41c9a268a41852082902),(1,p 0x13a1079f39cd3a6b1665554941c89a58841842082102),(1,p 0x842039ce18c6154c84206962108)] ?_
  decide +kernel

theorem step10901 : Forces 20 259 16 [1,3,6,15,0,0,12,0,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e738631855321081a294a)] ?_
  decide +kernel

theorem step10902 : Forces 20 259 16 [1,3,6,0,15,0,12,0,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3adb25a0e54931488e41872083902),(133,p 0x9d383d3a2e69f3d8b3adb25a0e54931478e41862083102),(400,p 0x9d383d09ee69f398b36cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step10903 : Forces 20 259 16 [1,3,6,0,0,15,12,0,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 80 [(2,p 0x9d383d3a6e6a13d8b3adb65a0e2d062688e41872083902),(1,p 0x9d383d3a6e6a13d8b3adb25a0e29062688e41872083902),(2,p 0x9d383d0a0e69f398b36cae520e25062268c41852082902),(1,p 0x9d183cf9ee69d358b32ba64a0e21061e58841842082102),(1,p 0x46841e7ce734d9ac59755321071a48841842082102),(3,p 0xc630aa64210)] ?_
  decide +kernel

theorem step14554 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,11,0,8,0,14,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3ad98940b49caa688e41872083902),(1,p 0x9d383d3a2e69f3d8b3ad98940b49caa678e41862083102),(1,p 0x9d383d09ee69f398b36c96940a49c9a268a41852082902),(1,p 0x9d083cf9ce69d358b32a94940949c89a58841842082102),(1,p 0x21080e73863185494a46962108)] ?_
  decide +kernel

theorem step14555 : Forces 20 259 17 [1,3,6,16,0,0,12,15,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce18c61525291a294a)] ?_
  decide +kernel

theorem step14556 : Forces 20 259 17 [1,3,6,0,16,0,12,15,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d6cc4a05a4e54931488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e54931478e41862083102),(400,p 0x4e9c1e84f734f9cc59b64b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step17066 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,11,0,8,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734f9cc59b64b4a0524e25262268a41852082902),(1,p 0x27420f3e739a74d62ccaa525025271a58841842082102),(1,p 0x842039ce18c6152529162108)] ?_
  decide +kernel

theorem step17067 : Forces 20 259 18 [1,3,6,17,0,16,12,15,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step17068 : Forces 20 259 18 [1,3,6,0,17,16,12,15,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x274e0f4e9b9a84f62ceb662502d2714930949488e41872083902),(133,p 0x274e0f4e8b9a7cf62ceb662502d2714930949478e41862083102),(400,p 0x13a707a13dcd3e73166d92d2814938949868a41852082902)] ?_
  decide +kernel

theorem step17069 : Forces 20 259 18 [1,3,6,0,0,16,12,15,17,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x274e0f4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(208,p 0x4e841e7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17070 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,17,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 28 ?_
  decide +kernel

theorem step17071 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,11,17,8,0,14,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step17072 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,11,0,8,17,14,0,13,5,2] [] Required := by
  refine priced 9995 [(127,p 0x274e0f2707138350a0c59f74d4a0624e2d262689041882084102),(337,p 0x274e0f27071383509ec59f6cd4a05a4e2d262688e41872083902),(42,p 0x274e0f27071383509ec59d6cc4a05a4e29262688e41872083902),(253,p 0x4e841e6cd62cbaa4a5025271a48841842082102),(211,p 0x4a52)] ?_
  decide +kernel

theorem step17073 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,11,0,8,0,14,17,13,5,2] [] Required := by
  refine priced 10002 [(293,p 0x9d373509ec59d6cc4a05a4e29262688e41872083902),(440,p 0x84f734f9cc59b64b4a0524e25262268a41852082902),(183,p 0x427b9a74d62ccae525025271e58841842082102),(36,p 0x1f39cd3663165d525281648841842082102)] ?_
  decide +kernel

theorem step14557 : Forces 20 259 17 [1,3,6,0,0,16,12,15,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17067⟩, step17068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17069⟩, step17070⟩, True.intro⟩, step17071⟩, True.intro⟩, step17072⟩, True.intro⟩, step17073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17074 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,11,0,8,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a40b51caa688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a40b51caa678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a40a51c9a268a41852082902),(1,p 0x27420f3e739a74d62cc94a48a52089a58841842082102),(1,p 0x842039ce18c60a5286962108)] ?_
  decide +kernel

theorem step17075 : Forces 20 259 18 [1,3,6,17,0,0,12,15,16,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step17076 : Forces 20 259 18 [1,3,6,0,17,0,12,15,16,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 61 [(2,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e54931488e41872083902),(3,p 0x274e0f427b9a7ce62cd98a48b520528e4c831468a41852082902),(1,p 0x39ce18c60a528318c)] ?_
  decide +kernel

theorem step17077 : Forces 20 259 18 [1,3,6,0,0,17,12,15,16,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10004 [(323,p 0x274e0f4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(322,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(323,p 0x4e841e7cf734d9ac59729491a58841842082102),(322,p 0x39ce18c60a528294a)] ?_
  decide +kernel

theorem step17078 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,17,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10003 [(323,p 0x13a707a74dcd427b16398a1ac48d620ba688e41872083902),(242,p 0x9d383d0a0e69f398b1ac50c6249a268a41852082902),(201,p 0x9d383d09ee69f398b1ac50c6249a268a41852082902),(40,p 0x27420f3e7b9a6cd62c89a58841842082102),(81,p 0x42103e739a6cc62c79648841842082102)] ?_
  decide +kernel

theorem step17079 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,11,17,8,0,14,0,13,5,2] [] Required := by
  refine priced 10006 [(233,p 0x274e0f4e9b9a41cc1ee59d354918a40b51caa688e41872083902),(620,p 0x274e0f427b9a3dcc1ce59b314916a40a51c9a268a41852082902),(77,p 0x4e841e7cf73473985ca52489a48841842082102),(78,p 0x42103a739a294a1e5922106),(310,p 0xe738318c)] ?_
  decide +kernel

theorem step17080 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,11,0,8,17,14,0,13,5,2] [] Required := by
  refine collision 7 9 13 15 31 ?_
  decide +kernel

theorem step17081 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,11,0,8,0,14,17,13,5,2] [] Required := by
  refine collision 7 9 14 16 31 ?_
  decide +kernel

theorem step14558 : Forces 20 259 17 [1,3,6,0,0,0,12,15,16,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17075⟩, step17076⟩, step17077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17078⟩, True.intro⟩, step17079⟩, True.intro⟩, step17080⟩, True.intro⟩, step17081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14559 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,16,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step14560 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,11,16,8,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step14561 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,11,0,8,16,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1084063185494a46962108)] ?_
  decide +kernel

theorem step14562 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,11,0,8,0,14,16,13,5,2] [] Required := by
  refine priced 9998 [(269,p 0x13a6e6a13d8b3ad9a940b49caa688e41872083902),(115,p 0x13a6e69f3d8b3ad9a940b49caa688e41862083102),(19,p 0x10a0e69f398b36d96940a49c9a268c41862083102),(39,p 0x109ee69f398b36c96940a49c9a268c41852082902),(38,p 0x109ee69f398b36c96940a49c9a268a41852082902),(39,p 0x109ee69f398b36b96940a49c9a268a41852082902),(19,p 0xf9ee69d398b36b96940949c99e68a41852082902),(19,p 0xf9ee69d358b36b94940949c89e68a41852082902),(173,p 0xf9ee69d358b32b94940949c89e58a41842082102),(173,p 0xf9ee69d358b32b94940949c89e58841842082102),(19,p 0x1d39cd1ac6155494a07962108),(115,p 0xe7386b185494a46962108),(10,p 0xe73863185494a46962108)] ?_
  decide +kernel

theorem step10904 : Forces 20 259 16 [1,3,6,0,0,0,12,15,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step14554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14555⟩, step14556⟩, step14557⟩, True.intro⟩, True.intro⟩, step14558⟩, step14559⟩, True.intro⟩, step14560⟩, True.intro⟩, step14561⟩, True.intro⟩, step14562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14563 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,11,0,8,0,14,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3a6a9264b41caa688e41872083902),(1,p 0x9d383d3a2e69f3d8b3a6a9264b41caa678e41862083102),(1,p 0x9d383d09ee69f398b3662925ca41c9a268a41852082902),(1,p 0x9d083cf9ce69d358b32529254941c89a58841842082102),(1,p 0x10840739c318c14a5084206962108)] ?_
  decide +kernel

theorem step14564 : Forces 20 259 17 [1,3,6,16,0,0,12,0,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70c630529421081a294a)] ?_
  decide +kernel

theorem step14565 : Forces 20 259 17 [1,3,6,0,16,0,12,0,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d3549325a0e54931488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d3549325a0e54931478e41862083102),(400,p 0x4e9c1e84f734f9cc59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step14566 : Forces 20 259 17 [1,3,6,0,0,16,12,0,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10003 [(319,p 0x4e9c1e9d373509ec59d3549365a0e2d062688e41872083902),(107,p 0x4e9c1e9d373509ec59d3549325a0e29062678e41872083902),(106,p 0x4e9c1e84f734f9cc59b31492e520e25062268c41852082902),(106,p 0x4e9c1e84f734f9cc59b31492e520e25062268a41852082902),(213,p 0x25420f3e739a6cd62cb94a49321071a48841842082102),(213,p 0x18c60a5284210),(106,p 0xc6304210)] ?_
  decide +kernel

theorem step17082 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,11,0,8,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a40b51caa688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a40b51caa678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a40a51c9a268a41852082902),(1,p 0x27420f3e739a74d62cc94a48a52089a58841842082102),(1,p 0x842039ce18c60a5286962108)] ?_
  decide +kernel

theorem step17083 : Forces 20 259 18 [1,3,6,17,0,0,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e7386318294a1a294a)] ?_
  decide +kernel

theorem step17084 : Forces 20 259 18 [1,3,6,0,17,0,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 61 [(2,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e54931488e41872083902),(3,p 0x274e0f427b9a7ce62cd98a48b520528e4c831468a41852082902),(1,p 0x39ce18c60a528318c)] ?_
  decide +kernel

theorem step18131 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,11,0,8,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step18132 : Forces 20 259 20 [1,3,6,19,0,17,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 28 ?_
  decide +kernel

theorem step18133 : Forces 20 259 20 [1,3,6,0,19,17,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3a6a92314816a38a51888e41872083902),(133,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(400,p 0x4e9c1e84f734f9cc59b314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step18134 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,19,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 5 8 8 11 45 ?_
  decide +kernel

theorem step18331 : Forces 20 259 22 [1,3,6,0,0,17,12,16,15,0,11,19,8,0,14,0,13,5,2] [21] Required := by
  refine priced 46 [(1,p 0x13a707a74dcd20e60f72ce9aa48c5205a8e29462688e41872083902),(1,p 0x13a707a745cd1ee60f72ce9aa48c5205a8e29462678e41862083102),(1,p 0x9d383d09ee68f73073966cc5245a9029472268a41852082902),(1,p 0x27420f3e739a39cc32529229481a58841842082102),(1,p 0x10840739c294a162108)] ?_
  decide +kernel

theorem step18332 : Forces 20 259 22 [1,3,6,21,0,17,12,16,15,0,11,19,8,0,14,0,13,5,2] [] Required := by
  refine collision 2 4 11 13 27 ?_
  decide +kernel

theorem step18333 : Forces 20 259 22 [1,3,6,0,21,17,12,16,15,0,11,19,8,0,14,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 38 ?_
  decide +kernel

theorem step18334 : Forces 20 259 22 [1,3,6,0,0,17,12,16,15,21,11,19,8,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(267,p 0x9d383d3a6e6907307b963dca2688e41872083902),(533,p 0x4e9c1e84f7347b9839cb2268a41852082902),(133,p 0x27420f3e7b9a39cc1a58841842082102)] ?_
  decide +kernel

theorem step18335 : Forces 20 259 22 [1,3,6,0,0,17,12,16,15,0,11,19,8,21,14,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 43 ?_
  decide +kernel

theorem step18336 : Forces 20 259 22 [1,3,6,0,0,17,12,16,15,0,11,19,8,0,14,21,13,5,2] [] Required := by
  refine priced 10001 [(714,p 0x109ee68f73073966cc5245a9029472268a41852082902),(715,p 0xf9ee6972d491a58841842082102),(1428,p 0xe738294a)] ?_
  decide +kernel

theorem step18198 : Forces 20 259 21 [1,3,6,0,0,17,12,16,15,0,11,19,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step18331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18332⟩, step18333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18335⟩, True.intro⟩, step18336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18135 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,11,19,8,0,14,0,13,5,2] [] Required := by
  refine advance 16 19 ?_ step18198
  decide +kernel

theorem step18136 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,11,0,8,19,14,0,13,5,2] [] Required := by
  refine priced 10005 [(278,p 0x13a707938389c1a84f62ce9aa48d5205a8e2d462688e41872083902),(278,p 0x13a707938388c1a7cf62ce9aa48c5205a8e29462678e41862083102),(277,p 0x9d083cd9ac5972d491a58841842082102),(556,p 0x6318)] ?_
  decide +kernel

theorem step18137 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,11,0,8,0,14,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17648 : Forces 20 259 19 [1,3,6,0,0,17,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step18131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18132⟩, step18133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18134⟩, True.intro⟩, step18135⟩, True.intro⟩, step18136⟩, True.intro⟩, step18137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17085 : Forces 20 259 18 [1,3,6,0,0,17,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17648
  decide +kernel

theorem step17086 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,17,11,0,8,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 28 ?_
  decide +kernel

theorem step17087 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,11,17,8,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step17088 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,11,0,8,17,14,0,13,5,2] [] Required := by
  refine collision 7 9 13 15 31 ?_
  decide +kernel

theorem step17089 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,11,0,8,0,14,17,13,5,2] [] Required := by
  refine collision 7 9 14 16 31 ?_
  decide +kernel

theorem step14567 : Forces 20 259 17 [1,3,6,0,0,0,12,16,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17083⟩, step17084⟩, step17085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17086⟩, True.intro⟩, step17087⟩, True.intro⟩, step17088⟩, True.intro⟩, step17089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14568 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,16,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(116,p 0x4e9c1e9d373509ec58f62873126cc41cba688e41872083902),(117,p 0x4e9c1e9d373509ec58e6286b1264b41cba688e41872083902),(116,p 0x4e9c1e9d3734f9ec58e6286b1264b41caa678e41872083902),(232,p 0x4e9c1e84f734f9cc58d62863125ca41c9a268a41852082902),(349,p 0x27460f3e7b9a74d62c631454941c89e58a41842082102)] ?_
  decide +kernel

theorem step14569 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,11,16,8,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce14a5084206962108)] ?_
  decide +kernel

theorem step14570 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,11,0,8,16,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x8420318c14a5084206962108)] ?_
  decide +kernel

theorem step14571 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,11,0,8,0,14,16,13,5,2] [] Required := by
  refine priced 9999 [(269,p 0x13a6e6a13d8b3a6a926cb41caa688e41872083902),(115,p 0x13a6e69f3d8b3a6a926cb41caa688e41862083102),(19,p 0x10a0e69f398b366a925ca41c9a268c41862083102),(39,p 0x109ee69f398b3662925ca41c9a268c41852082902),(38,p 0x109ee69f398b3662925ca41c9a268a41852082902),(39,p 0x109ee69f398b365a925ca41c9a268a41852082902),(19,p 0xf9ee69d398b365a925c941c99e68a41852082902),(19,p 0xf9ee69d358b365a9254941c89e68a41852082902),(173,p 0xf9ee69d358b325a9254941c89e58a41842082102),(173,p 0xf9ee69d358b325a9254941c89e58841842082102),(19,p 0xe9ce68d630a94a4894207962108),(115,p 0x739c358c14a5084206962108),(10,p 0x739c318c14a5084206962108)] ?_
  decide +kernel

theorem step10905 : Forces 20 259 16 [1,3,6,0,0,0,12,0,15,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step14563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14564⟩, step14565⟩, step14566⟩, True.intro⟩, step14567⟩, True.intro⟩, step14568⟩, True.intro⟩, step14569⟩, True.intro⟩, step14570⟩, True.intro⟩, step14571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10906 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,15,11,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10004 [(172,p 0x9d383d3a6e6a13d8b1ec51d6cc41cba689041872083902),(23,p 0x9d383d3a6e6a13d8b1ec51b6cb41cba688e41872083902),(161,p 0x9d383d3a6e6a13d8b1cc51b6cb41cba688e41872083902),(23,p 0x9d383d3a6e6a13d8b1cc51b64b41caa278e41872083902),(115,p 0x9d383d0a0e69f398b1ac5195ca41c9a268a41852082902),(120,p 0x9d383cf9ee69d358b1ac51754941c89e58a41852082902),(17,p 0x9d383cf9ee69d358b1ac51754941c89e58a41842082102),(219,p 0x9d183cf9ee69d358b18c51754941c89e58a41842082102)] ?_
  decide +kernel

theorem step10907 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,0,11,15,8,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce7154c84206962108)] ?_
  decide +kernel

theorem step10908 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,0,11,0,8,15,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x421018c6154c84206962108)] ?_
  decide +kernel

theorem step10909 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,0,11,0,8,0,14,15,13,5,2] [] Required := by
  refine priced 9999 [(269,p 0x274dcd427b1675b6cb41caa688e41872083902),(115,p 0x274dcd3e7b1675b6cb41caa688e41862083102),(19,p 0x2141cd3e73166db5ca41c9a268c41862083102),(39,p 0x213dcd3e73166d95ca41c9a268c41852082902),(38,p 0x213dcd3e73166d95ca41c9a268a41852082902),(39,p 0x213dcd3e73166d75ca41c9a268a41852082902),(19,p 0x1f3dcd3a73166d75c941c99e68a41852082902),(19,p 0x1f3dcd3a6b166d754941c89e68a41852082902),(173,p 0x1f3dcd3a6b1665754941c89e58a41842082102),(173,p 0x1f3dcd3a6b1665754941c89e58841842082102),(19,p 0x1d39cd1ac6155494207962108),(115,p 0x39ce1ac6154c84206962108),(10,p 0x39ce18c6154c84206962108)] ?_
  decide +kernel

theorem step7513 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,0,11,0,8,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step10900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10901⟩, step10902⟩, step10903⟩, True.intro⟩, step10904⟩, step10905⟩, step10906⟩, True.intro⟩, step10907⟩, True.intro⟩, step10908⟩, True.intro⟩, step10909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7514 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,0,11,0,8,0,0,14,13,5,2] [] Required := by
  refine priced 10000 [(333,p 0x9e74dcd427b1675b64b41caa678e41872083902),(334,p 0x9e141cd3a73166d95ca41c9a268a41852082902),(333,p 0x85f39cd3a6b166574c941c89e58841842082102)] ?_
  decide +kernel

theorem step4998 : Forces 20 259 14 [1,3,6,0,0,0,0,12,0,0,11,0,8,0,0,0,0,5,2] [13] Required := by
  refine priced 46 [(1,p 0x9e79e74dcd427b1675b31282eaa688e41872083902),(1,p 0x9e79e745cd3e7b1675b31282eaa678e41862083102),(1,p 0x9e79e13dcd3e73166d92d282a9a268a41852082902),(1,p 0x9e785f39cd3a6b1665529282689a58841842082102),(1,p 0x2785f39ce18c61525291e6962108)] ?_
  decide +kernel

theorem step4999 : Forces 20 259 14 [1,3,6,13,0,0,0,12,0,0,11,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(14,p 0x4f3cf3a6e6a1418b3ee9a94195d320a41051872883942),(228,p 0x4f3cf3a6e6a13d8b3ad9a94175d320a40e51872883942),(42,p 0x4f3cf3a6e6a13d8b3ad9a941755320a40e51872883942),(29,p 0x4f3cf3a4e69f3d8b3ad9894175531ca40e51862883142),(128,p 0x4f3cf0a0e69f398b36c9694154d118a40c51852882942),(185,p 0x4f3cf09ee69f398b36b9694134cf18a40a51852882942),(256,p 0x13cf0be7b9a74d62ccae52504d13c52902946),(28,p 0x9e785f3dcd3a6b1665725282689e2948),(15,p 0x9e785f3dcd3a6b165d525282689a2948),(14,p 0x279e17ce734d9ac5975494a08a2314a),(213,p 0x9e17ce73863185494a479a294a)] ?_
  decide +kernel

theorem step5000 : Forces 20 259 14 [1,3,6,0,13,0,0,12,0,0,11,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(300,p 0x4f3cf3a6e6a13d8b3ad9a941754931488e41872083902),(33,p 0x4f3cf3a6e6a13d8b3ad98941754931488e41872083902),(34,p 0x4f3cf3a2e69f3d8b3ad9894174c931478c41862083102),(300,p 0x4f3cf09ee69f398b36c9694154c831468a41852082902),(66,p 0x4f3cb09ee69d398b36b9694154c831468a41852082902),(67,p 0x4f3c6f9ee69d398b32b94941344731468a41852082902),(233,p 0x4e842039ce18c61525291e318c)] ?_
  decide +kernel

theorem step5001 : Forces 20 259 14 [1,3,6,0,0,13,0,12,0,0,11,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 1000000 [(2230,p 0x4f3cf3a6e6a1418b3ee9a94192ce62689041872083902),(8918,p 0x4f3cf3a6e6a13d8b3ae9a94172ce62688e41872083902),(20067,p 0x4f3cf3a6e6a13d8b3ad9a94172ce62688e41872083902),(8361,p 0x4f3cf0a0e69f398b36c96941524e62268c41862083102),(26199,p 0x4f3cf0a0e69f398b36c96941524e62268c41852082902),(11148,p 0x4f3c2f9ee69d358b32b94941320e61e58841842082102),(2230,p 0x4f3c2f9ee69d358b2ea92941320e61a48841842082102),(10033,p 0x4f3c2f9ce69d358b2ea92941120e61a48841842082102),(4459,p 0x13c2f9ce70d630a92948739c294a)] ?_
  decide +kernel

end Pure20L259
