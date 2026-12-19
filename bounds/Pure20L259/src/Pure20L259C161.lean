import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13357 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,8,0,11,0,14,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3ad98940b49caa688e41872083902),(1,p 0x9d383d3a2e69f3d8b3ad98940b49caa678e41862083102),(1,p 0x9d383d09ee69f398b36c96940a49c9a268a41852082902),(1,p 0x9d083cf9ce69d358b32a94940949c89a58841842082102),(1,p 0x21080e73863185494a46962108)] ?_
  decide +kernel

theorem step13358 : Forces 20 259 17 [1,3,6,16,0,0,12,15,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce18c61525291a294a)] ?_
  decide +kernel

theorem step13359 : Forces 20 259 17 [1,3,6,0,16,0,12,15,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d6cc4a05a4e54931488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e54931478e41862083102),(400,p 0x4e9c1e84f734f9cc59b64b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step16298 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734f9cc59b64b4a0524e25262268a41852082902),(1,p 0x27420f3e739a74d62ccaa525025271a58841842082102),(1,p 0x842039ce18c6152529162108)] ?_
  decide +kernel

theorem step16299 : Forces 20 259 18 [1,3,6,17,0,16,12,15,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step16300 : Forces 20 259 18 [1,3,6,0,17,16,12,15,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10004 [(244,p 0x274e0f4e9b9a84f62ceb662502d2714930949488e41872083902),(488,p 0x13a707a13dcd3e73166d92d2814938949868c41862083102),(1463,p 0x10840739c318c2a4a52)] ?_
  decide +kernel

theorem step17916 : Forces 20 259 20 [1,3,6,0,0,16,12,15,17,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17917 : Forces 20 259 20 [1,3,6,19,0,16,12,15,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 1 4 5 7 28 ?_
  decide +kernel

theorem step17918 : Forces 20 259 20 [1,3,6,0,19,16,12,15,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3a6a92314816a38a51888e41872083902),(133,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(400,p 0x4e9c1e84f734f9cc59b314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step17919 : Forces 20 259 20 [1,3,6,0,0,16,12,15,17,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step17920 : Forces 20 259 20 [1,3,6,0,0,16,12,15,17,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step17921 : Forces 20 259 20 [1,3,6,0,0,16,12,15,17,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 44 ?_
  decide +kernel

theorem step17922 : Forces 20 259 20 [1,3,6,0,0,16,12,15,17,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine collision 7 9 15 17 32 ?_
  decide +kernel

theorem step17513 : Forces 20 259 19 [1,3,6,0,0,16,12,15,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17917⟩, step17918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17919⟩, True.intro⟩, step17920⟩, True.intro⟩, step17921⟩, True.intro⟩, step17922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16301 : Forces 20 259 18 [1,3,6,0,0,16,12,15,17,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17513
  decide +kernel

theorem step16302 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(308,p 0x274e0f4e9b9a84f62c7b146cc4a05a4e2d262688e41872083902),(20,p 0x274e0f4e8b9a7cf62c73146cc4a05a4e29262278e41872083902),(385,p 0x274e0f427b9a7ce62c6b1464b4a0524e25262268a41852082902),(38,p 0x13a707a13dcd3a6b16358a2e5a5025271e58a41852082902),(135,p 0x13a1079f3dcd366b16318a2e4a5025271a58841842082102)] ?_
  decide +kernel

theorem step16303 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine collision 5 7 11 13 28 ?_
  decide +kernel

theorem step16304 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 28 ?_
  decide +kernel

theorem step16305 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine priced 10002 [(293,p 0x9d373509ec59d6cc4a05a4e29262688e41872083902),(440,p 0x84f734f9cc59b64b4a0524e25262268a41852082902),(183,p 0x427b9a74d62ccae525025271e58841842082102),(36,p 0x1f39cd3663165d525281648841842082102)] ?_
  decide +kernel

theorem step13360 : Forces 20 259 17 [1,3,6,0,0,16,12,15,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16299⟩, step16300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16301⟩, step16302⟩, True.intro⟩, step16303⟩, True.intro⟩, step16304⟩, True.intro⟩, step16305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16306 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a40b51caa688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a40b51caa678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a40a51c9a268a41852082902),(1,p 0x27420f3e739a74d62cc94a48a52089a58841842082102),(1,p 0x842039ce18c60a5286962108)] ?_
  decide +kernel

theorem step16307 : Forces 20 259 18 [1,3,6,17,0,0,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step16308 : Forces 20 259 18 [1,3,6,0,17,0,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(273,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e54931488e41872083902),(91,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e54931478e41862083102),(454,p 0x274e0f427b9a7ce62cd98a48b520528e4c831468a41852082902),(91,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step17923 : Forces 20 259 20 [1,3,6,0,0,17,12,15,16,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17924 : Forces 20 259 20 [1,3,6,19,0,17,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 5 7 29 ?_
  decide +kernel

theorem step17925 : Forces 20 259 20 [1,3,6,0,19,17,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3a6a92314816a38a51888e41872083902),(133,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(400,p 0x4e9c1e84f734f9cc59b314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step17926 : Forces 20 259 20 [1,3,6,0,0,17,12,15,16,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step17927 : Forces 20 259 20 [1,3,6,0,0,17,12,15,16,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step17928 : Forces 20 259 20 [1,3,6,0,0,17,12,15,16,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine collision 5 8 12 15 44 ?_
  decide +kernel

theorem step17929 : Forces 20 259 20 [1,3,6,0,0,17,12,15,16,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17514 : Forces 20 259 19 [1,3,6,0,0,17,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17924⟩, step17925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17926⟩, True.intro⟩, step17927⟩, True.intro⟩, step17928⟩, True.intro⟩, step17929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16309 : Forces 20 259 18 [1,3,6,0,0,17,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17514
  decide +kernel

theorem step16310 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(417,p 0x13a707a745cd3e7b16398a1ac48c620aa678e41862083102),(416,p 0x9d383d09ee69f398b1ac50c6249a268a41852082902),(417,p 0x42101ce7063182108)] ?_
  decide +kernel

theorem step16311 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine priced 9999 [(781,p 0x274e0f427b9a3dcc1ce59b314916a40a51c9a268a41852082902),(39,p 0x4e841e7cf734739864b52489e58a41852082902),(196,p 0x27420f3e739a5ca52489a48841842082102),(195,p 0x27420f3e739a5ca52479a48841842082102),(78,p 0x23420f3e739a5ca52479a48841842082102),(195,p 0x23420f3e739a5ca52479648841842082102),(1563,p 0x39ce1a294a)] ?_
  decide +kernel

theorem step16312 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 7 9 13 15 31 ?_
  decide +kernel

theorem step16313 : Forces 20 259 18 [1,3,6,0,0,0,12,15,16,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine collision 7 9 14 16 31 ?_
  decide +kernel

theorem step13361 : Forces 20 259 17 [1,3,6,0,0,0,12,15,16,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16307⟩, step16308⟩, step16309⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16310⟩, True.intro⟩, step16311⟩, True.intro⟩, step16312⟩, True.intro⟩, step16313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13362 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,16,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce18c6094a46962108)] ?_
  decide +kernel

theorem step13363 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,8,16,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step13364 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,8,0,11,16,14,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step13365 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,0,8,0,11,0,14,16,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x13a6e6a13d8b3ad98940c49cba688e41872083902),(21,p 0x13a6e69f3d8b3ad98940b49cba688e41872083902),(267,p 0x13a2e69f3d8b3ad98940b49caa678e41862083102),(80,p 0x13a2e69f3d8b3ad98940b49c9a678e41862083102),(32,p 0x13a2e69f3d8b3ac98940b49c9a278c41862083102),(55,p 0x119ee69f398b36c96940a49c9a268a41852082902),(184,p 0x109ee69d398b36b96940949c9a268a41852082902),(29,p 0x109ee69d398b36b96940949c99e68a41852082902),(182,p 0xf9ee69d358b32b92940949c89e58841842082102),(11,p 0xf9ee69b358b2ea92940949c89a58841842082102),(10,p 0xf9ee69b358b2ea92940949c89a48841842082102),(11,p 0xf9ce69b358b2ea92940949c89a48841842082102),(44,p 0x7ce734d9ac5974c94a079648841842082102),(42,p 0x74e734c98c5974c94a07962108),(45,p 0x39ce3263165494a46962108)] ?_
  decide +kernel

theorem step9784 : Forces 20 259 16 [1,3,6,0,0,0,12,15,0,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step13357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13358⟩, step13359⟩, step13360⟩, True.intro⟩, True.intro⟩, step13361⟩, step13362⟩, True.intro⟩, step13363⟩, True.intro⟩, step13364⟩, True.intro⟩, step13365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13366 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,8,0,11,0,14,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3a6a9264b41caa688e41872083902),(1,p 0x9d383d3a2e69f3d8b3a6a9264b41caa678e41862083102),(1,p 0x9d383d09ee69f398b3662925ca41c9a268a41852082902),(1,p 0x9d083cf9ce69d358b32529254941c89a58841842082102),(1,p 0x10840739c318c14a5084206962108)] ?_
  decide +kernel

theorem step13367 : Forces 20 259 17 [1,3,6,16,0,0,12,0,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70c630529421081a294a)] ?_
  decide +kernel

theorem step13368 : Forces 20 259 17 [1,3,6,0,16,0,12,0,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d3549325a0e54931488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d3549325a0e54931478e41862083102),(400,p 0x4e9c1e84f734f9cc59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step16314 : Forces 20 259 18 [1,3,6,0,0,16,12,0,15,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d3549325a0e29062688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d3549325a0e29062678e41862083102),(1,p 0x4e9c1e84f734f9cc59b31492e520e25062268a41852082902),(1,p 0x4e841e7ce734e9ac59929492a4a0e21061a58841842082102),(1,p 0x42101ce70c63052942108162108)] ?_
  decide +kernel

theorem step16315 : Forces 20 259 18 [1,3,6,17,0,16,12,0,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10840739c318c14a508420294a)] ?_
  decide +kernel

theorem step16316 : Forces 20 259 18 [1,3,6,0,17,16,12,0,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x274e0f4e9b9a84f62ce9aa4992d0714830941488e41872083902),(133,p 0x274e0f4e8b9a7cf62ce9aa4992d0714830941478e41862083102),(400,p 0x274e0f427b9a7ce62cd98a497290712830841468a41852082902)] ?_
  decide +kernel

theorem step17930 : Forces 20 259 20 [1,3,6,0,0,16,12,17,15,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17931 : Forces 20 259 20 [1,3,6,19,0,16,12,17,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 29 ?_
  decide +kernel

theorem step17932 : Forces 20 259 20 [1,3,6,0,19,16,12,17,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3a6a92314816a38a51888e41872083902),(133,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(400,p 0x4e9c1e84f734f9cc59b314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step17933 : Forces 20 259 20 [1,3,6,0,0,16,12,17,15,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9c1e9d373509ec58e6286b1235882688e41872083902),(208,p 0x274e0f427b9a7ce62c6b1431892268a41852082902),(208,p 0x9d083cf9ee69b358b1a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step18283 : Forces 20 259 22 [1,3,6,0,0,16,12,17,15,0,8,19,11,0,14,0,13,5,2] [21] Required := by
  refine priced 46 [(1,p 0x13a707a74dcd20e60f72ce9aa48c5205a8e29462688e41872083902),(1,p 0x13a707a745cd1ee60f72ce9aa48c5205a8e29462678e41862083102),(1,p 0x9d383d09ee68f73073966cc5245a9029472268a41852082902),(1,p 0x27420f3e739a39cc32529229481a58841842082102),(1,p 0x10840739c294a162108)] ?_
  decide +kernel

theorem step18284 : Forces 20 259 22 [1,3,6,21,0,16,12,17,15,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine collision 1 4 11 13 30 ?_
  decide +kernel

theorem step18285 : Forces 20 259 22 [1,3,6,0,21,16,12,17,15,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine priced 25 [(1,p 0x4e9c1e9d273483983dcb3a6a92314816a38a51878e41872083902),(1,p 0x274e0f427b9a3dcc1ce59b314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step18286 : Forces 20 259 22 [1,3,6,0,0,16,12,17,15,21,8,19,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 29 ?_
  decide +kernel

theorem step18287 : Forces 20 259 22 [1,3,6,0,0,16,12,17,15,0,8,19,11,21,14,0,13,5,2] [] Required := by
  refine collision 7 9 12 14 32 ?_
  decide +kernel

theorem step18288 : Forces 20 259 22 [1,3,6,0,0,16,12,17,15,0,8,19,11,0,14,21,13,5,2] [] Required := by
  refine priced 10001 [(714,p 0x109ee68f73073966cc5245a9029472268a41852082902),(715,p 0xf9ee6972d491a58841842082102),(1428,p 0xe738294a)] ?_
  decide +kernel

theorem step18160 : Forces 20 259 21 [1,3,6,0,0,16,12,17,15,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step18283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18284⟩, step18285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18287⟩, True.intro⟩, step18288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17934 : Forces 20 259 20 [1,3,6,0,0,16,12,17,15,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 19 ?_ step18160
  decide +kernel

theorem step17935 : Forces 20 259 20 [1,3,6,0,0,16,12,17,15,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 44 ?_
  decide +kernel

theorem step17936 : Forces 20 259 20 [1,3,6,0,0,16,12,17,15,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine collision 7 9 15 17 32 ?_
  decide +kernel

theorem step17515 : Forces 20 259 19 [1,3,6,0,0,16,12,17,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17931⟩, step17932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17933⟩, True.intro⟩, step17934⟩, True.intro⟩, step17935⟩, True.intro⟩, step17936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16317 : Forces 20 259 18 [1,3,6,0,0,16,12,17,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17515
  decide +kernel

theorem step16318 : Forces 20 259 18 [1,3,6,0,0,16,12,0,15,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 9996 [(506,p 0x274e0f4e8b9a7cf62c73143589325a0e29062678e41862083102),(253,p 0x274e0f427b9a7ce62c6b1431892e520e25062268a41852082902),(127,p 0x4e841e7ce734d98c59321071648841842082102)] ?_
  decide +kernel

theorem step16319 : Forces 20 259 18 [1,3,6,0,0,16,12,0,15,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine collision 5 7 11 13 28 ?_
  decide +kernel

theorem step16320 : Forces 20 259 18 [1,3,6,0,0,16,12,0,15,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 28 ?_
  decide +kernel

theorem step16321 : Forces 20 259 18 [1,3,6,0,0,16,12,0,15,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x9d373509ec59d354932620e2d062688e41872083902),(21,p 0x9d3734f9ec59d3549325a0e2d062688e41872083902),(267,p 0x9d1734f9ec59d3549325a0e29062678e41862083102),(80,p 0x9d1734f9ec59d3549325a0e25062678e41862083102),(32,p 0x9d1734f9ec59d3149325a0e25062278c41862083102),(55,p 0x8cf734f9cc59b31492e520e25062268a41852082902),(184,p 0x84f734e9cc59b2d492e4a0e25062268a41852082902),(29,p 0x84f734e9cc59b2d492e4a0e25061e68a41852082902),(182,p 0x7cf734e9ac5992d49264a0e21061e58841842082102),(11,p 0x7cf734d9ac5972949264a0e21061a58841842082102),(10,p 0x7cf734d9ac5972949264a0e21061a48841842082102),(11,p 0x7ce734d9ac5972949264a0e21061a48841842082102),(44,p 0xf9ce69b358b16a51321071648841842082102),(42,p 0xe9ce699318b16a5132107162108),(45,p 0x1ce719318b14a5112107162108)] ?_
  decide +kernel

theorem step13369 : Forces 20 259 17 [1,3,6,0,0,16,12,0,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16315⟩, step16316⟩, True.intro⟩, True.intro⟩, step16317⟩, True.intro⟩, step16318⟩, True.intro⟩, step16319⟩, True.intro⟩, step16320⟩, True.intro⟩, step16321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16322 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,8,0,11,0,14,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a40b51caa688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a40b51caa678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a40a51c9a268a41852082902),(1,p 0x27420f3e739a74d62cc94a48a52089a58841842082102),(1,p 0x842039ce18c60a5286962108)] ?_
  decide +kernel

theorem step16323 : Forces 20 259 18 [1,3,6,17,0,0,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e7386318294a1a294a)] ?_
  decide +kernel

theorem step16324 : Forces 20 259 18 [1,3,6,0,17,0,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(273,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e54931488e41872083902),(91,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e54931478e41862083102),(454,p 0x274e0f427b9a7ce62cd98a48b520528e4c831468a41852082902),(91,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step17937 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,8,0,11,0,14,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17938 : Forces 20 259 20 [1,3,6,19,0,17,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 28 ?_
  decide +kernel

theorem step17939 : Forces 20 259 20 [1,3,6,0,19,17,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x9d383d3a6e6a13d8b3a6a92314816a38a51888e41872083902),(133,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(400,p 0x4e9c1e84f734f9cc59b314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step17940 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,19,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9c1e9d373509ec58e6286b1235882688e41872083902),(208,p 0x274e0f427b9a7ce62c6b1431892268a41852082902),(208,p 0x9d083cf9ee69b358b1a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17941 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,8,19,11,0,14,0,13,5,2] [] Required := by
  refine priced 10001 [(714,p 0x9d383d09ee68f73073966cc5245a9029472268a41852082902),(715,p 0x9d083cf9ee6972d491a58841842082102),(1428,p 0xe738294a)] ?_
  decide +kernel

theorem step17942 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,8,0,11,19,14,0,13,5,2] [] Required := by
  refine priced 9995 [(526,p 0x13a707938389c1a84f62ce9aa48d5205a8e2d462688e41872083902),(132,p 0x9d083cd9ac59729491a48841842082102),(131,p 0x8d083cd9ac59729491a48841842082102),(264,p 0xc6305294),(263,p 0x6318)] ?_
  decide +kernel

theorem step17943 : Forces 20 259 20 [1,3,6,0,0,17,12,16,15,0,8,0,11,0,14,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17516 : Forces 20 259 19 [1,3,6,0,0,17,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step17937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17938⟩, step17939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17940⟩, True.intro⟩, step17941⟩, True.intro⟩, step17942⟩, True.intro⟩, step17943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16325 : Forces 20 259 18 [1,3,6,0,0,17,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17516
  decide +kernel

theorem step16326 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,17,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(417,p 0x13a707a745cd3e7b16398a1ac48c620aa678e41862083102),(416,p 0x9d383d09ee69f398b1ac50c6249a268a41852082902),(417,p 0x42101ce7063182108)] ?_
  decide +kernel

theorem step16327 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,8,17,11,0,14,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step16328 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,8,0,11,17,14,0,13,5,2] [] Required := by
  refine collision 7 9 13 15 31 ?_
  decide +kernel

theorem step16329 : Forces 20 259 18 [1,3,6,0,0,0,12,16,15,0,8,0,11,0,14,17,13,5,2] [] Required := by
  refine collision 7 9 14 16 31 ?_
  decide +kernel

theorem step13370 : Forces 20 259 17 [1,3,6,0,0,0,12,16,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step16322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16323⟩, step16324⟩, step16325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16326⟩, True.intro⟩, step16327⟩, True.intro⟩, step16328⟩, True.intro⟩, step16329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13371 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,16,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce18c6084206962108)] ?_
  decide +kernel

theorem step13372 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,8,16,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce14a5084206962108)] ?_
  decide +kernel

theorem step13373 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,8,0,11,16,14,0,13,5,2] [] Required := by
  refine priced 9996 [(125,p 0x4e9c1e4e0e2706a13d8b3e72926cc41cba688e41872083902),(224,p 0x4e9c1e4e0e2706a13d8b3a6a9264b41caa688e41872083902),(274,p 0x4e9c1e4e0e23069f3d8b3a6a9264b41c9a278c41862083102),(25,p 0x13a1079d358b2e5a924c941c89a48841842082102),(100,p 0x84206cc62c5a944c841c79648841842082102)] ?_
  decide +kernel

theorem step13374 : Forces 20 259 17 [1,3,6,0,0,0,12,0,15,0,8,0,11,0,14,16,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x13a6e6a13d8b3a6a9264c41cba688e41872083902),(21,p 0x13a6e69f3d8b3a6a9264b41cba688e41872083902),(267,p 0x13a2e69f3d8b3a6a9264b41caa678e41862083102),(80,p 0x13a2e69f3d8b3a6a9264b41c9a678e41862083102),(32,p 0x13a2e69f3d8b3a629264b41c9a278c41862083102),(55,p 0x119ee69f398b3662925ca41c9a268a41852082902),(184,p 0x109ee69d398b365a925c941c9a268a41852082902),(29,p 0x109ee69d398b365a925c941c99e68a41852082902),(182,p 0xf9ee69d358b325a924c941c89e58841842082102),(11,p 0xf9ee69b358b2e52924c941c89a58841842082102),(10,p 0xf9ee69b358b2e52924c941c89a48841842082102),(11,p 0xf9ce69b358b2e52924c941c89a48841842082102),(44,p 0x3e739a6cd62c5a944c841c79648841842082102),(42,p 0x3a739a64c62c5a944c841c7962108),(45,p 0x739c64c62c529444841c6962108)] ?_
  decide +kernel

theorem step9785 : Forces 20 259 16 [1,3,6,0,0,0,12,0,15,0,8,0,11,0,14,0,13,5,2] [] Required := by
  refine splitGap ?_ step13366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13367⟩, step13368⟩, step13369⟩, True.intro⟩, step13370⟩, True.intro⟩, step13371⟩, True.intro⟩, step13372⟩, True.intro⟩, step13373⟩, True.intro⟩, step13374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9786 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,15,8,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e73863184c84206962108)] ?_
  decide +kernel

theorem step9787 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,0,8,15,11,0,14,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce7154c84206962108)] ?_
  decide +kernel

end Pure20L259
