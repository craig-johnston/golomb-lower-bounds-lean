import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13447 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,0,11,0,15,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a13d8b3ad98941728e62688e41872083902),(1,p 0x9d383d3a2e69f3d8b3ad98941728e62678e41862083102),(1,p 0x9d383d09ee69f398b36c96941524e62268a41852082902),(1,p 0x9d083cf9ce69d358b32a94941320e61a58841842082102),(1,p 0x10840739c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step13448 : Forces 20 259 17 [1,3,6,16,0,14,0,12,0,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70c630a92948739c294a)] ?_
  decide +kernel

theorem step13449 : Forces 20 259 17 [1,3,6,0,16,14,0,12,0,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d373509ec59d6cc4a0b94730939488e41872083902),(133,p 0x4e9c1e9d1734f9ec59d6cc4a0b94730939478e41862083102),(400,p 0x4e9c1e84f734f9cc59b64b4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step16378 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,0,8,0,11,0,15,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734f9cc59b64b4a0524e25262268a41852082902),(1,p 0x27420f3e739a74d62ccaa525025271a58841842082102),(1,p 0x842039ce18c6152529162108)] ?_
  decide +kernel

theorem step16379 : Forces 20 259 18 [1,3,6,17,0,14,16,12,0,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e73863185494a4294a)] ?_
  decide +kernel

theorem step16380 : Forces 20 259 18 [1,3,6,0,17,14,16,12,0,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 10004 [(244,p 0x274e0f4e9b9a84f62ceb662502d2714930949488e41872083902),(488,p 0x13a707a13dcd3e73166d92d2814938949868c41862083102),(1463,p 0x10840739c318c2a4a52)] ?_
  decide +kernel

theorem step17958 : Forces 20 259 20 [1,3,6,0,0,14,16,12,17,0,8,0,11,0,15,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17959 : Forces 20 259 20 [1,3,6,19,0,14,16,12,17,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step17960 : Forces 20 259 20 [1,3,6,0,19,14,16,12,17,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 10003 [(476,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(159,p 0x4e9c1e8d0734f9cc59b314916a40a51c68c41862083102),(159,p 0x274e0f427b9a74e62cd96a48b52068a41852082902),(158,p 0x21080e7386318)] ?_
  decide +kernel

theorem step17961 : Forces 20 259 20 [1,3,6,0,0,14,16,12,17,19,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9c1e9d373509ec58e6286b1235882688e41872083902),(208,p 0x274e0f427b9a7ce62c6b1431892268a41852082902),(208,p 0x9d083cf9ee69b358b1a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17962 : Forces 20 259 20 [1,3,6,0,0,14,16,12,17,0,8,19,11,0,15,0,13,5,2] [] Required := by
  refine collision 5 7 11 13 30 ?_
  decide +kernel

theorem step17963 : Forces 20 259 20 [1,3,6,0,0,14,16,12,17,0,8,0,11,19,15,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 45 ?_
  decide +kernel

theorem step17964 : Forces 20 259 20 [1,3,6,0,0,14,16,12,17,0,8,0,11,0,15,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17526 : Forces 20 259 19 [1,3,6,0,0,14,16,12,17,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step17958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17959⟩, step17960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17961⟩, True.intro⟩, step17962⟩, True.intro⟩, step17963⟩, True.intro⟩, step17964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16381 : Forces 20 259 18 [1,3,6,0,0,14,16,12,17,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17526
  decide +kernel

theorem step16382 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,17,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 10003 [(301,p 0x274e0f4e9b9a84f62c7b146cd4a0624e2d262689041872083902),(150,p 0x274e0f4e8b9a7cf62c73146cc4a05a4e29262278c41862083102),(226,p 0x274e0f427b9a74e62c6b145cb4a0524e25262268a41852082902),(150,p 0x4e841e7ce734d9ac59525281a48841842082102)] ?_
  decide +kernel

theorem step16383 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,0,8,17,11,0,15,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step16384 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,0,8,0,11,17,15,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 28 ?_
  decide +kernel

theorem step16385 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,0,8,0,11,0,15,17,13,5,2] [] Required := by
  refine collision 5 7 15 17 30 ?_
  decide +kernel

theorem step13450 : Forces 20 259 17 [1,3,6,0,0,14,16,12,0,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step16378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16379⟩, step16380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16381⟩, step16382⟩, True.intro⟩, step16383⟩, True.intro⟩, step16384⟩, True.intro⟩, step16385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16386 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,0,11,0,15,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a41728e62688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a41728e62678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a41524e62268a41852082902),(1,p 0x4e841e7ce734e9ac599294914a41320e61a58841842082102),(1,p 0x42101ce70c63052941ce7162108)] ?_
  decide +kernel

theorem step16387 : Forces 20 259 18 [1,3,6,17,0,14,0,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10840739c318c14a50739c294a)] ?_
  decide +kernel

theorem step16388 : Forces 20 259 18 [1,3,6,0,17,14,0,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 9995 [(88,p 0x274e0f4e9b9a84f62ce9aa48c520b94730939488e41872083902),(438,p 0x274e0f4e8b9a7cf62ce9aa48c520b94730939478e41862083102),(263,p 0x274e0f427b9a74e62cd96a48b520992730839468a41852082902)] ?_
  decide +kernel

theorem step17965 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,0,11,0,15,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17966 : Forces 20 259 20 [1,3,6,19,0,14,17,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step17967 : Forces 20 259 20 [1,3,6,0,19,14,17,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 10003 [(476,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(159,p 0x4e9c1e8d0734f9cc59b314916a40a51c68c41862083102),(159,p 0x274e0f427b9a74e62cd96a48b52068a41852082902),(158,p 0x21080e7386318)] ?_
  decide +kernel

theorem step17968 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,19,8,0,11,0,15,0,13,5,2] [] Required := by
  refine collision 5 8 8 11 43 ?_
  decide +kernel

theorem step17969 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,19,11,0,15,0,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x9d383d0a0e68f73073966cc5245a9029472268c41852082902),(1,p 0x739c)] ?_
  decide +kernel

theorem step17970 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,0,11,19,15,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 45 ?_
  decide +kernel

theorem step17971 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,0,11,0,15,19,13,5,2] [] Required := by
  refine priced 10002 [(417,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(208,p 0x213dcd3e73166cc5245a9029472268a41852082902),(208,p 0x7cf734d9ac5972d491a58841842082102),(417,p 0x6318)] ?_
  decide +kernel

theorem step17527 : Forces 20 259 19 [1,3,6,0,0,14,17,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step17965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17966⟩, step17967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17968⟩, True.intro⟩, step17969⟩, True.intro⟩, step17970⟩, True.intro⟩, step17971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16389 : Forces 20 259 18 [1,3,6,0,0,14,17,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17527
  decide +kernel

theorem step16390 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,17,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 99 [(5,p 0x274e0f4e8b9a7cf62c7314358918c41728e62678e41862083102),(2,p 0x13a707a13dcd3e7316358a18c49524e62268a41852082902),(1,p 0x9d183cf9ee69d358b18c51320e61a58841842082102),(1,p 0x4e841e7ce734d98c59320e61a58841842082102)] ?_
  decide +kernel

theorem step16391 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,17,11,0,15,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 28 ?_
  decide +kernel

theorem step16392 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,0,11,17,15,0,13,5,2] [] Required := by
  refine collision 7 9 12 14 28 ?_
  decide +kernel

theorem step16393 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,0,11,0,15,17,13,5,2] [] Required := by
  refine priced 10002 [(111,p 0x9d373509ec59d354918a41724e62678c41862083102),(283,p 0x950734f9cc59b314916a41724e62268c41862083102),(31,p 0x950734e9cc59b314916a41724e62268c41862083102),(283,p 0x84f734e9cc59b314916a41524e62268a41852082902),(384,p 0x7cf734d9ac5972d4914a41320e61a58841842082102),(81,p 0x3e739a6cd62cb94a4911ce61a48841842082102),(819,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step13451 : Forces 20 259 17 [1,3,6,0,0,14,0,12,16,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step16386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16387⟩, step16388⟩, True.intro⟩, step16389⟩, True.intro⟩, True.intro⟩, step16390⟩, True.intro⟩, step16391⟩, True.intro⟩, step16392⟩, True.intro⟩, step16393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13452 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,16,8,0,11,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70c6304a521ce7162108)] ?_
  decide +kernel

theorem step13453 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,16,11,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce2a4a521ce7162108)] ?_
  decide +kernel

theorem step13454 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,0,11,16,15,0,13,5,2] [] Required := by
  refine priced 9997 [(247,p 0x4e9c1e4e0e2706a1418b3ee9a94192ce62689041872083902),(123,p 0x4e9c1e4e0e2706a13d8b3ad9a94172ce62688e41872083902),(247,p 0x4e9c1e4e0e21069f3d8b36c96941724e62268c41862083102),(124,p 0x23081b318b2e99294111ce61648841842082102)] ?_
  decide +kernel

theorem step13455 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,0,11,0,15,16,13,5,2] [] Required := by
  refine priced 10001 [(38,p 0x13a6e6a13d8b3ad9894192ce62688e41872083902),(21,p 0x13a6e69f3d8b3ad9894172ce62688e41872083902),(267,p 0x13a2e69f3d8b3ad98941728e62678e41862083102),(80,p 0x13a2e69f3d8b3ad98941724e62678e41862083102),(32,p 0x13a2e69f3d8b3ac98941724e62278c41862083102),(55,p 0x119ee69f398b36c96941524e62268a41852082902),(184,p 0x109ee69d398b36b96941324e62268a41852082902),(29,p 0x109ee69d398b36b96941324e61e68a41852082902),(182,p 0xf9ee69d358b32b92941320e61e58841842082102),(11,p 0xf9ee69b358b2ea92941320e61a58841842082102),(10,p 0xf9ee69b358b2ea92941320e61a48841842082102),(11,p 0xf9ce69b358b2ea92941320e61a48841842082102),(44,p 0xf9ce69b358b2e99294111ce61648841842082102),(42,p 0xe9ce699318b2e99294111ce6162108),(45,p 0x1ce719318b2a4a5220e7162108)] ?_
  decide +kernel

theorem step9828 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,0,8,0,11,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step13447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13448⟩, step13449⟩, True.intro⟩, step13450⟩, True.intro⟩, step13451⟩, step13452⟩, True.intro⟩, step13453⟩, True.intro⟩, step13454⟩, True.intro⟩, step13455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9829 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,0,8,0,11,0,0,15,13,5,2] [] Required := by
  refine priced 10005 [(556,p 0x4f3a2e69f3d8b3ad98941728e62678e41862083102),(555,p 0x42f9ce69b358b2ea92941120e61a48841842082102)] ?_
  decide +kernel

end Pure20L259
