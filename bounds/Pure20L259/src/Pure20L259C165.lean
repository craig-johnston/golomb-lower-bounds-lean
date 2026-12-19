import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13420 : Forces 20 259 17 [1,3,6,0,0,14,15,12,0,0,8,0,11,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373509ec59d6cc4a05a4e29262688e41872083902),(1,p 0x9e79d1734f9ec59d6cc4a05a4e29262678e41862083102),(1,p 0x9e784f734f9cc59b64b4a0524e25262268a41852082902),(1,p 0x4f0be739a74d62ccaa525025271a58841842082102),(1,p 0x85f39ce18c6152529162108)] ?_
  decide +kernel

theorem step13421 : Forces 20 259 17 [1,3,6,16,0,14,15,12,0,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce73863185494a4294a)] ?_
  decide +kernel

theorem step13422 : Forces 20 259 17 [1,3,6,0,16,14,15,12,0,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 9996 [(364,p 0x4f3ce9b9a84f62ceb66a502d2716930949488e41872083902),(81,p 0x4f3ce8b9a7cf62ceb662502d2716930949488e41872083902),(41,p 0x279e13dcd3e73166d92d2814938949868a41852082902),(202,p 0x279e13dcd3a73166d72d2812938949868a41852082902),(243,p 0x8df74e734d98c5974c94a02108)] ?_
  decide +kernel

theorem step13423 : Forces 20 259 17 [1,3,6,0,0,14,15,12,16,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 9999 [(310,p 0x4f3ce9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(123,p 0x4f3ce8b9a7cf62ce9aa48d5205a8e2d462688e41872083902),(31,p 0x279e13dcd3e73166cc5245a9029472278c41862083102),(527,p 0x9e17ce734d9ac59729491a48841842082102),(31,p 0x217dd39cd3663162d4a1a48841842082102),(62,p 0x85f39ce18c60a528294a),(619,p 0x1f39ce18c60a528294a)] ?_
  decide +kernel

theorem step13424 : Forces 20 259 17 [1,3,6,0,0,14,15,12,0,16,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce73863182529162108)] ?_
  decide +kernel

theorem step13425 : Forces 20 259 17 [1,3,6,0,0,14,15,12,0,0,8,16,11,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step13426 : Forces 20 259 17 [1,3,6,0,0,14,15,12,0,0,8,0,11,16,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step13427 : Forces 20 259 17 [1,3,6,0,0,14,15,12,0,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine priced 10005 [(385,p 0x4e9c1e9d373509ec59d6cd4a05a4e2d262688e41872083902),(192,p 0x4e9c1e84f734f9cc59b64b4a0524e25262268c41852082902),(192,p 0x13a1079f39cd366b165d525281a48841842082102),(193,p 0x12a1079f39cd366b165d525281a48841842082102),(384,p 0xe73863185494a4294a)] ?_
  decide +kernel

theorem step13428 : Forces 20 259 17 [1,3,6,0,0,14,15,12,0,0,8,0,11,0,0,16,13,5,2] [] Required := by
  refine collision 5 7 15 17 29 ?_
  decide +kernel

theorem step9823 : Forces 20 259 16 [1,3,6,0,0,14,15,12,0,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13421⟩, step13422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13423⟩, step13424⟩, True.intro⟩, step13425⟩, True.intro⟩, step13426⟩, step13427⟩, step13428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13429 : Forces 20 259 17 [1,3,6,0,0,14,0,12,15,0,8,0,11,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373509ec59d354918a41728e62688e41872083902),(1,p 0x9e79d1734f9ec59d354918a41728e62678e41862083102),(1,p 0x9e784f734f9cc59b314916a41524e62268a41852082902),(1,p 0x9e17ce734e9ac599294914a41320e61a58841842082102),(1,p 0x42f9ce70c63052941ce7162108)] ?_
  decide +kernel

theorem step13430 : Forces 20 259 17 [1,3,6,16,0,14,0,12,15,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c318c14a50739c294a)] ?_
  decide +kernel

theorem step13431 : Forces 20 259 17 [1,3,6,0,16,14,0,12,15,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 40 [(2,p 0x4f3ce8b9a7cf62ce9aa48c520b94730939478e41862083102),(1,p 0x4f3c27b9a74e62cd98a48b520a92730839468c41862083102),(3,p 0x42101ce70c63039ce)] ?_
  decide +kernel

theorem step16354 : Forces 20 259 18 [1,3,6,0,0,14,16,12,15,0,8,0,11,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x4f3ce8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x279e13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x13c2f9ce69d358b32529229481a58841842082102),(1,p 0x217ce7386318294a162108)] ?_
  decide +kernel

theorem step16355 : Forces 20 259 18 [1,3,6,17,0,14,16,12,15,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step16356 : Forces 20 259 18 [1,3,6,0,17,14,16,12,15,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 40 [(2,p 0x13cf3a2e69f3d8b3a6a92314816a38a51878e41862083102),(1,p 0x9e784f734e9cc59b314916a40a51c68c41862083102),(2,p 0x217ce7386318),(1,p 0x21080e7386318)] ?_
  decide +kernel

theorem step16357 : Forces 20 259 18 [1,3,6,0,0,14,16,12,15,17,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 46 [(1,p 0x9e79d373509ec58e6286b1231882688e41872083902),(1,p 0x9e79d1734f9ec58e6286b1231882678e41862083102),(1,p 0x4f3c27b9a7ce62c6b1431892268a41852082902),(1,p 0x2785f39cd3a6b16318a1a58841842082102),(1,p 0x10be739c318c162108)] ?_
  decide +kernel

theorem step16358 : Forces 20 259 18 [1,3,6,0,0,14,16,12,15,0,8,17,11,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 28 ?_
  decide +kernel

theorem step16359 : Forces 20 259 18 [1,3,6,0,0,14,16,12,15,0,8,0,11,17,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 28 ?_
  decide +kernel

theorem step16360 : Forces 20 259 18 [1,3,6,0,0,14,16,12,15,0,8,0,11,0,17,0,13,5,2] [] Required := by
  refine priced 10000 [(378,p 0x274e0f4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(271,p 0x13a707a13dcd3e73166cc5245a9029472268c41852082902),(216,p 0x4e841e7ce734d9ac5972d491a48841842082102),(54,p 0x42101ce70c630294a),(324,p 0xe7386318)] ?_
  decide +kernel

theorem step16361 : Forces 20 259 18 [1,3,6,0,0,14,16,12,15,0,8,0,11,0,0,17,13,5,2] [] Required := by
  refine collision 5 7 15 17 30 ?_
  decide +kernel

theorem step13432 : Forces 20 259 17 [1,3,6,0,0,14,16,12,15,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16355⟩, step16356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16357⟩, True.intro⟩, step16358⟩, True.intro⟩, step16359⟩, step16360⟩, step16361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13433 : Forces 20 259 17 [1,3,6,0,0,14,0,12,15,16,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 1000001 [(2708,p 0x4f3ce9b9a85062c7b1439891ac4192ce62688e41872083902),(2365,p 0x4f3ce9b9a7cf62c7314358918c4192ce62688e41872083902),(41254,p 0x4f3ce8b9a7cf62c7314358918c41728e62678e41862083102),(144,p 0x279e745cd3e7b16398a1ac49724e62278e41862083102),(3109,p 0x279e741cd3e7b16358a18c49724e62278c41852082902),(43,p 0x279e13dcd3e7316358a18c49524e62268a41852082902),(86,p 0x279e13dcd3a7316358a18c49524e62268a41852082902),(16694,p 0x13cf09ee69d398b1ac51324e62268a41852082902),(86,p 0x13cf09ee69d398b1ac51320e61e68a41852082902),(9328,p 0x13c6f9ee69d398b18c51320e61e58a41842082102),(1419,p 0x13c6f9ee69b358b18c51320e61a58841842082102),(10919,p 0x9e17ce734d9ac59320e61a58841842082102),(1419,p 0x9e17ce734d9ac59320e61a48841842082102),(9400,p 0x85f74e734d98c58839c5922106),(5674,p 0x85f39ce32631620e7162108)] ?_
  decide +kernel

theorem step13434 : Forces 20 259 17 [1,3,6,0,0,14,0,12,15,0,8,16,11,0,0,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step13435 : Forces 20 259 17 [1,3,6,0,0,14,0,12,15,0,8,0,11,16,0,0,13,5,2] [] Required := by
  refine collision 7 9 12 14 27 ?_
  decide +kernel

theorem step16362 : Forces 20 259 18 [1,3,6,0,0,14,0,12,15,0,8,0,11,0,16,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373509ec59d354918a41728e62688e41872083902),(1,p 0x4e9c1e9d1734f9ec59d354918a41728e62678e41862083102),(1,p 0x4e9c1e84f734f9cc59b314916a41524e62268a41852082902),(1,p 0x4e841e7ce734e9ac599294914a41320e61a58841842082102),(1,p 0x42101ce70c63052941ce7162108)] ?_
  decide +kernel

theorem step16363 : Forces 20 259 18 [1,3,6,17,0,14,0,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step16364 : Forces 20 259 18 [1,3,6,0,17,14,0,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine priced 9995 [(88,p 0x274e0f4e9b9a84f62ce9aa48c520b94730939488e41872083902),(438,p 0x274e0f4e8b9a7cf62ce9aa48c520b94730939478e41862083102),(263,p 0x274e0f427b9a74e62cd96a48b520992730839468a41852082902)] ?_
  decide +kernel

theorem step17944 : Forces 20 259 20 [1,3,6,0,0,14,17,12,15,0,8,0,11,0,16,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x274e0f4e8b9a7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13a707a13dcd3e73166cc5245a9029472268a41852082902),(1,p 0x9d083cf9ce69d358b32529229481a58841842082102),(1,p 0x21080e7386318294a162108)] ?_
  decide +kernel

theorem step17945 : Forces 20 259 20 [1,3,6,19,0,14,17,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 29 ?_
  decide +kernel

theorem step17946 : Forces 20 259 20 [1,3,6,0,19,14,17,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine priced 10003 [(476,p 0x9d383d3a2e69f3d8b3a6a92314816a38a51878e41862083102),(159,p 0x4e9c1e8d0734f9cc59b314916a40a51c68c41862083102),(159,p 0x274e0f427b9a74e62cd96a48b52068a41852082902),(158,p 0x21080e7386318)] ?_
  decide +kernel

theorem step17947 : Forces 20 259 20 [1,3,6,0,0,14,17,12,15,19,8,0,11,0,16,0,13,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step17948 : Forces 20 259 20 [1,3,6,0,0,14,17,12,15,0,8,19,11,0,16,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step17949 : Forces 20 259 20 [1,3,6,0,0,14,17,12,15,0,8,0,11,19,16,0,13,5,2] [] Required := by
  refine priced 10005 [(278,p 0x13a707938389c1a84f62ce9aa48d5205a8e2d462688e41872083902),(278,p 0x13a707938388c1a7cf62ce9aa48c5205a8e29462678e41862083102),(277,p 0x9d083cd9ac5972d491a58841842082102),(556,p 0x6318)] ?_
  decide +kernel

theorem step17950 : Forces 20 259 20 [1,3,6,0,0,14,17,12,15,0,8,0,11,0,16,19,13,5,2] [] Required := by
  refine priced 10004 [(323,p 0x4e9b9a84f62ce9aa48d5205a8e2d462688e41872083902),(322,p 0x213dcd3e73166cc5245a9029472268a41852082902),(323,p 0x7cf734d9ac59729491a58841842082102),(322,p 0x39ce18c60a528294a)] ?_
  decide +kernel

theorem step17524 : Forces 20 259 19 [1,3,6,0,0,14,17,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step17944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17945⟩, step17946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17947⟩, True.intro⟩, step17948⟩, True.intro⟩, step17949⟩, True.intro⟩, step17950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16365 : Forces 20 259 18 [1,3,6,0,0,14,17,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17524
  decide +kernel

theorem step16366 : Forces 20 259 18 [1,3,6,0,0,14,0,12,15,17,8,0,11,0,16,0,13,5,2] [] Required := by
  refine priced 99 [(5,p 0x274e0f4e8b9a7cf62c7314358918c41728e62678e41862083102),(2,p 0x13a707a13dcd3e7316358a18c49524e62268a41852082902),(1,p 0x9d183cf9ee69d358b18c51320e61a58841842082102),(1,p 0x4e841e7ce734d98c59320e61a58841842082102)] ?_
  decide +kernel

theorem step16367 : Forces 20 259 18 [1,3,6,0,0,14,0,12,15,0,8,17,11,0,16,0,13,5,2] [] Required := by
  refine priced 10000 [(270,p 0x274e0f46839a3dcc1ee59b314916a41524e62268c41862083102),(676,p 0x274e0f427b9a3dcc1ce59b314916a41524e62268a41852082902),(135,p 0x9d083cf9ee68e730b96a49320e61a58841842082102),(270,p 0x42101ce70739c294a),(541,p 0x39ce)] ?_
  decide +kernel

theorem step16368 : Forces 20 259 18 [1,3,6,0,0,14,0,12,15,0,8,0,11,17,16,0,13,5,2] [] Required := by
  refine priced 10001 [(429,p 0x274e0f270711834f9ec59d354918a41728e62678c41862083102),(285,p 0x274e0f230710834f9ec59b314916a41524e62268c41862083102),(143,p 0x4e841e6cd62cb96a49320e61a58841842082102),(72,p 0x23081b318b16a5111ce61a48841842082102),(71,p 0xc63039ce),(857,p 0x39ce)] ?_
  decide +kernel

theorem step16369 : Forces 20 259 18 [1,3,6,0,0,14,0,12,15,0,8,0,11,0,16,17,13,5,2] [] Required := by
  refine priced 10002 [(111,p 0x9d373509ec59d354918a41724e62678c41862083102),(283,p 0x950734f9cc59b314916a41724e62268c41862083102),(31,p 0x950734e9cc59b314916a41724e62268c41862083102),(283,p 0x84f734e9cc59b314916a41524e62268a41852082902),(384,p 0x7cf734d9ac5972d4914a41320e61a58841842082102),(81,p 0x3e739a6cd62cb94a4911ce61a48841842082102),(819,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step13436 : Forces 20 259 17 [1,3,6,0,0,14,0,12,15,0,8,0,11,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step16362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16363⟩, step16364⟩, True.intro⟩, step16365⟩, True.intro⟩, True.intro⟩, step16366⟩, True.intro⟩, step16367⟩, True.intro⟩, step16368⟩, True.intro⟩, step16369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13437 : Forces 20 259 17 [1,3,6,0,0,14,0,12,15,0,8,0,11,0,0,16,13,5,2] [] Required := by
  refine priced 10000 [(56,p 0x279d373509ec59d35491aa41728e62678e41862083102),(369,p 0x279d1734f9ec59d354918a41728e62678e41862083102),(55,p 0x279d1734f9ec59d354918a41728e62678c41862083102),(213,p 0x2784f734e9cc59b2d4916a41324e62268c41852082902),(111,p 0x10be739a74d62cb96a49320e61a48841842082102),(190,p 0x10be739a6cd62cb94a49320e61a48841842082102),(23,p 0xf9ce719318b14a50739c294a),(100,p 0x39ce18c60739c294a)] ?_
  decide +kernel

theorem step9824 : Forces 20 259 16 [1,3,6,0,0,14,0,12,15,0,8,0,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13430⟩, step13431⟩, True.intro⟩, step13432⟩, True.intro⟩, True.intro⟩, step13433⟩, True.intro⟩, step13434⟩, True.intro⟩, step13435⟩, step13436⟩, step13437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9825 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,15,8,0,11,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(39,p 0x9e79d373509ec58f628e9a94192ce62a89041882084102),(178,p 0x9e79d3734f9ec58e628d9894172ce62688e41872083902),(280,p 0x9e79d0734f9ec58e628d98941728e62278c41862083102),(77,p 0x9e78d0734f9cc58e628c96941724e62268c41862083102),(70,p 0x9e784f734e9cc58d628c96941524e62268c41852082902),(233,p 0x9e17ce734d9ac58c628a92941120e61a48841842082102),(209,p 0x10be739c318c12948739c294a)] ?_
  decide +kernel

theorem step9826 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,0,8,15,11,0,0,0,13,5,2] [] Required := by
  refine priced 10002 [(105,p 0x9e79d07347b983dcb3ad98941724e62278c41862083102),(106,p 0x9e784f7347b9839cb36c96941524e62268c41852082902),(315,p 0x9e784f7347b9839cb36c96941324e62268c41852082902),(106,p 0x9e784f7347b9839cb36c96941324e62268a41852082902),(210,p 0x2585f39cd2ea92941120e61a48841842082102),(632,p 0x237df39cd2e99294111ce61a48841842082102),(105,p 0x217ce738aa64a501ce7162108),(1684,p 0x217ce738a92948739c294a)] ?_
  decide +kernel

theorem step13438 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,0,11,15,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6a13d8b3ad98941728e62688e41872083902),(1,p 0x9e74dee22f69f3d8b3ad98941728e62678e41862083102),(1,p 0x9e741ee1ef69f398b36c96941524e62268a41852082902),(1,p 0x4f09ef71d358b32a94941320e61a58841842082102),(1,p 0x427bde318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step13439 : Forces 20 259 17 [1,3,6,16,0,14,0,12,0,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine collision 0 4 12 14 26 ?_
  decide +kernel

theorem step13440 : Forces 20 259 17 [1,3,6,0,16,14,0,12,0,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine priced 9995 [(126,p 0x4f3a6f7137b50a0c59f74d4a0c96730a39489041882084102),(23,p 0x4f3a6f7137b509ec59d6cd4a0b94730939488e41872083902),(207,p 0x4f3a6f7117b4f9ec59d6cc4a0b94730939478e41862083102),(57,p 0x4f3a6f7107b4f9ec59d6cc4a0b92730939478c41862083102),(287,p 0x4f3a2f7107b4f9cc59b64b4a0a92730839468c41862083102),(207,p 0x1084063185494a439ce),(126,p 0x421018c6094a439ce),(207,p 0x21080c63039ce)] ?_
  decide +kernel

theorem step13441 : Forces 20 259 17 [1,3,6,0,0,14,16,12,0,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine priced 9997 [(476,p 0x4f3a6f7137b509ec59d6cd4a05a4e2d262688e41872083902),(238,p 0x9df3dee366b165d525281a48841842082102),(238,p 0x8df3dee366b165d525281a48841842082102),(477,p 0x84f7bc63185494a4294a)] ?_
  decide +kernel

theorem step16370 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,0,11,15,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b509ec59d354918a41728e62688e41872083902),(1,p 0x4f3a6f7117b4f9ec59d354918a41728e62678e41862083102),(1,p 0x4f3a0f70f7b4f9cc59b314916a41524e62268a41852082902),(1,p 0x2784f7b8e9ac599294914a41320e61a58841842082102),(1,p 0x109ef78c63052941ce7162108)] ?_
  decide +kernel

theorem step16371 : Forces 20 259 18 [1,3,6,17,0,14,0,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine collision 1 4 12 14 26 ?_
  decide +kernel

theorem step16372 : Forces 20 259 18 [1,3,6,0,17,14,0,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine priced 10001 [(31,p 0x279d37b88bda7cf62ce9aa48c520b94730939488e41872083902),(441,p 0x279d37b88bda7cf62ce9aa48c520b94730939478e41862083102),(94,p 0x279d37b883da7cf62ce9aa48c520b92730939478e41862083102),(94,p 0x279d17b883da7ce62cd98a48b520a92730839468c41862083102),(95,p 0x278d07b87bda74e62cc96a48b520992730839468a41852082902),(471,p 0x21080c63039ce)] ?_
  decide +kernel

theorem step17951 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,0,11,15,0,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x279d37b89bda84f62ce9aa48c5205a8e29462688e41872083902),(1,p 0x279d37b88bda7cf62ce9aa48c5205a8e29462678e41862083102),(1,p 0x13ce83dc3ded3e73166cc5245a9029472268a41852082902),(1,p 0x4f09ef71d358b32529229481a58841842082102),(1,p 0x84f7bc6318294a162108)] ?_
  decide +kernel

theorem step17952 : Forces 20 259 20 [1,3,6,19,0,14,17,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine collision 1 4 7 9 28 ?_
  decide +kernel

theorem step17953 : Forces 20 259 20 [1,3,6,0,19,14,17,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine priced 9997 [(588,p 0x9e74dee22f69f3d8b3a6a92314816a38a51888e41872083902),(1177,p 0x109ef78c6305294),(588,p 0x108406318)] ?_
  decide +kernel

theorem step17954 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,19,8,0,11,15,0,0,13,5,2] [] Required := by
  refine collision 5 8 8 11 43 ?_
  decide +kernel

theorem step17955 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,19,11,15,0,0,13,5,2] [] Required := by
  refine collision 6 9 11 14 45 ?_
  decide +kernel

theorem step17956 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,0,11,15,19,0,13,5,2] [] Required := by
  refine collision 6 9 12 15 45 ?_
  decide +kernel

theorem step17957 : Forces 20 259 20 [1,3,6,0,0,14,17,12,16,0,8,0,11,15,0,19,13,5,2] [] Required := by
  refine priced 10005 [(556,p 0x9d37b88bda7cf62ce9aa48c5205a8e29462678e41862083102),(555,p 0x84f7b8d9ac59729491a48841842082102)] ?_
  decide +kernel

theorem step17525 : Forces 20 259 19 [1,3,6,0,0,14,17,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17952⟩, step17953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17954⟩, True.intro⟩, step17955⟩, True.intro⟩, True.intro⟩, step17956⟩, step17957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16373 : Forces 20 259 18 [1,3,6,0,0,14,17,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17525
  decide +kernel

theorem step16374 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,17,8,0,11,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc63181ce7162108)] ?_
  decide +kernel

theorem step16375 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,17,11,15,0,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 28 ?_
  decide +kernel

theorem step16376 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,0,11,15,17,0,13,5,2] [] Required := by
  refine priced 10001 [(429,p 0x274e0f270711834f9ec59d354918a41728e62678c41862083102),(285,p 0x274e0f230710834f9ec59b314916a41524e62268c41862083102),(143,p 0x4e841e6cd62cb96a49320e61a58841842082102),(72,p 0x23081b318b16a5111ce61a48841842082102),(71,p 0xc63039ce),(857,p 0x39ce)] ?_
  decide +kernel

theorem step16377 : Forces 20 259 18 [1,3,6,0,0,14,0,12,16,0,8,0,11,15,0,17,13,5,2] [] Required := by
  refine priced 10001 [(455,p 0x13a6f7117b4f9ec59d354918a41728e62678c41862083102),(113,p 0x13a4f7107b4f9cc59b314916a41524e62268c41862083102),(455,p 0x427bdc6cd62cb94a4911ce61a48841842082102),(227,p 0x3e7bdc6cc62cb94a4911ce61a48841842082102),(909,p 0x739c294a)] ?_
  decide +kernel

theorem step13442 : Forces 20 259 17 [1,3,6,0,0,14,0,12,16,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step16370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16371⟩, step16372⟩, True.intro⟩, step16373⟩, True.intro⟩, True.intro⟩, step16374⟩, True.intro⟩, step16375⟩, True.intro⟩, True.intro⟩, step16376⟩, step16377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13443 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,16,8,0,11,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78c6304a521ce7162108)] ?_
  decide +kernel

theorem step13444 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,16,11,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def2a4a521ce7162108)] ?_
  decide +kernel

theorem step13445 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,0,11,15,16,0,13,5,2] [] Required := by
  refine priced 9997 [(247,p 0x4e9c1e4e0e2706a1418b3ee9a94192ce62689041872083902),(123,p 0x4e9c1e4e0e2706a13d8b3ad9a94172ce62688e41872083902),(247,p 0x4e9c1e4e0e21069f3d8b36c96941724e62268c41862083102),(124,p 0x23081b318b2e99294111ce61648841842082102)] ?_
  decide +kernel

theorem step13446 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,0,8,0,11,15,0,16,13,5,2] [] Required := by
  refine priced 10002 [(149,p 0x274dee26f6a13d8b3ad98941728e62688e41872083902),(299,p 0x274dee22f69f3d8b3ad98941728e62678c41862083102),(149,p 0x2745ee20f69d398b36c96941524e62268c41862083102),(448,p 0x109ef71b358b2ea92941120e61a48841842082102),(448,p 0xc630a92948739c294a)] ?_
  decide +kernel

theorem step9827 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,0,8,0,11,15,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step13438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13439⟩, step13440⟩, True.intro⟩, step13441⟩, True.intro⟩, step13442⟩, step13443⟩, True.intro⟩, step13444⟩, True.intro⟩, True.intro⟩, step13445⟩, step13446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
