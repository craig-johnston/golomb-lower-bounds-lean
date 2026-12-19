import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step14491 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,15,0,8,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373509ec58e628d98941728e62688e41872083902),(1,p 0x9e79d1734f9ec58e628d98941728e62678e41862083102),(1,p 0x9e784f734f9cc58d628c96941524e62268a41852082902),(1,p 0x9e17ce734e9ac58c628a94941320e61a58841842082102),(1,p 0x42f9ce70c6304a521ce7162108)] ?_
  decide +kernel

theorem step14492 : Forces 20 259 17 [1,3,6,16,0,14,0,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 9 11 26 ?_
  decide +kernel

theorem step14493 : Forces 20 259 17 [1,3,6,0,16,14,0,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(308,p 0x4f3ce9b9a84f62c73146cd4a0b94730939488e41872083902),(49,p 0x4f3ce8b9a7cf62c73146cc4a0b94730939478e41862083102),(113,p 0x4f3c2839a7ce62c731464b4a0a92730839468c41862083102),(32,p 0x4f3c27b9a7ce62c6b1464b4a0a92730839468c41862083102),(227,p 0x4f3c27b9a7ce62c6b1464b4a0a92730839468a41852082902),(33,p 0x4f3c27b9a74d62c6b145cb4a0a92730839468a41852082902),(324,p 0x842039ce18c6094a439ce)] ?_
  decide +kernel

theorem step17002 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,15,0,8,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a84f62c73146cc4a05a4e29262688e41872083902),(1,p 0x4f3ce8b9a7cf62c73146cc4a05a4e29262678e41862083102),(1,p 0x4f3c27b9a7ce62c6b1464b4a0524e25262268a41852082902),(1,p 0x2785f39cd3a6b16318a2a525025271a58841842082102),(1,p 0x217ce73863182529162108)] ?_
  decide +kernel

theorem step17003 : Forces 20 259 18 [1,3,6,17,0,14,16,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step17004 : Forces 20 259 18 [1,3,6,0,17,14,16,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(286,p 0x279e74dcd427b163d8a3a6a50312716930a49489041882084102),(95,p 0x13cf09ee69f398b1ac5192d2814938949868a41852082902),(381,p 0x9e784f734e9cc58d628b96940a49c68a41852082902),(286,p 0x42f9ce70c6304a52),(285,p 0x217ce7386318),(286,p 0x10840739c)] ?_
  decide +kernel

theorem step17005 : Forces 20 259 18 [1,3,6,0,0,14,16,12,17,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 28 ?_
  decide +kernel

theorem step17006 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,15,17,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c2529162108)] ?_
  decide +kernel

theorem step17007 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,15,0,8,17,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc63182529162108)] ?_
  decide +kernel

theorem step17008 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,15,0,8,0,17,0,13,5,2] [] Required := by
  refine priced 10003 [(279,p 0x274e0f4e9b9a84f62c7b146cd4a05a4e2d262688e41872083902),(453,p 0x274e0f42839a7ce62c6b1464b4a0524e25262268c41852082902),(35,p 0x13a3079f3dcd3a6b16318a2e525025271a58a41842082102),(34,p 0x13a1079f3dcd3a6b16318a2e525025271a58a41842082102),(35,p 0x13a1079f3dcd3a6b16318a2e525025271a58841842082102),(35,p 0x4e841e7ce734d98c59525281a48841842082102)] ?_
  decide +kernel

theorem step17009 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,15,0,8,0,0,17,13,5,2] [] Required := by
  refine collision 5 7 15 17 30 ?_
  decide +kernel

theorem step14494 : Forces 20 259 17 [1,3,6,0,0,14,16,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17003⟩, step17004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17005⟩, True.intro⟩, True.intro⟩, step17006⟩, True.intro⟩, step17007⟩, step17008⟩, step17009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14495 : Forces 20 259 17 [1,3,6,0,0,14,0,12,16,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10001 [(99,p 0x4f3ce9b9a84f62c731435891ac4172ce62688e41872083902),(415,p 0x4f3ce8b9a7cf62c7314358918c41728e62678e41862083102),(59,p 0x279e141cd3e7316358a18c49524e62268a41852082902),(20,p 0x279e13dcd3e7316358a18c49524e62268a41852082902),(59,p 0x13cf09ee69d358b1ac51524e61e68a41852082902),(20,p 0x13c6f9ee69d358b18c51520e61e68a41852082902),(198,p 0x13c2f9ce69d358b18c51320e61a58841842082102),(19,p 0x13c2f9ce69b358b18c51320e61a58841842082102)] ?_
  decide +kernel

theorem step14496 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,15,16,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce7384a521ce7162108)] ?_
  decide +kernel

theorem step14497 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,15,0,8,16,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78c6304a521ce7162108)] ?_
  decide +kernel

theorem step14498 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,15,0,8,0,16,0,13,5,2] [] Required := by
  refine priced 10004 [(265,p 0x4e9c1e9d373509ec58f628d9a94172ce62688e41872083902),(500,p 0x4e9c1e850734f9cc58d628c96941524e62268c41852082902),(29,p 0x4e841e7cf734e9ac58c628b94941320e61a58841842082102),(59,p 0x27420f3e7b9a6cd62ca94941120e61a48841842082102),(29,p 0x46103e739a6cc62ca9294111ce61648841842082102)] ?_
  decide +kernel

theorem step14499 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,15,0,8,0,0,16,13,5,2] [] Required := by
  refine priced 16 [(1,p 0x278d0734f9cc58e628c96941524e62268c41862083102),(1,p 0x10be739a6cc62ca94941120e61a48841842082102),(2,p 0x3e739c318c12948739c294a)] ?_
  decide +kernel

theorem step10845 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step14491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14492⟩, step14493⟩, True.intro⟩, step14494⟩, True.intro⟩, step14495⟩, True.intro⟩, True.intro⟩, step14496⟩, True.intro⟩, step14497⟩, step14498⟩, step14499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10846 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,11,0,15,8,0,0,0,13,5,2] [] Required := by
  refine priced 10006 [(132,p 0x9e79d37348b987cf5a8e9a94192ce62a89041882084102),(263,p 0x9e78d07347b9874d5a8c96941524e62268c41862083102),(131,p 0x9e78507347b9874d5a8c96941524e62268c41862083102),(527,p 0x9e17cf73473986cc5a8a94941320e61a58841842082102),(789,p 0x10be739c2d6b12948739c294a)] ?_
  decide +kernel

theorem step10847 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,11,0,0,8,15,0,0,13,5,2] [] Required := by
  refine priced 10002 [(58,p 0x9e74dee26f6a17ce5a8e9a94172ce62a89041872083902),(347,p 0x9e74dee26f6a17ce5a8d9a941728e62688e41872083902),(115,p 0x9e741ee20f69f74e5a8c96941524e62268c41862083102),(289,p 0x9e13dee1ef69d6cc5a8b94941320e61a58841842082102),(58,p 0x4f09ef71d64b5a8a94941120e61a48841842082102),(231,p 0x109ef7992d6b12948739c294a)] ?_
  decide +kernel

theorem step14500 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,0,0,8,0,15,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9d383d3a6e6a17ce5a8d98941728e62688e41872083902),(1,p 0x9d383d3a2e69f7ce5a8d98941728e62678e41862083102),(1,p 0x9d383d09ee69f74d5a8c96941524e62268a41852082902),(1,p 0x9d083cf9ce69d6cc5a8a94941320e61a58841842082102),(1,p 0x10840739c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step14501 : Forces 20 259 17 [1,3,6,16,0,14,0,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce7192d6b12948739c294a)] ?_
  decide +kernel

theorem step14502 : Forces 20 259 17 [1,3,6,0,16,14,0,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 10001 [(267,p 0x4e9c1e9d37350be72d46cc4a0b94730939488e41872083902),(133,p 0x4e9c1e9d1734fbe72d46cc4a0b94730939478e41862083102),(400,p 0x4e9c1e84f734fba6ad464b4a0a92730839468a41852082902)] ?_
  decide +kernel

theorem step17010 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,0,0,8,0,15,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d37350be72d46cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734fbe72d46cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734fba6ad464b4a0524e25262268a41852082902),(1,p 0x27420f3e739a75b316a2a525025271a58841842082102),(1,p 0x842039ce325ad62529162108)] ?_
  decide +kernel

theorem step17011 : Forces 20 259 18 [1,3,6,17,0,14,16,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e738c96b5894a4294a)] ?_
  decide +kernel

theorem step17012 : Forces 20 259 18 [1,3,6,0,17,14,16,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 9998 [(42,p 0x274e0f4e9b9a85f3d6a3a6a50312716930a49489041882084102),(251,p 0x274e0f4e9b9a85f396a3662502d2714930949488e41872083902),(376,p 0x13a707a13dcd3ee9ab5192d2814938949878c41862083102),(1632,p 0x10840739c64b5ac4a52)] ?_
  decide +kernel

theorem step17013 : Forces 20 259 18 [1,3,6,0,0,14,16,12,17,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 28 ?_
  decide +kernel

theorem step17014 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,17,0,8,0,15,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 28 ?_
  decide +kernel

theorem step18117 : Forces 20 259 20 [1,3,6,0,0,14,16,12,0,11,0,17,8,0,15,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f4e8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f427b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step18118 : Forces 20 259 20 [1,3,6,19,0,14,16,12,0,11,0,17,8,0,15,0,13,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step18119 : Forces 20 259 20 [1,3,6,0,19,14,16,12,0,11,0,17,8,0,15,0,13,5,2] [] Required := by
  refine priced 10001 [(265,p 0x13a707a74dcd22e61f3d6a3a6a50312716930a49489041882084102),(52,p 0x13a707a74dcd20e61f396a3662502d2714930949488e41872083902),(424,p 0x9d383d09ee68f730d9ab517292814938949868a41852082902),(529,p 0x42101ce70b5ac4a52)] ?_
  decide +kernel

theorem step18120 : Forces 20 259 20 [1,3,6,0,0,14,16,12,19,11,0,17,8,0,15,0,13,5,2] [] Required := by
  refine collision 5 7 8 10 30 ?_
  decide +kernel

theorem step18121 : Forces 20 259 20 [1,3,6,0,0,14,16,12,0,11,19,17,8,0,15,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 30 ?_
  decide +kernel

theorem step18122 : Forces 20 259 20 [1,3,6,0,0,14,16,12,0,11,0,17,8,19,15,0,13,5,2] [] Required := by
  refine collision 5 8 12 15 42 ?_
  decide +kernel

theorem step18123 : Forces 20 259 20 [1,3,6,0,0,14,16,12,0,11,0,17,8,0,15,19,13,5,2] [] Required := by
  refine priced 9996 [(227,p 0x4e9b9a41cc3e72d46cc4a05a4e29262678e41872083902),(682,p 0x213dcd1ce61b356a2e525029271e58a41852082902),(227,p 0xf9ce68e730c98b51529281a48841842082102),(909,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step17646 : Forces 20 259 19 [1,3,6,0,0,14,16,12,0,11,0,17,8,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step18117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18118⟩, step18119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18120⟩, True.intro⟩, step18121⟩, True.intro⟩, True.intro⟩, step18122⟩, True.intro⟩, step18123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17015 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,0,17,8,0,15,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17646
  decide +kernel

theorem step17016 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,0,0,8,17,15,0,13,5,2] [] Required := by
  refine priced 10007 [(454,p 0x274e0f2707138350be7ad46cd4a05a4e2d262688e41872083902),(79,p 0x274e0f2707138350be72d46cc4a05a4e29262688e41872083902),(177,p 0x4e841e6d92d6a2a525025271a48841842082102),(59,p 0x421036b96b51525281648841842082102)] ?_
  decide +kernel

theorem step17017 : Forces 20 259 18 [1,3,6,0,0,14,16,12,0,11,0,0,8,0,15,17,13,5,2] [] Required := by
  refine collision 5 7 15 17 30 ?_
  decide +kernel

theorem step14503 : Forces 20 259 17 [1,3,6,0,0,14,16,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step17010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17011⟩, step17012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17013⟩, True.intro⟩, step17014⟩, step17015⟩, True.intro⟩, step17016⟩, True.intro⟩, step17017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14504 : Forces 20 259 17 [1,3,6,0,0,14,0,12,16,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 9999 [(152,p 0x4e9c1e9d37351be7ad439691ab4192ce62a89041872083902),(57,p 0x4e9c1e9d37350be72d435691ab41728e62678e41862083102),(229,p 0x4e9c1e8d0734fba6ad4316916b41528e62268c41862083102),(19,p 0x4e9c1e8d0734fba6ad4316916b41528e62268c41852082902),(228,p 0x4e9c1e850734fba6ad4316916b41528e62268c41852082902),(38,p 0x4e9c1e850734fba6ad4316916b41524e62268a41852082902),(181,p 0x27420f3e7b9a75b2d6a16b49320e61a58841842082102)] ?_
  decide +kernel

theorem step14505 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,16,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 10004 [(265,p 0x4e9c1e9d373509ec58f628d9a94172ce62688e41872083902),(500,p 0x4e9c1e850734f9cc58d628c96941524e62268c41852082902),(29,p 0x4e841e7cf734e9ac58c628b94941320e61a58841842082102),(59,p 0x27420f3e7b9a6cd62ca94941120e61a48841842082102),(29,p 0x46103e739a6cc62ca9294111ce61648841842082102)] ?_
  decide +kernel

theorem step14506 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,0,16,8,0,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42101ce70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step14507 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,0,0,8,16,15,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842064b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step14508 : Forces 20 259 17 [1,3,6,0,0,14,0,12,0,11,0,0,8,0,15,16,13,5,2] [] Required := by
  refine priced 9999 [(269,p 0x13a6e6a17ce5a8d9a941728e62688e41872083902),(115,p 0x13a6e69f7ce5a8d9a941728e62688e41862083102),(19,p 0x10a0e69f74d5a8d96941524e62268c41862083102),(39,p 0x109ee69f74d5a8c96941524e62268c41852082902),(38,p 0x109ee69f74d5a8c96941524e62268a41852082902),(39,p 0x109ee69f74d5a8b96941524e62268a41852082902),(19,p 0xf9ee69d74d5a8b96941324e61e68a41852082902),(19,p 0xf9ee69d6cd5a8b94941320e61e68a41852082902),(173,p 0xf9ee69d6cc5a8b94941320e61e58a41842082102),(173,p 0xf9ee69d6cc5a8b94941320e61e58841842082102),(19,p 0x3a739a6cb5aca92940f1ce6162108),(115,p 0x739c6cb5ac4a521ce7162108),(10,p 0x739c64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step10848 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine splitGap ?_ step14500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14501⟩, step14502⟩, True.intro⟩, step14503⟩, True.intro⟩, step14504⟩, True.intro⟩, step14505⟩, step14506⟩, True.intro⟩, step14507⟩, True.intro⟩, step14508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10849 : Forces 20 259 16 [1,3,6,0,0,14,0,12,0,11,0,0,8,0,0,15,13,5,2] [] Required := by
  refine priced 10001 [(217,p 0x4f3a6e6a17ce5a8d9a941728e62678e41872083902),(145,p 0x4f3a2e69f74e5a8d98941728e62678c41862083102),(218,p 0x4f0a0e69f74d5a8c96941524e62268c41862083102),(507,p 0x42f9ce69b64b5a8a92941120e61a48841842082102),(362,p 0xf9ce71b2d6b12948739c294a),(218,p 0x1ce7192d6b12948739c294a),(72,p 0x2d6b12948739c294a)] ?_
  decide +kernel

end Pure20L259
