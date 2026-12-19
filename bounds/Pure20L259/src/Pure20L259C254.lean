import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10850 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,0,8,0,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13cf3a6e6a17ce5a8d98940b49caa688e41872083902),(1,p 0x13cf3a2e69f7ce5a8d98940b49caa678e41862083102),(1,p 0x13cf09ee69f74d5a8c96940a49c9a268a41852082902),(1,p 0x13c2f9ce69d6cc5a8a94940949c89a58841842082102),(1,p 0x217ce738c96b5894a46962108)] ?_
  decide +kernel

theorem step10851 : Forces 20 259 16 [1,3,6,15,0,0,14,12,0,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f39ce325ad625291a294a)] ?_
  decide +kernel

theorem step10852 : Forces 20 259 16 [1,3,6,0,15,0,14,12,0,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 4998 [(48,p 0x9e79d37350be72d46cc4a05a4e54931488e41872083902),(193,p 0x9e7850734fba6ad464b4a0524e4c831468c41862083102),(161,p 0x9e784f734fba6ad464b4a0524e4c831468a41852082902),(32,p 0x9e784f734eb66ad45ca4a0524e44831468a41852082902),(16,p 0x9e37cf734eb662d45ca4a04a4e44731458a41852082902),(418,p 0x85f74e734c96b5894a4318c)] ?_
  decide +kernel

theorem step14509 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,0,8,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d37350be72d46cc4a05a4e29262688e41872083902),(1,p 0x9e79d1734fbe72d46cc4a05a4e29262678e41862083102),(1,p 0x9e784f734fba6ad464b4a0524e25262268a41852082902),(1,p 0x4f0be739a75b316a2a525025271a58841842082102),(1,p 0x85f39ce325ad62529162108)] ?_
  decide +kernel

theorem step14510 : Forces 20 259 17 [1,3,6,16,0,15,14,12,0,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step14511 : Forces 20 259 17 [1,3,6,0,16,15,14,12,0,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 9995 [(222,p 0x4f3ce9b9a85f396a366a50312716930a49489041882084102),(222,p 0x4f3ce9b9a85f396a3662502d2714930949488e41872083902),(89,p 0x279e13dcd3ad9ab5172d2814938949868c41852082902),(178,p 0x13c2f9ce69d6cc5a8a94940949c58841842082102),(756,p 0x10be739c64b5ac4a52)] ?_
  decide +kernel

theorem step14512 : Forces 20 259 17 [1,3,6,0,0,15,14,12,16,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10003 [(277,p 0x4f3ce9b9a85f396a1cb48d5a062ce2d662a89041882084102),(104,p 0x13cf09ee69f74d5a862d22d682268c41852082902),(138,p 0x13cf09ee69f74d5a862d22d682268a41852082902),(104,p 0x13cf09ee69d6cd5a85ad22d682268a41852082902),(311,p 0x4f0be7b9a7592d6a1a48841842082102),(69,p 0x46fba739a6cb5ac294a),(485,p 0x85f39ce325ad6)] ?_
  decide +kernel

theorem step17018 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,16,0,8,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a84f62c73146cc4a05a4e29262688e41872083902),(1,p 0x4f3ce8b9a7cf62c73146cc4a05a4e29262678e41862083102),(1,p 0x4f3c27b9a7ce62c6b1464b4a0524e25262268a41852082902),(1,p 0x2785f39cd3a6b16318a2a525025271a58841842082102),(1,p 0x217ce73863182529162108)] ?_
  decide +kernel

theorem step17019 : Forces 20 259 18 [1,3,6,17,0,15,14,12,0,11,16,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step17020 : Forces 20 259 18 [1,3,6,0,17,15,14,12,0,11,16,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(286,p 0x279e74dcd427b163d8a3a6a50312716930a49489041882084102),(95,p 0x13cf09ee69f398b1ac5192d2814938949868a41852082902),(381,p 0x9e784f734e9cc58d628b96940a49c68a41852082902),(286,p 0x42f9ce70c6304a52),(285,p 0x217ce7386318),(286,p 0x10840739c)] ?_
  decide +kernel

theorem step17021 : Forces 20 259 18 [1,3,6,0,0,15,14,12,17,11,16,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step17022 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,16,17,8,0,0,0,13,5,2] [] Required := by
  refine collision 5 8 10 13 41 ?_
  decide +kernel

theorem step17023 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,16,0,8,17,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc63182529162108)] ?_
  decide +kernel

theorem step17024 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,16,0,8,0,17,0,13,5,2] [] Required := by
  refine priced 10005 [(286,p 0x274e0f4e9b9a84f62c7b146cd4a05a4e2d262688e41872083902),(500,p 0x274e0f427b9a7ce62c6b145cb4a0524e25262268a41852082902),(71,p 0x13a1079f3dcd3a6b16318a2e525025271a58841842082102),(72,p 0x4a841e7ce734d98c59525281a48841842082102)] ?_
  decide +kernel

theorem step17025 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,16,0,8,0,0,17,13,5,2] [] Required := by
  refine priced 10001 [(263,p 0x13ce9b9a84f62c73146cc4a05a4e29262688e41872083902),(395,p 0x13c2839a74e62c6b145cb4a0524e25262268a41852082902),(395,p 0x85f39cd3a6b16318a2a525025271a58841842082102),(526,p 0x1f39ce18c6094a4294a)] ?_
  decide +kernel

theorem step14513 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,16,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17019⟩, step17020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17021⟩, True.intro⟩, True.intro⟩, step17022⟩, True.intro⟩, step17023⟩, step17024⟩, step17025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14514 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,16,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce7385ad62529162108)] ?_
  decide +kernel

theorem step14515 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,0,8,16,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def325ad62529162108)] ?_
  decide +kernel

theorem step17026 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,0,8,0,16,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d37350be72d46cc4a05a4e29262688e41872083902),(1,p 0x4e9c1e9d1734fbe72d46cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e84f734fba6ad464b4a0524e25262268a41852082902),(1,p 0x27420f3e739a75b316a2a525025271a58841842082102),(1,p 0x842039ce325ad62529162108)] ?_
  decide +kernel

theorem step17027 : Forces 20 259 18 [1,3,6,17,0,15,14,12,0,11,0,0,8,0,16,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 26 ?_
  decide +kernel

theorem step17028 : Forces 20 259 18 [1,3,6,0,17,15,14,12,0,11,0,0,8,0,16,0,13,5,2] [] Required := by
  refine priced 9998 [(42,p 0x274e0f4e9b9a85f3d6a3a6a50312716930a49489041882084102),(251,p 0x274e0f4e9b9a85f396a3662502d2714930949488e41872083902),(376,p 0x13a707a13dcd3ee9ab5192d2814938949878c41862083102),(1632,p 0x10840739c64b5ac4a52)] ?_
  decide +kernel

theorem step17029 : Forces 20 259 18 [1,3,6,0,0,15,14,12,17,11,0,0,8,0,16,0,13,5,2] [] Required := by
  refine collision 5 7 7 9 29 ?_
  decide +kernel

theorem step17030 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,17,0,8,0,16,0,13,5,2] [] Required := by
  refine priced 10005 [(286,p 0x274e0f4e9b9a84f62c7b146cd4a05a4e2d262688e41872083902),(500,p 0x274e0f427b9a7ce62c6b145cb4a0524e25262268a41852082902),(71,p 0x13a1079f3dcd3a6b16318a2e525025271a58841842082102),(72,p 0x4a841e7ce734d98c59525281a48841842082102)] ?_
  decide +kernel

theorem step17031 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,17,8,0,16,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step17032 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,0,8,17,16,0,13,5,2] [] Required := by
  refine collision 5 8 12 15 41 ?_
  decide +kernel

theorem step17033 : Forces 20 259 18 [1,3,6,0,0,15,14,12,0,11,0,0,8,0,16,17,13,5,2] [] Required := by
  refine priced 9998 [(269,p 0x9d37350be72d46cd4a05a4e29262688e41872083902),(115,p 0x9d3734fbe72d46cd4a05a4e29262688e41862083102),(19,p 0x850734fba6ad46cb4a0524e25262268c41862083102),(39,p 0x84f734fba6ad464b4a0524e25262268c41852082902),(38,p 0x84f734fba6ad464b4a0524e25262268a41852082902),(39,p 0x84f734fba6ad45cb4a0524e25262268a41852082902),(19,p 0x7cf734eba6ad45cb4a04a4e25261e68a41852082902),(19,p 0x3e7b9a75b356a2e525025271e68a41852082902),(173,p 0x3e7b9a75b316a2e525025271e58a41842082102),(173,p 0x3e7b9a75b316a2e525025271e58841842082102),(19,p 0x74e734d96b5952528162108),(115,p 0x39ce365ad62529162108),(10,p 0x39ce325ad62529162108)] ?_
  decide +kernel

theorem step14516 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,0,8,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step17026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17027⟩, step17028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17029⟩, True.intro⟩, step17030⟩, step17031⟩, True.intro⟩, step17032⟩, True.intro⟩, step17033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14517 : Forces 20 259 17 [1,3,6,0,0,15,14,12,0,11,0,0,8,0,0,16,13,5,2] [] Required := by
  refine collision 5 7 15 17 29 ?_
  decide +kernel

theorem step10853 : Forces 20 259 16 [1,3,6,0,0,15,14,12,0,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step14509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14510⟩, step14511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14512⟩, True.intro⟩, step14513⟩, step14514⟩, True.intro⟩, step14515⟩, step14516⟩, step14517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10854 : Forces 20 259 16 [1,3,6,0,0,0,14,12,15,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step10855 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,15,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step10856 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,15,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f39ce16b5894a46962108)] ?_
  decide +kernel

theorem step10857 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,0,8,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcc96b5894a46962108)] ?_
  decide +kernel

theorem step10858 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 9997 [(144,p 0x9d383d3a6e6a37cf5a8e9a940c49cbaa89041882084102),(48,p 0x9d383d3a6e6a17cf5a8d9a940b49cba688e41872083902),(433,p 0x9d383d0a0e69f74d5a8b96940a49c9a268a41852082902),(192,p 0x9d383d09ee69f74d5a8b96940a49c9a268a41852082902),(48,p 0x9d083cf9ee69d6cc5a8b94940949c89a58841842082102),(48,p 0x9d083cf9ee69d6cc5a8a94940949c89a58841842082102),(49,p 0x84207ce734dae5ad45494a079648841842082102)] ?_
  decide +kernel

theorem step10859 : Forces 20 259 16 [1,3,6,0,0,0,14,12,0,11,0,0,8,0,0,15,13,5,2] [] Required := by
  refine priced 99 [(1,p 0x4f3a6e6a17ce5a8d98940b49caa688e41872083902),(1,p 0x4f0a0e69d74d5a8b94940a49c9a258a41852082902),(6,p 0x4f0a0e69d6cd5a8b94940a49c9a258a41852082902),(1,p 0x4f0a0e69d6cd5a8b94940a49c89e58a41852082902),(3,p 0x1f74e734db25ad45494a079a48841842082102),(6,p 0x7dd39cd36b96b5094a47962108),(6,p 0x39ce325ad625291a294a)] ?_
  decide +kernel

theorem step7486 : Forces 20 259 15 [1,3,6,0,0,0,14,12,0,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step10850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10851⟩, step10852⟩, step10853⟩, True.intro⟩, True.intro⟩, step10854⟩, True.intro⟩, step10855⟩, step10856⟩, True.intro⟩, step10857⟩, step10858⟩, step10859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7487 : Forces 20 259 15 [1,3,6,0,0,0,0,12,14,11,0,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(31,p 0x13cf3a6e6a17ce5a872d2356832baa89041872083902),(214,p 0x13cf3a6e6a17ce5a86ad235682eba688e41872083902),(15,p 0x13cf0a0e69f74d5a862d22d682a9a668c41862083102),(413,p 0x13cf0a0e69f74d5a862d22d682a9a268c41852082902),(20,p 0x9e17cf734eb65ad42d692689e58a41852082902),(56,p 0x9e17cf734eb65ad42d692689e58841842082102),(77,p 0x9e17cf734eb65ad42d692689a58841842082102),(91,p 0x4f0be7b9a75b2d6a2689a58841842082102),(31,p 0x10bee9ce69b316b1e6962108),(122,p 0x10bee9ce69b2d6b1e6962108),(61,p 0x42f9ce7192d6b1e6962108),(123,p 0x10be739c64b5ac79a294a)] ?_
  decide +kernel

theorem step10860 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,11,14,0,8,0,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13cf3a6e6a13d8b1cc51b31282eaa688e41872083902),(1,p 0x13cf3a2e69f3d8b1cc51b31282eaa678e41862083102),(1,p 0x13cf09ee69f398b1ac5192d282a9a268a41852082902),(1,p 0x13c2f9ce69d358b18c51529282689a58841842082102),(1,p 0x217ce738631825291e6962108)] ?_
  decide +kernel

theorem step10861 : Forces 20 259 16 [1,3,6,15,0,0,0,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step10862 : Forces 20 259 16 [1,3,6,0,15,0,0,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10007 [(123,p 0x9e79d373509ec58f628e9a94195ca31489041882084102),(214,p 0x9e78d0734f9cc58e628c9694154c831468c41862083102),(154,p 0x9e7850734f9cc58d628c9694154c831468a41852082902),(153,p 0x9e784f734f9cc58d628b9694154c831468a41852082902),(92,p 0x9e784f734e9cc58d628b9694154c831468a41852082902),(154,p 0x9e784f734e9cc58d628b96941544831468a41852082902),(429,p 0x85f74e734631825291e318c)] ?_
  decide +kernel

theorem step14518 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,11,14,0,8,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373509ec58e628d98941728e62688e41872083902),(1,p 0x9e79d1734f9ec58e628d98941728e62678e41862083102),(1,p 0x9e784f734f9cc58d628c96941524e62268a41852082902),(1,p 0x9e17ce734e9ac58c628a94941320e61a58841842082102),(1,p 0x42f9ce70c6304a521ce7162108)] ?_
  decide +kernel

theorem step14519 : Forces 20 259 17 [1,3,6,16,0,15,0,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step14520 : Forces 20 259 17 [1,3,6,0,16,15,0,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(308,p 0x4f3ce9b9a84f62c73146cd4a0b94730939488e41872083902),(49,p 0x4f3ce8b9a7cf62c73146cc4a0b94730939478e41862083102),(113,p 0x4f3c2839a7ce62c731464b4a0a92730839468c41862083102),(32,p 0x4f3c27b9a7ce62c6b1464b4a0a92730839468c41862083102),(227,p 0x4f3c27b9a7ce62c6b1464b4a0a92730839468a41852082902),(33,p 0x4f3c27b9a74d62c6b145cb4a0a92730839468a41852082902),(324,p 0x842039ce18c6094a439ce)] ?_
  decide +kernel

theorem step17034 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,11,14,0,8,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a84f62c73146cc4a05a4e29262688e41872083902),(1,p 0x4f3ce8b9a7cf62c73146cc4a05a4e29262678e41862083102),(1,p 0x4f3c27b9a7ce62c6b1464b4a0524e25262268a41852082902),(1,p 0x2785f39cd3a6b16318a2a525025271a58841842082102),(1,p 0x217ce73863182529162108)] ?_
  decide +kernel

theorem step17035 : Forces 20 259 18 [1,3,6,17,0,15,16,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f39ce18c6094a4294a)] ?_
  decide +kernel

theorem step17036 : Forces 20 259 18 [1,3,6,0,17,15,16,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10004 [(286,p 0x279e74dcd427b163d8a3a6a50312716930a49489041882084102),(95,p 0x13cf09ee69f398b1ac5192d2814938949868a41852082902),(381,p 0x9e784f734e9cc58d628b96940a49c68a41852082902),(286,p 0x42f9ce70c6304a52),(285,p 0x217ce7386318),(286,p 0x10840739c)] ?_
  decide +kernel

theorem step17037 : Forces 20 259 18 [1,3,6,0,0,15,16,12,17,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 28 ?_
  decide +kernel

theorem step17038 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,11,14,17,8,0,0,0,13,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step17039 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,11,14,0,8,17,0,0,13,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step17040 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,11,14,0,8,0,17,0,13,5,2] [] Required := by
  refine priced 10003 [(279,p 0x274e0f4e9b9a84f62c7b146cd4a05a4e2d262688e41872083902),(453,p 0x274e0f42839a7ce62c6b1464b4a0524e25262268c41852082902),(35,p 0x13a3079f3dcd3a6b16318a2e525025271a58a41842082102),(34,p 0x13a1079f3dcd3a6b16318a2e525025271a58a41842082102),(35,p 0x13a1079f3dcd3a6b16318a2e525025271a58841842082102),(35,p 0x4e841e7ce734d98c59525281a48841842082102)] ?_
  decide +kernel

theorem step17041 : Forces 20 259 18 [1,3,6,0,0,15,16,12,0,11,14,0,8,0,0,17,13,5,2] [] Required := by
  refine priced 10004 [(45,p 0x13ce9b9a84f62c73146cc4a05a4e29262688e41872083902),(134,p 0x13ce9b9a7ce62c73146cb4a05a4e29262278c41862083102),(535,p 0x9e13dcd3a7316358a2e5a5029272268a41852082902),(670,p 0x217ce734d9ac59525281a48841842082102),(759,p 0x1f39ce18c6094a4294a),(536,p 0x1ce7094a4294a)] ?_
  decide +kernel

theorem step14521 : Forces 20 259 17 [1,3,6,0,0,15,16,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step17034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17035⟩, step17036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17037⟩, True.intro⟩, True.intro⟩, step17038⟩, True.intro⟩, step17039⟩, step17040⟩, step17041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14522 : Forces 20 259 17 [1,3,6,0,0,15,0,12,16,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 10001 [(99,p 0x4f3ce9b9a84f62c731435891ac4172ce62688e41872083902),(415,p 0x4f3ce8b9a7cf62c7314358918c41728e62678e41862083102),(59,p 0x279e141cd3e7316358a18c49524e62268a41852082902),(20,p 0x279e13dcd3e7316358a18c49524e62268a41852082902),(59,p 0x13cf09ee69d358b1ac51524e61e68a41852082902),(20,p 0x13c6f9ee69d358b18c51520e61e68a41852082902),(198,p 0x13c2f9ce69d358b18c51320e61a58841842082102),(19,p 0x13c2f9ce69b358b18c51320e61a58841842082102)] ?_
  decide +kernel

theorem step14523 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,11,14,16,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce7384a521ce7162108)] ?_
  decide +kernel

theorem step14524 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,11,14,0,8,16,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78c6304a521ce7162108)] ?_
  decide +kernel

theorem step14525 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,11,14,0,8,0,16,0,13,5,2] [] Required := by
  refine priced 10004 [(265,p 0x4e9c1e9d373509ec58f628d9a94172ce62688e41872083902),(500,p 0x4e9c1e850734f9cc58d628c96941524e62268c41852082902),(29,p 0x4e841e7cf734e9ac58c628b94941320e61a58841842082102),(59,p 0x27420f3e7b9a6cd62ca94941120e61a48841842082102),(29,p 0x46103e739a6cc62ca9294111ce61648841842082102)] ?_
  decide +kernel

theorem step14526 : Forces 20 259 17 [1,3,6,0,0,15,0,12,0,11,14,0,8,0,0,16,13,5,2] [] Required := by
  refine priced 16 [(1,p 0x278d0734f9cc58e628c96941524e62268c41862083102),(1,p 0x10be739a6cc62ca94941120e61a48841842082102),(2,p 0x3e739c318c12948739c294a)] ?_
  decide +kernel

theorem step10863 : Forces 20 259 16 [1,3,6,0,0,15,0,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step14518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14519⟩, step14520⟩, True.intro⟩, step14521⟩, True.intro⟩, step14522⟩, True.intro⟩, True.intro⟩, step14523⟩, True.intro⟩, step14524⟩, step14525⟩, step14526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10864 : Forces 20 259 16 [1,3,6,0,0,0,15,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 33 [(1,p 0x9e79d373509ec58f628d9a940b49cba688e41872083902),(1,p 0x9e784f734e9cc58d628b96940a49c9a268a41852082902),(1,p 0x9e37cf734e9ac58d628b94940949c89e58a41842082102),(1,p 0x217dd39cd18c6094a46962108)] ?_
  decide +kernel

theorem step10865 : Forces 20 259 16 [1,3,6,0,0,0,0,12,15,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c318c1e6962108)] ?_
  decide +kernel

theorem step10866 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,11,14,15,8,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c25291e6962108)] ?_
  decide +kernel

theorem step10867 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,11,14,0,8,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc631825291e6962108)] ?_
  decide +kernel

theorem step10868 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,11,14,0,8,0,15,0,13,5,2] [] Required := by
  refine priced 9999 [(123,p 0x9d383d3a6e6a13d8b1ec51b35282eba688e41872083902),(21,p 0x9d383d3a6e6a13d8b1cc51b35282eba688e41872083902),(123,p 0x9d383d3a6e6a13d8b1cc51b35282eaa688e41872083902),(83,p 0x9d383d3a2e69f3d8b1cc51b31282eaa278c41862083102),(41,p 0x9d383d0a0e69f398b1ac5192d282a9a268c41862083102),(144,p 0x9d383d09ee69f398b1ac5192d282a9a268a41852082902),(21,p 0x9d383d09ee69f398b1ac5172d282a9a268a41852082902),(246,p 0x9d383d09ee69f398b1ac5172d282a99e68a41852082902),(21,p 0x9d383d09ee69f398b1ac5172d282a89e68a41852082902),(350,p 0x1e318c)] ?_
  decide +kernel

theorem step10869 : Forces 20 259 16 [1,3,6,0,0,0,0,12,0,11,14,0,8,0,0,15,13,5,2] [] Required := by
  refine priced 10000 [(476,p 0x4f0a0e69d398b1ac5172d282a8a268a41852082902),(476,p 0x4f09ee69d398b1ac5172d282689e58a41852082902),(477,p 0x217ce734d9ac59525282289a48841842082102),(476,p 0x1f39ce18c6094a479a294a),(952,p 0x1ce7094a479a294a)] ?_
  decide +kernel

theorem step7488 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,14,0,8,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step10860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10861⟩, step10862⟩, step10863⟩, step10864⟩, True.intro⟩, step10865⟩, True.intro⟩, True.intro⟩, step10866⟩, True.intro⟩, step10867⟩, step10868⟩, step10869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7489 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,0,14,8,0,0,0,13,5,2] [] Required := by
  refine priced 9998 [(143,p 0x13cf3a6e693730f9eb51d352832baa89041882084102),(18,p 0x13cf3a6e690730f9eb51d352832baa89041882084102),(269,p 0x13cf1a0e68f730e9ab5192d282a9a268c41862083102),(215,p 0x13cf09ee68f730e9ab5192d282a9a268a41852082902),(323,p 0x13c2f9ee68e730d98b51529282689a58841842082102),(322,p 0x85f39ce16b5894a479a294a)] ?_
  decide +kernel

theorem step7490 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,0,0,8,14,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def325ad625291e6962108)] ?_
  decide +kernel

theorem step7491 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,0,0,8,0,14,0,13,5,2] [] Required := by
  refine priced 10000 [(97,p 0x13a707a74dcd42f9eb51b35282eba688e41872083902),(194,p 0x13a707a74dcd42f9eb51b35282eaa688e41872083902),(194,p 0x13a707a141cd3ee9ab5192d282a9a268c41852082902),(195,p 0x13a707a13dcd3ed9ab5172d282a9a268a41852082902),(97,p 0x13a707a13dcd3ed9ab5172d282a99e68a41852082902),(97,p 0x13a1079f3dcd3ad98b51529282689a58841842082102),(194,p 0x39ce325ad625291e318c)] ?_
  decide +kernel

theorem step7492 : Forces 20 259 15 [1,3,6,0,0,0,0,12,0,11,0,0,8,0,0,14,13,5,2] [] Required := by
  refine priced 9994 [(56,p 0x9e74dcd42f9cb51d35282ebaa88e41872083902),(57,p 0x9e74dcd42f9cb51d35282eaa688e41872083902),(169,p 0x9e74dcd42f9cb51b35282eaa688e41872083902),(170,p 0x9e141cd3ee9ab5192d282a9a268c41852082902),(282,p 0x9e141cd3ae9ab5172d282a9a268a41852082902),(57,p 0x85f39cd3ad98b51529282289a58841842082102),(169,p 0x85f39cd3ad96b51529282289a48841842082102),(113,p 0xe738d96b5894a479a294a)] ?_
  decide +kernel

theorem step3129 : Forces 20 259 13 [1,3,6,0,0,0,0,0,12,11,0,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(161,p 0x9e79e74dcd42f9cb50e5a4daeaaa78e41872083902),(162,p 0x9e79e74dcd42f9cb50e5a4daeaa678e41872083902),(161,p 0x9e79e341cd3ee9ab50d5a4baaaa268c41862083102),(161,p 0x9e79e13dcd3ad9ab50c5a4baa99e68a41852082902),(161,p 0x9e78df3dcd3ad98b50b5a4aaa89e58a41842082102),(162,p 0x4f0bee9ce69b2d6b2689e5922106),(161,p 0x4f0be739c64b5ac89e6962108)] ?_
  decide +kernel

end Pure20L259
