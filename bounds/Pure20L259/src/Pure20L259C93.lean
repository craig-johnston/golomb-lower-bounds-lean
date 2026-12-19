import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9000 : Forces 20 259 16 [1,3,6,0,0,0,0,11,0,8,0,14,12,0,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13cf3a6e690730f9cb51b31282eaa688e41872083902),(1,p 0x13cf3a2e68f730f9cb51b31282eaa678e41862083102),(1,p 0x13cf09ee68f730e9ab5192d282a9a268a41852082902),(1,p 0x13c2f9ce68e730d98b51529282689a58841842082102),(1,p 0x217ce7385ad625291e6962108)] ?_
  decide +kernel

theorem step9001 : Forces 20 259 16 [1,3,6,15,0,0,0,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f39ce16b5894a479a294a)] ?_
  decide +kernel

theorem step9002 : Forces 20 259 16 [1,3,6,0,15,0,0,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 9993 [(145,p 0x9e79d37349b987cf5a8e9a94195ca31489041882084102),(291,p 0x9e78d07347b9874e5a8c9694154c831468c41862083102),(364,p 0x9e784f7347b9874d5a8c9694154c831468a41852082902),(36,p 0x9e784f7347b986cd5a8b94941544831468a41852082902),(291,p 0x10840739c25291e318c)] ?_
  decide +kernel

theorem step12412 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,8,0,14,12,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373483987ce5a8d98941728e62688e41872083902),(1,p 0x9e79d17347b987ce5a8d98941728e62678e41862083102),(1,p 0x9e784f7347b9874d5a8c96941524e62268a41852082902),(1,p 0x9e17ce73473986cc5a8a94941320e61a58841842082102),(1,p 0x42f9ce70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step12413 : Forces 20 259 17 [1,3,6,16,0,15,0,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 11 13 26 ?_
  decide +kernel

theorem step12414 : Forces 20 259 17 [1,3,6,0,16,15,0,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 10001 [(93,p 0x4f3ce9b9a45cc3e7ad474d4a0c96730a39489041882084102),(185,p 0x4f3c6839a3dcc3a72d464b4a0a94730839468c41862083102),(185,p 0x4f3c6839a3dcc3a6ad464b4a0a94730839468c41862083102),(185,p 0x4f3c6839a3dcc3a6ad464b4a0a92730839468c41862083102),(185,p 0x4f1be7b9a39cc366ad45ca4a0990730739458a41852082902),(1111,p 0x85f39ce16b5894a439ce)] ?_
  decide +kernel

theorem step15522 : Forces 20 259 18 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3ce8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3c27b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x2785f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x217ce7385ad62529162108)] ?_
  decide +kernel

theorem step15523 : Forces 20 259 18 [1,3,6,17,0,15,16,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step15524 : Forces 20 259 18 [1,3,6,0,17,15,16,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 147 [(5,p 0x279e74dcd22e61f3d6a3a6a50312716930a49489041882084102),(4,p 0x9e784f73473986cd5a8b94940a49c58a41852082902),(3,p 0x9e17ce73473986cc5a8a94940949c58841842082102),(1,p 0x42f9ce70b5ac5252),(2,p 0x42f9ce70b5ac4a52),(1,p 0x217ce7385ad6),(2,p 0x10be739c)] ?_
  decide +kernel

theorem step15525 : Forces 20 259 18 [1,3,6,0,0,15,16,11,17,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c2d6b162108)] ?_
  decide +kernel

theorem step15526 : Forces 20 259 18 [1,3,6,0,0,15,16,11,0,8,17,14,12,0,0,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 31 ?_
  decide +kernel

theorem step15527 : Forces 20 259 18 [1,3,6,0,0,15,16,11,0,8,0,14,12,17,0,0,13,5,2] [] Required := by
  refine priced 10003 [(355,p 0x279d37b89bda45ec3e7ad474d4a0624e2d262a89041882084102),(55,p 0x279d37b89bda41ec3e72d46cc4a05a4e29262688e41872083902),(492,p 0x2784f7b8c98b51529281a48841842082102),(109,p 0x213def16b5894a4294a),(109,p 0x84f7bc294a)] ?_
  decide +kernel

theorem step17657 : Forces 20 259 20 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,17,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f4e8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f427b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step17658 : Forces 20 259 20 [1,3,6,19,0,15,16,11,0,8,0,14,12,0,17,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x842039ce16b5894a4294a)] ?_
  decide +kernel

theorem step17659 : Forces 20 259 20 [1,3,6,0,19,15,16,11,0,8,0,14,12,0,17,0,13,5,2] [] Required := by
  refine priced 10004 [(244,p 0x13a707a74dcd22e61f3d6a366a50312716930a49489041882084102),(244,p 0x9d383d1a0e68f730e9ab5192d2814938a49868c41862083102),(244,p 0x9d383d09ee68f730e9ab5192d2814938949868a41852082902),(244,p 0x42101ce70b5ac4a52),(244,p 0x21080e7385ad6),(243,p 0x10840739c)] ?_
  decide +kernel

theorem step17660 : Forces 20 259 20 [1,3,6,0,0,15,16,11,19,8,0,14,12,0,17,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step17661 : Forces 20 259 20 [1,3,6,0,0,15,16,11,0,8,19,14,12,0,17,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step17662 : Forces 20 259 20 [1,3,6,0,0,15,16,11,0,8,0,14,12,19,17,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 31 ?_
  decide +kernel

theorem step17663 : Forces 20 259 20 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,17,19,13,5,2] [] Required := by
  refine priced 9996 [(227,p 0x4e9b9a41cc3e72d46cc4a05a4e29262678e41872083902),(682,p 0x213dcd1ce61b356a2e525029271e58a41852082902),(227,p 0xf9ce68e730c98b51529281a48841842082102),(909,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step17385 : Forces 20 259 19 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,17,0,13,5,2] [] Required := by
  refine splitGap ?_ step17657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17658⟩, step17659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17660⟩, True.intro⟩, step17661⟩, True.intro⟩, True.intro⟩, step17662⟩, True.intro⟩, step17663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15528 : Forces 20 259 18 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,17,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17385
  decide +kernel

theorem step15529 : Forces 20 259 18 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,0,17,13,5,2] [] Required := by
  refine priced 5 [(1,p 0x8df39cd1ce61b316a2a525025271e58841842082102),(1,p 0x7ce738294a)] ?_
  decide +kernel

theorem step12415 : Forces 20 259 17 [1,3,6,0,0,15,16,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step15522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15523⟩, step15524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15525⟩, True.intro⟩, step15526⟩, True.intro⟩, True.intro⟩, step15527⟩, step15528⟩, step15529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12416 : Forces 20 259 17 [1,3,6,0,0,15,0,11,16,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce7385ad61ce7162108)] ?_
  decide +kernel

theorem step12417 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,8,16,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 10000 [(163,p 0x4f3ce9b9a45cc20e58f728e9a94192ce62a89041882084102),(295,p 0x279e141cd1ee60e72cc96941524e62268c41862083102),(196,p 0x279e13dcd1ee60e72cc96941524e62268a41852082902),(359,p 0x13c2f9ee68e730a94941120e61a48841842082102),(392,p 0x85f39ce12948739c294a)] ?_
  decide +kernel

theorem step12418 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,8,0,14,12,16,0,0,13,5,2] [] Required := by
  refine priced 10004 [(130,p 0x4f3a6f7137b48bd87cf5a8e9a94192ce62a89041882084102),(44,p 0x4f3a6f7137b48bd87cf5a8e9a94192ce62a89041872083902),(435,p 0x4f3a2f7107b47bd874e5a8c96941528e62268c41862083102),(348,p 0x2784f7b87bda64c5a8a94941120e61a48841842082102),(347,p 0x427bde2d6b12948739c294a)] ?_
  decide +kernel

theorem step15530 : Forces 20 259 18 [1,3,6,0,0,15,0,11,0,8,0,14,12,0,16,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373483987ce5a8d98941728e62688e41872083902),(1,p 0x4e9c1e9d17347b987ce5a8d98941728e62678e41862083102),(1,p 0x4e9c1e84f7347b9874d5a8c96941524e62268a41852082902),(1,p 0x4e841e7ce73473986cc5a8a94941320e61a58841842082102),(1,p 0x42101ce70b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step15531 : Forces 20 259 18 [1,3,6,17,0,15,0,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step15532 : Forces 20 259 18 [1,3,6,0,17,15,0,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine priced 10006 [(204,p 0x274e0f4e9b9a45cc3e7ad46cd4a0c96730a39489041872083902),(76,p 0x274e0f4a839a3dcc3a72d464b4a0a94730839478c41862083102),(178,p 0x274e0f4a839a3dcc3a72d464b4a0a92730839468c41862083102),(76,p 0x274e0f427b9a3dcc3a6ad464b4a0a92730839468c41862083102),(178,p 0x274e0f427b9a3dcc3a6ad464b4a0a92730839468a41852082902),(77,p 0x274e0f427b9a3dcc366ad464b4a0a92730839468a41852082902),(102,p 0x842039ce16b5894a439ce),(101,p 0x42101ce7094a439ce),(102,p 0x21080e73839ce)] ?_
  decide +kernel

theorem step17664 : Forces 20 259 20 [1,3,6,0,0,15,17,11,0,8,0,14,12,0,16,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f4e8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f427b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step17665 : Forces 20 259 20 [1,3,6,19,0,15,17,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine collision 1 4 6 8 28 ?_
  decide +kernel

theorem step17666 : Forces 20 259 20 [1,3,6,0,19,15,17,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine priced 10004 [(244,p 0x13a707a74dcd22e61f3d6a366a50312716930a49489041882084102),(244,p 0x9d383d1a0e68f730e9ab5192d2814938a49868c41862083102),(244,p 0x9d383d09ee68f730e9ab5192d2814938949868a41852082902),(244,p 0x42101ce70b5ac4a52),(244,p 0x21080e7385ad6),(243,p 0x10840739c)] ?_
  decide +kernel

theorem step17667 : Forces 20 259 20 [1,3,6,0,0,15,17,11,19,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine priced 99 [(2,p 0x4e9c1e8cf7347b9874d5a862d22d682268a41852082902),(6,p 0x4e9c1e84f7347b9874d5a862d22d682268a41852082902),(2,p 0x274e0f427b9a3dcc366ad431692268a41852082902),(1,p 0x13a1079f39cd1ce6192d6a1a48841842082102),(2,p 0x842039ce162108),(3,p 0x39ce162108),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step17668 : Forces 20 259 20 [1,3,6,0,0,15,17,11,0,8,19,14,12,0,16,0,13,5,2] [] Required := by
  refine priced 10000 [(333,p 0x13a707a541cd1ee60e72c739464b4a0524e25262268c41862083102),(667,p 0x9d383d09ee68f730739664b4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step18199 : Forces 20 259 22 [1,3,6,0,0,15,17,11,0,8,0,14,12,19,16,0,13,5,2] [21] Required := by
  refine priced 46 [(1,p 0x13a707938389c1a420c3e72d46cc4a05a4e29262688e41872083902),(1,p 0x9d383c9c1c460d3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e420e3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079b316a2a525025271a58841842082102),(1,p 0x108405ad62529162108)] ?_
  decide +kernel

theorem step18200 : Forces 20 259 22 [1,3,6,21,0,15,17,11,0,8,0,14,12,19,16,0,13,5,2] [] Required := by
  refine collision 0 4 12 14 31 ?_
  decide +kernel

theorem step18201 : Forces 20 259 22 [1,3,6,0,21,15,17,11,0,8,0,14,12,19,16,0,13,5,2] [] Required := by
  refine priced 9997 [(833,p 0x274e0f230710834e9ab5192d2814938a49868c41862083102),(834,p 0x21080b5ac4a52)] ?_
  decide +kernel

theorem step18202 : Forces 20 259 22 [1,3,6,0,0,15,17,11,21,8,0,14,12,19,16,0,13,5,2] [] Required := by
  refine collision 5 7 7 9 32 ?_
  decide +kernel

theorem step18203 : Forces 20 259 22 [1,3,6,0,0,15,17,11,0,8,21,14,12,19,16,0,13,5,2] [] Required := by
  refine collision 10 12 13 15 35 ?_
  decide +kernel

theorem step18204 : Forces 20 259 22 [1,3,6,0,0,15,17,11,0,8,0,14,12,19,16,21,13,5,2] [] Required := by
  refine priced 10000 [(333,p 0x3a6ad464b4a0524e25262268c41862083102),(667,p 0x3a6ad464b4a0524e25262268a41852082902)] ?_
  decide +kernel

theorem step18146 : Forces 20 259 21 [1,3,6,0,0,15,17,11,0,8,0,14,12,19,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step18199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18200⟩, step18201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18202⟩, True.intro⟩, step18203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17669 : Forces 20 259 20 [1,3,6,0,0,15,17,11,0,8,0,14,12,19,16,0,13,5,2] [] Required := by
  refine advance 16 19 ?_ step18146
  decide +kernel

theorem step17670 : Forces 20 259 20 [1,3,6,0,0,15,17,11,0,8,0,14,12,0,16,19,13,5,2] [] Required := by
  refine collision 5 7 15 17 32 ?_
  decide +kernel

theorem step17386 : Forces 20 259 19 [1,3,6,0,0,15,17,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step17664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17665⟩, step17666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17667⟩, True.intro⟩, step17668⟩, True.intro⟩, True.intro⟩, step17669⟩, True.intro⟩, step17670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15533 : Forces 20 259 18 [1,3,6,0,0,15,17,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17386
  decide +kernel

theorem step15534 : Forces 20 259 18 [1,3,6,0,0,15,0,11,17,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine priced 33 [(2,p 0x274e0f4a839a3dcc3a6ad4356918b41528e62268c41862083102),(1,p 0x274e0f427b9a3dcc366ad4316916b41524e62268a41852082902),(4,p 0xe73839ce)] ?_
  decide +kernel

theorem step15535 : Forces 20 259 18 [1,3,6,0,0,15,0,11,0,8,17,14,12,0,16,0,13,5,2] [] Required := by
  refine priced 10004 [(157,p 0x274e0f4e9b9a45cc20e58f728e9a94192ce62a89041882084102),(201,p 0x274e0f4e839a3dcc1ee58e728d98941728e62278c41862083102),(134,p 0x13a707a341cd1ee60e72cc96941524e62268c41862083102),(224,p 0x13a707a13dcd1ee60e72cc96941524e62268a41852082902),(156,p 0x4e841e7ce734a92941120e61a48841842082102),(135,p 0x21080e73839ce)] ?_
  decide +kernel

theorem step15536 : Forces 20 259 18 [1,3,6,0,0,15,0,11,0,8,0,14,12,17,16,0,13,5,2] [] Required := by
  refine priced 9997 [(208,p 0x13a70793838841a74e5a8d98941528e62268c41862083102),(209,p 0x13a70792838841a74e5a8d98941528e62268c41862083102),(208,p 0x13a70792838841a74e5a8c96941528e62268c41862083102),(208,p 0x13a70791838841a74e5a8c96941528e62268c41862083102),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step15537 : Forces 20 259 18 [1,3,6,0,0,15,0,11,0,8,0,14,12,0,16,17,13,5,2] [] Required := by
  refine priced 9997 [(196,p 0x9d07347b9874d5a8c96941528e62268c41862083102),(196,p 0x9d07347b986cd5a8c96941528e62268c41862083102),(196,p 0x84f7347b986cd5a8c96941524e62268a41852082902),(196,p 0x84f73473986cd5a8b94941520e61e58a41852082902),(196,p 0x84f73473986cd5a8b94941320e61e58841842082102),(196,p 0x84f73473986cc5a8b94941320e61e58841842082102),(589,p 0x39ce16b58739c294a)] ?_
  decide +kernel

theorem step12419 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,8,0,14,12,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step15530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15531⟩, step15532⟩, True.intro⟩, step15533⟩, True.intro⟩, step15534⟩, True.intro⟩, step15535⟩, True.intro⟩, True.intro⟩, step15536⟩, True.intro⟩, step15537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12420 : Forces 20 259 17 [1,3,6,0,0,15,0,11,0,8,0,14,12,0,0,16,13,5,2] [] Required := by
  refine priced 10002 [(283,p 0x279507347b9874e5a8c96941524e62268c41862083102),(94,p 0x2784f734739874d5a8b96941524e62268c41852082902),(283,p 0x2784f734739874d5a8b96941520e62268a41852082902),(95,p 0x2784f73473986cd5a8b94941520e62268a41852082902),(566,p 0x217ce73473986cc5a8a94941120e61a48841842082102),(1132,p 0x1f39ce12948739c294a)] ?_
  decide +kernel

theorem step9003 : Forces 20 259 16 [1,3,6,0,0,15,0,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step12412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12413⟩, step12414⟩, True.intro⟩, step12415⟩, True.intro⟩, step12416⟩, True.intro⟩, step12417⟩, True.intro⟩, True.intro⟩, step12418⟩, step12419⟩, step12420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9004 : Forces 20 259 16 [1,3,6,0,0,0,15,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step9005 : Forces 20 259 16 [1,3,6,0,0,0,0,11,15,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step9006 : Forces 20 259 16 [1,3,6,0,0,0,0,11,0,8,15,14,12,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c25291e6962108)] ?_
  decide +kernel

theorem step12421 : Forces 20 259 17 [1,3,6,0,0,0,0,11,0,8,0,14,12,15,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6907b0f9cb51b31282eaa688e41872083902),(1,p 0x9e74dee22f68f7b0f9cb51b31282eaa678e41862083102),(1,p 0x9e741ee1ef68f7b0e9ab5192d282a9a268a41852082902),(1,p 0x2784f7b8d98b51529282689a58841842082102),(1,p 0x84f7bc5ad625291e6962108)] ?_
  decide +kernel

theorem step12422 : Forces 20 259 17 [1,3,6,16,0,0,0,11,0,8,0,14,12,15,0,0,13,5,2] [] Required := by
  refine collision 0 4 11 13 26 ?_
  decide +kernel

theorem step12423 : Forces 20 259 17 [1,3,6,0,16,0,0,11,0,8,0,14,12,15,0,0,13,5,2] [] Required := by
  refine priced 9996 [(144,p 0x4f3a6f7137b49bd87cf5a8e9a94195ca31489041882084102),(181,p 0x4f3a4f7107b47bd874e5a8c9694154c831468c41862083102),(120,p 0x4f3a0f70f7b47bd874d5a8c9694154c831468c41862083102),(133,p 0x4f3a0f70f7b47bd874d5a8c9694154c831468a41852082902),(180,p 0x278d07b87bda6cc5a8b94941544731458a41852082902),(108,p 0x2784f7b87bda6cc5a8b94941344731458a41852082902),(867,p 0x84f7bc5ad625291e318c)] ?_
  decide +kernel

theorem step12424 : Forces 20 259 17 [1,3,6,0,0,16,0,11,0,8,0,14,12,15,0,0,13,5,2] [] Required := by
  refine priced 10004 [(130,p 0x4f3a6f7137b48bd87cf5a8e9a94192ce62a89041882084102),(44,p 0x4f3a6f7137b48bd87cf5a8e9a94192ce62a89041872083902),(435,p 0x4f3a2f7107b47bd874e5a8c96941528e62268c41862083102),(348,p 0x2784f7b87bda64c5a8a94941120e61a48841842082102),(347,p 0x427bde2d6b12948739c294a)] ?_
  decide +kernel

theorem step12425 : Forces 20 259 17 [1,3,6,0,0,0,16,11,0,8,0,14,12,15,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step12426 : Forces 20 259 17 [1,3,6,0,0,0,0,11,16,8,0,14,12,15,0,0,13,5,2] [] Required := by
  refine collision 7 9 12 14 27 ?_
  decide +kernel

theorem step12427 : Forces 20 259 17 [1,3,6,0,0,0,0,11,0,8,16,14,12,15,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde25291e6962108)] ?_
  decide +kernel

theorem step12428 : Forces 20 259 17 [1,3,6,0,0,0,0,11,0,8,0,14,12,15,16,0,13,5,2] [] Required := by
  refine priced 10002 [(135,p 0x4e9c1e4e0e270693830f9eb51d352832baa89041882084102),(101,p 0x4e9c1e4e0e270691830f9eb51d352832aaa89041872083902),(203,p 0x4e9c1e4e0e230690830f9cb51b31282eaa278c41862083102),(102,p 0x274e0f250710834e9cb5192d282aaa268c41862083102),(135,p 0x13a50790838d9ab51729282a89e58a41852082902),(135,p 0x10840b96b51525282279648841842082102),(67,p 0x94a479a294a)] ?_
  decide +kernel

theorem step12429 : Forces 20 259 17 [1,3,6,0,0,0,0,11,0,8,0,14,12,15,0,16,13,5,2] [] Required := by
  refine priced 4 [(1,p 0x84f7b8c96b51529282279a48841842082102),(1,p 0x1ef78b5ac79a294a)] ?_
  decide +kernel

theorem step9007 : Forces 20 259 16 [1,3,6,0,0,0,0,11,0,8,0,14,12,15,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step12421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12422⟩, step12423⟩, step12424⟩, step12425⟩, True.intro⟩, step12426⟩, True.intro⟩, step12427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12428⟩, step12429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9008 : Forces 20 259 16 [1,3,6,0,0,0,0,11,0,8,0,14,12,0,15,0,13,5,2] [] Required := by
  refine priced 10001 [(72,p 0x9d383d3a6e692730f9eb51d352832baa89041882084102),(289,p 0x9d383d2a0e68f730e9cb5192d282aaa268c41862083102),(25,p 0x9d383d1a0e68f730e9ab5192d282aaa268c41862083102),(433,p 0x9d383d09ee68f730e9ab5192d282a9a268a41852082902),(97,p 0x9d383d09ee68f730d9ab51729282a89e58a41852082902),(24,p 0x9d083cf9ee68e730d98b51529282289a58841842082102),(433,p 0x39ce1e318c),(97,p 0x1e318c)] ?_
  decide +kernel

theorem step9009 : Forces 20 259 16 [1,3,6,0,0,0,0,11,0,8,0,14,12,0,0,15,13,5,2] [] Required := by
  refine priced 10002 [(150,p 0x4f3a0e68f730e9cb5192d282aaa268c41862083102),(109,p 0x4f3a0e68f730e9cb5192d282a9a268c41862083102),(149,p 0x4f2a0e68f730e9ab5192d282a9a268c41852082902),(252,p 0x4f09ee68f730e9ab5192d282a9a268a41852082902),(218,p 0x4f09ee68e730d98b51729282a9a258a41852082902),(278,p 0x42f9ce68e730d98b51529282689a58841842082102),(116,p 0x39ce16b5894a479a294a),(327,p 0x1ce70b5ac79a294a),(115,p 0xe73879a294a)] ?_
  decide +kernel

theorem step6191 : Forces 20 259 15 [1,3,6,0,0,0,0,11,0,8,0,14,12,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step9000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9001⟩, step9002⟩, step9003⟩, step9004⟩, True.intro⟩, step9005⟩, True.intro⟩, step9006⟩, True.intro⟩, True.intro⟩, step9007⟩, step9008⟩, step9009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
