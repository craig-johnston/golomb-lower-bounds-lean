import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9210 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,11,0,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13cf3a6e690730f9cb51b64b41caa688e41872083902),(1,p 0x13cf3a2e68f730f9cb51b64b41caa678e41862083102),(1,p 0x13cf09ee68f730e9ab5195ca41c9a268a41852082902),(1,p 0x13c2f9ce68e730d98b51554941c89a58841842082102),(1,p 0x217ce7385ad64c84206962108)] ?_
  decide +kernel

theorem step9211 : Forces 20 259 16 [1,3,6,15,0,0,12,0,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 11 13 25 ?_
  decide +kernel

theorem step9212 : Forces 20 259 16 [1,3,6,0,15,0,12,0,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 9997 [(370,p 0x9e79d173483987ce5a8db25a0e54931478e41872083902),(124,p 0x9e784f7347b9874d5a8caa520e44831468a41852082902),(123,p 0x9e384f73473986cd5a8baa520e44731458a41852082902),(124,p 0x9e37cf73473986cc5a8baa520e44731458a41852082902),(123,p 0x9e37cf73473986cc5a8baa4a0e44731458a41852082902),(988,p 0x217ce7385ad64c8420318c)] ?_
  decide +kernel

theorem step12628 : Forces 20 259 17 [1,3,6,0,0,15,12,0,0,8,0,14,11,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373483987ce5a8db25a0e29062688e41872083902),(1,p 0x9e79d17347b987ce5a8db25a0e29062678e41862083102),(1,p 0x9e784f7347b9874d5a8cae520e25062268a41852082902),(1,p 0x9e17ce73473986cc5a8aaa4a0e21061a58841842082102),(1,p 0x85f39ce16b5932108162108)] ?_
  decide +kernel

theorem step12629 : Forces 20 259 17 [1,3,6,16,0,15,12,0,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 1 4 11 13 25 ?_
  decide +kernel

theorem step12630 : Forces 20 259 17 [1,3,6,0,16,15,12,0,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 9999 [(139,p 0x4f3ce9b9a41cc3e72d46d92d0714830941488e41872083902),(79,p 0x4f3ce8b9a41cc3a72d46d92d0714830941478e41872083902),(377,p 0x4f3ce839a3dcc3a72d46d92d0714830841478e41872083902),(20,p 0x4f3c27b9a39cc366ad4655290710830841468a41852082902),(40,p 0x9df74e734c98b51544841c48841842082102),(1210,p 0x10be739c2d6b264210)] ?_
  decide +kernel

theorem step15698 : Forces 20 259 18 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3ce8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3c27b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x2785f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x217ce7385ad62529162108)] ?_
  decide +kernel

theorem step15699 : Forces 20 259 18 [1,3,6,17,0,15,12,16,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 5 7 27 ?_
  decide +kernel

theorem step15700 : Forces 20 259 18 [1,3,6,0,17,15,12,16,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 147 [(5,p 0x279e74dcd22e61f3d6a3a6a50312716930a49489041882084102),(4,p 0x9e784f73473986cd5a8b94940a49c58a41852082902),(3,p 0x9e17ce73473986cc5a8a94940949c58841842082102),(1,p 0x42f9ce70b5ac5252),(2,p 0x42f9ce70b5ac4a52),(1,p 0x217ce7385ad6),(2,p 0x10be739c)] ?_
  decide +kernel

theorem step15701 : Forces 20 259 18 [1,3,6,0,0,15,12,16,17,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step15702 : Forces 20 259 18 [1,3,6,0,0,15,12,16,0,8,17,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step15703 : Forces 20 259 18 [1,3,6,0,0,15,12,16,0,8,0,14,11,17,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 28 ?_
  decide +kernel

theorem step17720 : Forces 20 259 20 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,17,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f4e8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f427b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step17721 : Forces 20 259 20 [1,3,6,19,0,15,12,16,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step17722 : Forces 20 259 20 [1,3,6,0,19,15,12,16,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine priced 9998 [(42,p 0x13a707a74dcd20e61f3d6a3a6a50312716930a49489041882084102),(251,p 0x13a707a74dcd20e61f396a3662502d2714930949488e41872083902),(376,p 0x9d383d09ee68f730e9ab5192d2814938949878c41862083102),(1632,p 0x42101ce70b5ac4a52)] ?_
  decide +kernel

theorem step17723 : Forces 20 259 20 [1,3,6,0,0,15,12,16,19,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step17724 : Forces 20 259 20 [1,3,6,0,0,15,12,16,0,8,19,14,11,0,17,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 27 ?_
  decide +kernel

theorem step18217 : Forces 20 259 22 [1,3,6,0,0,15,12,16,0,8,0,14,11,19,17,0,13,5,2] [21] Required := by
  refine priced 46 [(1,p 0x13a707938389c1a420c3e72d46cc4a05a4e29262688e41872083902),(1,p 0x9d383c9c1c460d3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4e9c1e420e3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079b316a2a525025271a58841842082102),(1,p 0x108405ad62529162108)] ?_
  decide +kernel

theorem step18218 : Forces 20 259 22 [1,3,6,21,0,15,12,16,0,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine collision 1 4 12 14 30 ?_
  decide +kernel

theorem step18219 : Forces 20 259 22 [1,3,6,0,21,15,12,16,0,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine collision 4 6 13 15 36 ?_
  decide +kernel

theorem step18357 : Forces 20 259 23 [1,3,6,0,0,15,12,16,21,8,0,14,11,19,17,0,13,5,2] [22] Required := by
  refine priced 46 [(1,p 0x4e9c1e4e0e270690830f9cb50d5a462d02d672688e41872083902),(1,p 0x274e0f270711834f9cb50d5a462d02d672678e41862083102),(1,p 0x9d383c841c74d5a862d22d682268a41852082902),(1,p 0x13a1079b316a1a58841842082102),(1,p 0x84202d6b162108)] ?_
  decide +kernel

theorem step18358 : Forces 20 259 23 [1,3,6,22,0,15,12,16,21,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine collision 2 4 6 8 28 ?_
  decide +kernel

theorem step18359 : Forces 20 259 23 [1,3,6,0,22,15,12,16,21,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine collision 4 6 7 9 37 ?_
  decide +kernel

theorem step18360 : Forces 20 259 23 [1,3,6,0,0,15,12,16,21,8,22,14,11,19,17,0,13,5,2] [] Required := by
  refine collision 10 12 13 15 36 ?_
  decide +kernel

theorem step18361 : Forces 20 259 23 [1,3,6,0,0,15,12,16,21,8,0,14,11,19,17,22,13,5,2] [] Required := by
  refine collision 6 10 14 18 57 ?_
  decide +kernel

theorem step18220 : Forces 20 259 22 [1,3,6,0,0,15,12,16,21,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine splitGap ?_ step18357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18358⟩, step18359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18221 : Forces 20 259 22 [1,3,6,0,0,15,12,16,0,8,21,14,11,19,17,0,13,5,2] [] Required := by
  refine collision 5 8 9 12 43 ?_
  decide +kernel

theorem step18222 : Forces 20 259 22 [1,3,6,0,0,15,12,16,0,8,0,14,11,19,17,21,13,5,2] [] Required := by
  refine priced 9996 [(227,p 0x3e72d46cc4a05a4e29262678e41872083902),(682,p 0x1b356a2e525029271e58a41852082902),(227,p 0xc98b51529281a48841842082102),(909,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step18149 : Forces 20 259 21 [1,3,6,0,0,15,12,16,0,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine splitGap ?_ step18217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18218⟩, step18219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18220⟩, True.intro⟩, step18221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17725 : Forces 20 259 20 [1,3,6,0,0,15,12,16,0,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine advance 16 19 ?_ step18149
  decide +kernel

theorem step17726 : Forces 20 259 20 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,17,19,13,5,2] [] Required := by
  refine priced 9996 [(227,p 0x4e9b9a41cc3e72d46cc4a05a4e29262678e41872083902),(682,p 0x213dcd1ce61b356a2e525029271e58a41852082902),(227,p 0xf9ce68e730c98b51529281a48841842082102),(909,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step17415 : Forces 20 259 19 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine splitGap ?_ step17720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17721⟩, step17722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17723⟩, True.intro⟩, step17724⟩, True.intro⟩, True.intro⟩, step17725⟩, True.intro⟩, step17726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15704 : Forces 20 259 18 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17415
  decide +kernel

theorem step15705 : Forces 20 259 18 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,0,17,13,5,2] [] Required := by
  refine priced 10003 [(556,p 0x9e13dcd1ce61b356a2e525029271e68a41852082902),(555,p 0x42f9ce68e730d98b51529281e58841842082102),(556,p 0x42f9ce68e730c98b51525281a48841842082102),(1111,p 0x1f39ce16b5894a4294a),(1111,p 0xf9ce7094a4294a)] ?_
  decide +kernel

theorem step12631 : Forces 20 259 17 [1,3,6,0,0,15,12,16,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step15698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15699⟩, step15700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15701⟩, True.intro⟩, step15702⟩, True.intro⟩, True.intro⟩, step15703⟩, step15704⟩, step15705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12632 : Forces 20 259 17 [1,3,6,0,0,15,12,0,16,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x217ce7385ad62108162108)] ?_
  decide +kernel

theorem step12633 : Forces 20 259 17 [1,3,6,0,0,15,12,0,0,8,16,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42f9ce7132108162108)] ?_
  decide +kernel

theorem step12634 : Forces 20 259 17 [1,3,6,0,0,15,12,0,0,8,0,14,11,16,0,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 27 ?_
  decide +kernel

theorem step15706 : Forces 20 259 18 [1,3,6,0,0,15,12,0,0,8,0,14,11,0,16,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4e9c1e9d373483987ce5a8db25a0e29062688e41872083902),(1,p 0x4e9c1e9d17347b987ce5a8db25a0e29062678e41862083102),(1,p 0x4e9c1e84f7347b9874d5a8cae520e25062268a41852082902),(1,p 0x4e841e7ce73473986cc5a8aaa4a0e21061a58841842082102),(1,p 0x842039ce16b5932108162108)] ?_
  decide +kernel

theorem step15707 : Forces 20 259 18 [1,3,6,17,0,15,12,0,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine collision 0 4 5 7 27 ?_
  decide +kernel

theorem step15708 : Forces 20 259 18 [1,3,6,0,17,15,12,0,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine priced 10000 [(625,p 0x274e0f4e839a41cc3a72d46d92d0714830941478e41872083902),(312,p 0x42101ce7172d6a264210),(313,p 0x10840739c2d6b264210),(312,p 0x42101ce70b5ac4210),(313,p 0x21080e7384210)] ?_
  decide +kernel

theorem step17727 : Forces 20 259 20 [1,3,6,0,0,15,12,17,0,8,0,14,11,0,16,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f4e8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f427b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step17728 : Forces 20 259 20 [1,3,6,19,0,15,12,17,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step17729 : Forces 20 259 20 [1,3,6,0,19,15,12,17,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine priced 9998 [(42,p 0x13a707a74dcd20e61f3d6a3a6a50312716930a49489041882084102),(251,p 0x13a707a74dcd20e61f396a3662502d2714930949488e41872083902),(376,p 0x9d383d09ee68f730e9ab5192d2814938949878c41862083102),(1632,p 0x42101ce70b5ac4a52)] ?_
  decide +kernel

theorem step17730 : Forces 20 259 20 [1,3,6,0,0,15,12,17,19,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step17731 : Forces 20 259 20 [1,3,6,0,0,15,12,17,0,8,19,14,11,0,16,0,13,5,2] [] Required := by
  refine collision 5 8 10 13 44 ?_
  decide +kernel

theorem step17732 : Forces 20 259 20 [1,3,6,0,0,15,12,17,0,8,0,14,11,19,16,0,13,5,2] [] Required := by
  refine collision 5 8 11 14 44 ?_
  decide +kernel

theorem step17733 : Forces 20 259 20 [1,3,6,0,0,15,12,17,0,8,0,14,11,0,16,19,13,5,2] [] Required := by
  refine priced 9996 [(227,p 0x4e9b9a41cc3e72d46cc4a05a4e29262678e41872083902),(682,p 0x213dcd1ce61b356a2e525029271e58a41852082902),(227,p 0xf9ce68e730c98b51529281a48841842082102),(909,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step17416 : Forces 20 259 19 [1,3,6,0,0,15,12,17,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step17727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17728⟩, step17729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17730⟩, True.intro⟩, step17731⟩, True.intro⟩, True.intro⟩, step17732⟩, True.intro⟩, step17733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15709 : Forces 20 259 18 [1,3,6,0,0,15,12,17,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17416
  decide +kernel

theorem step15710 : Forces 20 259 18 [1,3,6,0,0,15,12,0,17,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step15711 : Forces 20 259 18 [1,3,6,0,0,15,12,0,0,8,17,14,11,0,16,0,13,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step15712 : Forces 20 259 18 [1,3,6,0,0,15,12,0,0,8,0,14,11,17,16,0,13,5,2] [] Required := by
  refine priced 9997 [(588,p 0x274e0f27071183484187cf5a8db25a0e29062278e41872083902),(588,p 0x421016b5952108162108),(589,p 0x4210264210)] ?_
  decide +kernel

theorem step15713 : Forces 20 259 18 [1,3,6,0,0,15,12,0,0,8,0,14,11,0,16,17,13,5,2] [] Required := by
  refine priced 10001 [(155,p 0x9d37348b987cf5a8db25a0e29062678e41862083102),(930,p 0x84f73473986cd5a8baa520e21061e58a41852082902),(78,p 0x84f73473986cd5a8baa4a0e21061e58841842082102),(155,p 0x39ce2e5ad44c8420294a),(155,p 0xe7385ad64c8420294a),(387,p 0x739c4c8420294a),(156,p 0x1ce708420294a)] ?_
  decide +kernel

theorem step12635 : Forces 20 259 17 [1,3,6,0,0,15,12,0,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine splitGap ?_ step15706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15707⟩, step15708⟩, True.intro⟩, True.intro⟩, step15709⟩, step15710⟩, True.intro⟩, step15711⟩, True.intro⟩, True.intro⟩, step15712⟩, True.intro⟩, step15713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12636 : Forces 20 259 17 [1,3,6,0,0,15,12,0,0,8,0,14,11,0,0,16,13,5,2] [] Required := by
  refine priced 10005 [(417,p 0x279d1734839874e5a8db25a0e29062678e41872083902),(416,p 0x10be739a64c5a8aa6420e21061a48841842082102),(417,p 0x85f39cd325ad455321071a48841842082102),(1250,p 0x7ce7385ad64c8420294a)] ?_
  decide +kernel

theorem step9213 : Forces 20 259 16 [1,3,6,0,0,15,12,0,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step12628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12629⟩, step12630⟩, True.intro⟩, True.intro⟩, step12631⟩, step12632⟩, True.intro⟩, step12633⟩, True.intro⟩, True.intro⟩, step12634⟩, step12635⟩, step12636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12637 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,11,0,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e79d373483987ce5a8d98940b49caa688e41872083902),(1,p 0x9e79d17347b987ce5a8d98940b49caa678e41862083102),(1,p 0x9e784f7347b9874d5a8c96940a49c9a268a41852082902),(1,p 0x9e17ce73473986cc5a8a94940949c89a58841842082102),(1,p 0x85f39ce16b5894a46962108)] ?_
  decide +kernel

theorem step12638 : Forces 20 259 17 [1,3,6,16,0,0,12,15,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 1 4 11 13 25 ?_
  decide +kernel

theorem step12639 : Forces 20 259 17 [1,3,6,0,16,0,12,15,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 9998 [(261,p 0x4f3ce9b9a49cc3e7ad474d4a0624e5ca31489041882084102),(66,p 0x4f3c27b9a3dcc3a6ad464a4a0524e44831468a41852082902),(196,p 0x4f3c27b9a39cc366ad45ca4a0524e44831458a41852082902),(131,p 0x4f1be7b9a39cc366ad45ca4a0524e44731458a41852082902),(65,p 0x4f1be7b9a39cc3662d45ca4a0524e44731458a41852082902),(131,p 0x4f1be7b9a39cc3662d45ca4a04a4e44731458a41852082902),(719,p 0x85f39ce16b5894a4318c)] ?_
  decide +kernel

theorem step15714 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3ce9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x4f3ce8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x4f3c27b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x2785f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x217ce7385ad62529162108)] ?_
  decide +kernel

theorem step15715 : Forces 20 259 18 [1,3,6,17,0,16,12,15,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step15716 : Forces 20 259 18 [1,3,6,0,17,16,12,15,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 147 [(5,p 0x279e74dcd22e61f3d6a3a6a50312716930a49489041882084102),(4,p 0x9e784f73473986cd5a8b94940a49c58a41852082902),(3,p 0x9e17ce73473986cc5a8a94940949c58841842082102),(1,p 0x42f9ce70b5ac5252),(2,p 0x42f9ce70b5ac4a52),(1,p 0x217ce7385ad6),(2,p 0x10be739c)] ?_
  decide +kernel

theorem step15717 : Forces 20 259 18 [1,3,6,0,0,16,12,15,17,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step15718 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,8,17,14,11,0,0,0,13,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step15719 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,8,0,14,11,17,0,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 28 ?_
  decide +kernel

theorem step17734 : Forces 20 259 20 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,17,0,13,5,2] [19] Required := by
  refine priced 46 [(1,p 0x274e0f4e9b9a41cc3e72d46cc4a05a4e29262688e41872083902),(1,p 0x274e0f4e8b9a3dcc3e72d46cc4a05a4e29262678e41862083102),(1,p 0x274e0f427b9a3dcc3a6ad464b4a0524e25262268a41852082902),(1,p 0x13a1079f39cd1ce61b316a2a525025271a58841842082102),(1,p 0x21080e7385ad62529162108)] ?_
  decide +kernel

theorem step17735 : Forces 20 259 20 [1,3,6,19,0,16,12,15,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine collision 2 4 11 13 25 ?_
  decide +kernel

theorem step17736 : Forces 20 259 20 [1,3,6,0,19,16,12,15,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine priced 10001 [(265,p 0x13a707a74dcd22e61f3d6a3a6a50312716930a49489041882084102),(52,p 0x13a707a74dcd20e61f396a3662502d2714930949488e41872083902),(424,p 0x9d383d09ee68f730d9ab517292814938949868a41852082902),(529,p 0x42101ce70b5ac4a52)] ?_
  decide +kernel

theorem step17737 : Forces 20 259 20 [1,3,6,0,0,16,12,15,19,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine collision 6 8 8 10 27 ?_
  decide +kernel

theorem step17738 : Forces 20 259 20 [1,3,6,0,0,16,12,15,0,8,19,14,11,0,17,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step17739 : Forces 20 259 20 [1,3,6,0,0,16,12,15,0,8,0,14,11,19,17,0,13,5,2] [] Required := by
  refine priced 10000 [(109,p 0x13a707938389c1a460c3e7ad474d4a0624e2d262a89041882084102),(217,p 0x13a707938389c1a460c3e7ad474d4a0624e2d262a89041872083902),(435,p 0x274e0f21071b356a2e525029271e58a41852082902),(217,p 0x10840b96b50a4a45922106)] ?_
  decide +kernel

theorem step17740 : Forces 20 259 20 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,17,19,13,5,2] [] Required := by
  refine priced 9996 [(227,p 0x4e9b9a41cc3e72d46cc4a05a4e29262678e41872083902),(682,p 0x213dcd1ce61b356a2e525029271e58a41852082902),(227,p 0xf9ce68e730c98b51529281a48841842082102),(909,p 0x39ce16b5894a4294a)] ?_
  decide +kernel

theorem step17417 : Forces 20 259 19 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine splitGap ?_ step17734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17735⟩, step17736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17737⟩, True.intro⟩, step17738⟩, True.intro⟩, True.intro⟩, step17739⟩, True.intro⟩, step17740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15720 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,17,0,13,5,2] [] Required := by
  refine advance 16 18 ?_ step17417
  decide +kernel

theorem step15721 : Forces 20 259 18 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,0,17,13,5,2] [] Required := by
  refine priced 10003 [(556,p 0x9e13dcd1ce61b356a2e525029271e68a41852082902),(555,p 0x42f9ce68e730d98b51529281e58841842082102),(556,p 0x42f9ce68e730c98b51525281a48841842082102),(1111,p 0x1f39ce16b5894a4294a),(1111,p 0xf9ce7094a4294a)] ?_
  decide +kernel

theorem step12640 : Forces 20 259 17 [1,3,6,0,0,16,12,15,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step15714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15715⟩, step15716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15717⟩, True.intro⟩, step15718⟩, True.intro⟩, True.intro⟩, step15719⟩, step15720⟩, step15721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12641 : Forces 20 259 17 [1,3,6,0,0,0,12,15,16,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42f9ce70b5ac6962108)] ?_
  decide +kernel

theorem step12642 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,16,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x42f9ce7094a46962108)] ?_
  decide +kernel

theorem step12643 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,11,16,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step12644 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,11,0,16,0,13,5,2] [] Required := by
  refine priced 10006 [(123,p 0x4e9c1e9d37348b987cf5a8e9a940c49cbaa89041882084102),(158,p 0x4e9c1e9d37348b987cf5a8e9a940c49cbaa89041872083902),(140,p 0x4e9c1e84f7347b9874d5a8c96940a49c9a268a41852082902),(404,p 0x4e9c1e84f7347b986cd5a8b94940a49c89e58a41852082902),(52,p 0x21081f39cd325ad45494a079648841842082102)] ?_
  decide +kernel

theorem step12645 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,11,0,0,16,13,5,2] [] Required := by
  refine priced 10000 [(645,p 0x2784f73473986cc5a8b94940a49c89e58a41852082902),(968,p 0x217ce73473986cc5a8a94940949c89a58841842082102),(645,p 0x7ce7385ad625291a294a),(645,p 0x3e739c2d6b1a294a),(645,p 0x1f39ce1a294a)] ?_
  decide +kernel

theorem step9214 : Forces 20 259 16 [1,3,6,0,0,0,12,15,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step12637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12638⟩, step12639⟩, step12640⟩, True.intro⟩, True.intro⟩, step12641⟩, True.intro⟩, step12642⟩, True.intro⟩, True.intro⟩, step12643⟩, step12644⟩, step12645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9215 : Forces 20 259 16 [1,3,6,0,0,0,12,0,15,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x85f39ce16b5884206962108)] ?_
  decide +kernel

theorem step9216 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,15,14,11,0,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x10be739c4c84206962108)] ?_
  decide +kernel

theorem step9217 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,11,15,0,0,13,5,2] [] Required := by
  refine priced 1000007 [(10256,p 0x9e74dee26f6917b0f9eb51d6cc41cbaa89041872083902),(7693,p 0x9e74dee26f6917b0f9eb51d6cc41cbaa88e41872083902),(20513,p 0x9e74dee26f6907b0f9cb51b64b41caa678e41872083902),(23076,p 0x4f1a0f70f7b4d9ab51754a41c89e58a41852082902),(5129,p 0x4f09ef70f7b4d98b51754941c89e58a41842082102),(28205,p 0x4f09ef70f7b4d98b51554941c89e58841842082102)] ?_
  decide +kernel

theorem step9218 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,11,0,15,0,13,5,2] [] Required := by
  refine priced 10004 [(206,p 0x9d383d3a6e691730f9eb51d6cc41cbaa89041872083902),(149,p 0x9d383d3a2e690730f9cb51b64b41caa278e41872083902),(103,p 0x9d383d09ee68f730e9ab5195ca41c9a268a41852082902),(148,p 0x9d383d09ee68f730d9ab51954a41c99e68a41852082902),(195,p 0x9d383d09ee68f730d9ab51754a41c89e58a41852082902),(23,p 0x8c207ce734c96b5154c841c79648841842082102),(297,p 0x8420318c)] ?_
  decide +kernel

theorem step9219 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,11,0,0,15,13,5,2] [] Required := by
  refine priced 10000 [(86,p 0x4f3a6e690730f9cb51b64b41caa678e41872083902),(776,p 0x4f09ee68e730d9ab51754a41c89e58a41852082902),(86,p 0x42f9ce68e730d98b51554841c89e48841842082102),(345,p 0x42f9ce68e730d98b5154c841c79e48841842082102),(86,p 0x42f9ce68e730c98b5154c841c79e48841842082102),(87,p 0x42f9ce68e730c98b5154c841c79a48841842082102),(431,p 0x1f39ce16b59321081a294a),(948,p 0x1ce71321081a294a)] ?_
  decide +kernel

theorem step6334 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,8,0,14,11,0,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step9210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9211⟩, step9212⟩, step9213⟩, True.intro⟩, step9214⟩, step9215⟩, True.intro⟩, step9216⟩, True.intro⟩, True.intro⟩, step9217⟩, step9218⟩, step9219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6335 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,8,0,0,11,14,0,0,13,5,2] [] Required := by
  refine priced 9998 [(357,p 0x13ce9bdc4ded42f9cb51b64b41caa678e41872083902),(357,p 0x13c683dc3ded3ad9ab51754a41c89e58a41852082902),(715,p 0x84f7bcdae5ad455121071e5922106),(714,p 0x84f7bcc96b59321081a294a)] ?_
  decide +kernel

theorem step6336 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,8,0,0,11,0,14,0,13,5,2] [] Required := by
  refine priced 10003 [(385,p 0x13a707a74dcd42f9eb51b6cc41cba688e41872083902),(384,p 0x13a707a13dcd3ed9ab51754a41c99e68a41852082902)] ?_
  decide +kernel

theorem step6337 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,8,0,0,11,0,0,14,13,5,2] [] Required := by
  refine priced 10002 [(247,p 0x9e74dcd42f9cb51b64b41caa678e41872083902),(679,p 0x9613dcd3ad9ab51754a41c89e58a41852082902),(62,p 0x7dd39cd36c96b5154c841c79a48841842082102),(247,p 0x7dd39cd36b96b5154c841c79a2108),(61,p 0x7dd39cd36b96b51544841c79a2108),(62,p 0x7dd39cd36b96b51544841c7962108),(247,p 0x7ce738c96b59321081a294a),(123,p 0x1f39ce325ad64c8420318c),(247,p 0xe738c96b588420318c)] ?_
  decide +kernel

theorem step4362 : Forces 20 259 14 [1,3,6,0,0,0,0,12,0,8,0,0,11,0,0,0,0,5,2] [13] Required := by
  refine priced 46 [(1,p 0x9e79e74dcd42f9cb51b31282eaa688e41872083902),(1,p 0x9e79e745cd3ef9cb51b31282eaa678e41862083102),(1,p 0x9e79e13dcd3ee9ab5192d282a9a268a41852082902),(1,p 0x9e785f39cd3ad98b51529282689a58841842082102),(1,p 0x2785f39ce325ad625291e6962108)] ?_
  decide +kernel

theorem step4363 : Forces 20 259 14 [1,3,6,13,0,0,0,12,0,8,0,0,11,0,0,0,0,5,2] [] Required := by
  refine priced 1000006 [(1453,p 0x4f3cf3a6e6a37cf5a8e9a94195d520a41051872883942),(5088,p 0x4f3cf3a6e6a17cf5a8e9a94195d520a41051872883942),(20349,p 0x4f3cf3a6e6a17ce5a8d9a941755320a40e51872883942),(5087,p 0x4f3cf3a0e69f74e5a8d9694155511ca40c51862883142),(29070,p 0x4f3cf0a0e69f74d5a8c9694154d118a40c51852882942),(13081,p 0x13cf1be7b9a75b316a2e52504d13c52902946),(5087,p 0x13cf0be7b9a75b316a2e52504d13c52902946),(5087,p 0x9e785f3dcd3ad98b51529282289a2948),(5088,p 0x279e17ce734db25ad454a4a089e314a),(12354,p 0x9e17dd39cd36b96b50a4a489e294a),(17442,p 0x9e17ce738c96b5894a479a294a)] ?_
  decide +kernel

theorem step4364 : Forces 20 259 14 [1,3,6,0,13,0,0,12,0,8,0,0,11,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(31,p 0x4f3cf3a6e6a37cf5a8e9a94195ca31489041882084102),(94,p 0x4f3cf3a6e6a17ce5a8e9a941754a31488e41872083902),(101,p 0x4f3cf3a6e6a17ce5a8d98941754931488e41872083902),(153,p 0x4f3cf3a0e69f74e5a8d98941754931478e41862083102),(58,p 0x4f3cf2a0e69f74e5a8c9694154c831468c41862083102),(254,p 0x4f3cf09ee69f74d5a8c96941544831468a41852082902),(15,p 0x4f3cf09ee69d74d5a8c96941544831468a41852082902),(43,p 0x4f3c709ee69d6cd5a8b94941544831458a41852082902),(55,p 0x4f3c709ee69d6cc5a8b94941544731458a41852082902),(20,p 0x4f0be739c64b5ac4a523c63182108),(144,p 0x2785f39ce325ad625291e318c),(24,p 0x9e17ce738631825291e318c),(144,p 0x9d0840739c318c1e318c)] ?_
  decide +kernel

end Pure20L259
