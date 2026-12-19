import Pure20L259C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure20L259
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6429 : Forces 20 259 15 [1,3,6,0,0,14,12,0,0,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 9997 [(220,p 0x13ce9bdc9e17ce5a8db25a0e29062688e41872083902),(439,p 0x13ce9bdc85f74e5a8db25a0e29062278c41862083102),(110,p 0x13c27bdc75d6cc5a8aaa4a0e21061a58841842082102),(330,p 0x6cc6304210)] ?_
  decide +kernel

theorem step9350 : Forces 20 259 16 [1,3,6,0,0,0,12,14,0,8,0,0,0,11,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9e17ce5a8d98940b49caa688e41872083902),(1,p 0x13ce9bdc8df7ce5a8d98940b49caa678e41862083102),(1,p 0x13ce83dc7df74d5a8c96940a49c9a268a41852082902),(1,p 0x13c27bdc75d6cc5a8a94940949c89a58841842082102),(1,p 0x213def36c96b5894a46962108)] ?_
  decide +kernel

theorem step9351 : Forces 20 259 16 [1,3,6,15,0,0,12,14,0,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcdb25ad625291a294a)] ?_
  decide +kernel

theorem step9352 : Forces 20 259 16 [1,3,6,0,15,0,12,14,0,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 9998 [(256,p 0x9e74dee4f1be7ad474d4a0624e5ca31489041872083902),(257,p 0x9e74dee42fba72d464b4a05a4e4c831478c41862083102),(256,p 0x9e341ee3eeb662d45ca4a0524e44731458a41852082902),(257,p 0x421036c96b5894a4318c)] ?_
  decide +kernel

theorem step9353 : Forces 20 259 16 [1,3,6,0,0,15,12,14,0,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x9e74dee42fba72d464c4a05a4e29262278c41862083102)] ?_
  decide +kernel

theorem step9354 : Forces 20 259 16 [1,3,6,0,0,0,12,14,15,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef79b64b5ac6962108)] ?_
  decide +kernel

theorem step9355 : Forces 20 259 16 [1,3,6,0,0,0,12,14,0,8,15,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bcd98c6094a46962108)] ?_
  decide +kernel

theorem step9356 : Forces 20 259 16 [1,3,6,0,0,0,12,14,0,8,0,15,0,11,0,0,13,5,2] [] Required := by
  refine priced 13 [(1,p 0x9e74dee427b5874e5a8c98940b49caa278c41862083102)] ?_
  decide +kernel

theorem step9357 : Forces 20 259 16 [1,3,6,0,0,0,12,14,0,8,0,0,15,11,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 26 ?_
  decide +kernel

theorem step9358 : Forces 20 259 16 [1,3,6,0,0,0,12,14,0,8,0,0,0,11,15,0,13,5,2] [] Required := by
  refine collision 6 8 13 15 26 ?_
  decide +kernel

theorem step9359 : Forces 20 259 16 [1,3,6,0,0,0,12,14,0,8,0,0,0,11,0,15,13,5,2] [] Required := by
  refine priced 10001 [(109,p 0x4e9bdc8df74e5a8d98940b49caa678c41862083102),(217,p 0x4e9bdc85f74e5a8c96940b49c9a278c41862083102),(435,p 0x4e8bdc7dd6cc5a8b94940a49c89e58a41852082902),(109,p 0x427bdc75d64c5a8b94940949c89e58841842082102),(434,p 0x427bdc75d64b5a8a94940949c89a48841842082102),(109,p 0x3def3acae5ad425291e294a),(1196,p 0x6d92d6b1a294a)] ?_
  decide +kernel

theorem step6430 : Forces 20 259 15 [1,3,6,0,0,0,12,14,0,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step9350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9351⟩, step9352⟩, step9353⟩, True.intro⟩, True.intro⟩, step9354⟩, True.intro⟩, step9355⟩, step9356⟩, step9357⟩, True.intro⟩, step9358⟩, step9359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6431 : Forces 20 259 15 [1,3,6,0,0,0,12,0,14,8,0,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 10005 [(36,p 0x13ce9bdc9e17ce5a872d264c41cbaa88e41872083902),(166,p 0x13ce9bdc9e17ce5a872d264c41caa678e41872083902),(36,p 0x13ce9bdc9e17ce5a86ad264c41caa678e41872083902),(213,p 0x13ce9bdc8e17ce5a86ad264c41caa678e41872083902),(103,p 0x13c683dc7dd6cc5a85ad254a41c89e58a41852082902),(29,p 0x13c283dc7dd6cc5a85ad254a41c89e58a41852082902),(104,p 0x13c283dc7dd6cc5a85ad254a41c89e58a41842082102),(90,p 0x13c283dc7dd6cc5a85ad254a41c89e58841842082102),(103,p 0x13c283dc7dd64c5a85ad254a41c89e58841842082102),(11,p 0x9e13dee3aeb25ad454941c89e48841842082102),(15,p 0x8df3dee3adb25ad44c941c79648841842082102)] ?_
  decide +kernel

theorem step6432 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,8,14,0,0,11,0,0,13,5,2] [] Required := by
  refine priced 10003 [(73,p 0x13ce9bdc9e13d8b1ec51d6cc41cba689041872083902),(120,p 0x13ce9bdc8df3d8b1cc51b64b41caa678e41862083102),(156,p 0x13ce9bdc85f3d8b1cc51b64b41caa278c41862083102),(53,p 0x13ce9bdc85f3d8b1cc51964b41caa278c41862083102),(87,p 0x13ce9bdc85f398b1cc5195cb41caa278c41862083102),(156,p 0x13ce9bdc85f398b1cc5195cb41c9a278c41862083102),(33,p 0x13c283dc7dd398b1ac51754941c89e58a41852082902),(133,p 0x13c27bdc7dd358b18c51754941c89a58841842082102),(17,p 0x9df3dee3ad98c5954c841c79a48841842082102),(136,p 0x10840e98c61344841c6962108),(139,p 0x421036631821081a294a)] ?_
  decide +kernel

theorem step9360 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,0,11,0,0,13,5,2] [15] Required := by
  refine priced 46 [(1,p 0x13ce9bdc9d06b0f9cb51b64b41caa688e41872083902),(1,p 0x13ce9bdc8cf6b0f9cb51b64b41caa678e41862083102),(1,p 0x13ce83dc7cf6b0e9ab5195ca41c9a268a41852082902),(1,p 0x13c27bdc74e6b0d98b51554941c89a58841842082102),(1,p 0x109ef78d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step9361 : Forces 20 259 16 [1,3,6,15,0,0,12,0,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde35ad16b59321081a294a)] ?_
  decide +kernel

theorem step9362 : Forces 20 259 16 [1,3,6,0,15,0,12,0,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 10000 [(86,p 0x9e74dee4e8b587cf5a8eb6620e54a31488e41872083902),(62,p 0x9e74dee4683587ce5a8db25a0e54931478e41872083902),(185,p 0x9e74dee46835874e5a8db25a0e54931478e41872083902),(62,p 0x9e74dee46835874e5a8db25a0e54831478e41872083902),(172,p 0x9e741ee3e7b5874e5a8cae520e44831468c41852082902),(25,p 0x9e341ee3e735874d5a8baa520e44731458a41852082902),(185,p 0x9e341ee3e73586cc5a8baa520e44731458a41852082902),(24,p 0x9e341ee3e73586cc5a8baa4a0e44731458a41852082902),(629,p 0x109ef78d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step9363 : Forces 20 259 16 [1,3,6,0,0,15,12,0,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 10000 [(106,p 0x9e74dee4e83587cf5a8eb6620e2d062a89041872083902),(426,p 0x9e74dee4683587ce5a8db25a0e29062678e41872083902),(319,p 0x9e13dee3a735864c5a8aaa420e21061a48841842082102),(213,p 0x84f7bc6b5a2d6b264210)] ?_
  decide +kernel

theorem step12817 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,0,11,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee4e83587ce5a8d98940b49caa688e41872083902),(1,p 0x9e74dee467b587ce5a8d98940b49caa678e41862083102),(1,p 0x9e741ee3e7b5874d5a8c96940a49c9a268a41852082902),(1,p 0x9e13dee3a73586cc5a8a94940949c89a58841842082102),(1,p 0x427bde35ad16b5894a46962108)] ?_
  decide +kernel

theorem step12818 : Forces 20 259 17 [1,3,6,16,0,0,12,15,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78d6b45ad625291a294a)] ?_
  decide +kernel

theorem step12819 : Forces 20 259 17 [1,3,6,0,16,0,12,15,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 10004 [(77,p 0x4f3a6f72741ac3e7ad474d4a0624e5ca31489041872083902),(308,p 0x4f3a6f72341ac3e72d46cc4a05a4e54931478e41872083902),(230,p 0x4f1a0f71f39ac366ad45ca4a0524e44731458a41852082902),(231,p 0x4f1a0f71f39ac3662d45ca4a04a4e44731458a41852082902),(846,p 0x427bde35ad16b5894a4318c)] ?_
  decide +kernel

theorem step12820 : Forces 20 259 17 [1,3,6,0,0,16,12,15,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 10001 [(247,p 0x4f3a6f72745ac3e7ad474d4a0624e2d262a89041882084102),(206,p 0x4f3a6f7213dac3a72d464c4a05a4e29262278c41862083102),(82,p 0x4f3a6f7213dac3a72d464b4a0524e29262278c41862083102),(329,p 0x13c27bdc74e6b0c98b51529281a48841842082102),(165,p 0x427bde35ad16b5894a4294a),(164,p 0xf7bc6b5a)] ?_
  decide +kernel

theorem step12821 : Forces 20 259 17 [1,3,6,0,0,0,12,15,16,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def1ad68b5ac6962108)] ?_
  decide +kernel

theorem step12822 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,16,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def1ad6894a46962108)] ?_
  decide +kernel

theorem step12823 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,16,11,0,0,13,5,2] [] Required := by
  refine collision 6 8 12 14 27 ?_
  decide +kernel

theorem step12824 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,0,11,16,0,13,5,2] [] Required := by
  refine collision 6 8 13 15 27 ?_
  decide +kernel

theorem step12825 : Forces 20 259 17 [1,3,6,0,0,0,12,15,0,8,0,14,0,11,0,16,13,5,2] [] Required := by
  refine priced 9997 [(192,p 0x274dee46835874e5a8d98940b49caa678e41872083902),(577,p 0x2541ee3e73586cc5a8b94940a49c89e58a41852082902),(577,p 0x109ef71d39ac3262d45494a089a48841842082102),(1346,p 0x1ef78d6b45ad625291a294a),(193,p 0x6b5a2d6b1a294a)] ?_
  decide +kernel

theorem step9364 : Forces 20 259 16 [1,3,6,0,0,0,12,15,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step12817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12818⟩, step12819⟩, step12820⟩, True.intro⟩, True.intro⟩, step12821⟩, True.intro⟩, step12822⟩, True.intro⟩, step12823⟩, True.intro⟩, step12824⟩, step12825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9365 : Forces 20 259 16 [1,3,6,0,0,0,12,0,15,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 10003 [(40,p 0x9e74dee4e8b587cf5a872d26cc41cbaa88e41872083902),(27,p 0x9e74dee4e8b587cf5a872d26cc41cbaa78e41872083902),(40,p 0x9e74dee4e83587ce5a86ad264b41caa678e41872083902),(242,p 0x9e74dee42835874e5a86ad264b41caa678e41862083102),(242,p 0x9e74dee427b5874e5a86ad264b41caa278c41862083102),(174,p 0x9e341ee3e73586cc5a85ad254a41c89e58a41852082902),(81,p 0x46f9ef71d35ac325ad44c841c79648841842082102),(201,p 0x213def1ad688420318c)] ?_
  decide +kernel

theorem step9366 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,15,14,0,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x84f7bc6b5a4c84206962108)] ?_
  decide +kernel

theorem step12826 : Forces 20 259 17 [1,3,6,0,0,0,12,0,0,8,0,14,15,11,0,0,13,5,2] [16] Required := by
  refine priced 46 [(1,p 0x9e74dee26f6907b0f9cb51b64b41caa688e41872083902),(1,p 0x9e74dee22f68f7b0f9cb51b64b41caa678e41862083102),(1,p 0x9e741ee1ef68f7b0e9ab5195ca41c9a268a41852082902),(1,p 0x2784f7b8d98b51554941c89a58841842082102),(1,p 0x84f7bc5ad64c84206962108)] ?_
  decide +kernel

theorem step12827 : Forces 20 259 17 [1,3,6,16,0,0,12,0,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine collision 0 4 12 14 26 ?_
  decide +kernel

theorem step12828 : Forces 20 259 17 [1,3,6,0,16,0,12,0,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 10005 [(61,p 0x4f3a6f7137b48bd87cf5a8eb6620e5ca31489041872083902),(337,p 0x4f3a6f7117b483d87ce5a8db25a0e54931478e41872083902),(137,p 0x278d07b87bda74d5a8baa520e44731458a41852082902),(15,p 0x278d07b87bda6cd5a8baa520e44731458a41852082902),(138,p 0x278d07b87bda6cc5a8baa520e44731458a41852082902),(138,p 0x278d07b87bda6cc5a8baa4a0e44731458a41852082902),(15,p 0x13c27bdc6cc5a8baa4a0e44731458a41842082102),(780,p 0x84f7bc5ad64c8420318c)] ?_
  decide +kernel

theorem step12829 : Forces 20 259 17 [1,3,6,0,0,16,12,0,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 9996 [(172,p 0x4f3a6f7137b48bd87cf5a8eb6620e2d062a89041872083902),(345,p 0x4f3a6f7117b483d87ce5a8db25a0e29062678e41872083902),(345,p 0x13c27bdc64c5a8aaa420e21061a48841842082102)] ?_
  decide +kernel

theorem step15866 : Forces 20 259 18 [1,3,6,0,0,0,12,16,0,8,0,14,15,11,0,0,13,5,2] [17] Required := by
  refine priced 46 [(1,p 0x4f3a6f7137b483d87ce5a8d98940b49caa688e41872083902),(1,p 0x4f3a6f7117b47bd87ce5a8d98940b49caa678e41862083102),(1,p 0x4f3a0f70f7b47bd874d5a8c96940a49c9a268a41852082902),(1,p 0x13c27bdc6cc5a8a94940949c89a58841842082102),(1,p 0x213def16b5894a46962108)] ?_
  decide +kernel

theorem step15867 : Forces 20 259 18 [1,3,6,17,0,0,12,16,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine collision 1 4 12 14 26 ?_
  decide +kernel

theorem step15868 : Forces 20 259 18 [1,3,6,0,17,0,12,16,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 9998 [(208,p 0x279d37b89bda45ec3e7ad474d4a0624e5ca31489041882084102),(209,p 0x279d37b883da3dec3a72d464b4a0524e54831468c41862083102),(416,p 0x13c683dc3ded366ad45ca4a0524e44731458a41852082902),(625,p 0x213def16b5894a4318c)] ?_
  decide +kernel

theorem step15869 : Forces 20 259 18 [1,3,6,0,0,17,12,16,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine collision 5 7 11 13 29 ?_
  decide +kernel

theorem step15870 : Forces 20 259 18 [1,3,6,0,0,0,12,16,17,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x109ef78b5ac6962108)] ?_
  decide +kernel

theorem step15871 : Forces 20 259 18 [1,3,6,0,0,0,12,16,0,8,17,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 10001 [(400,p 0x279d37b89bda41ec1ef58f7a8e9a940c49cba688e41872083902),(333,p 0x4f1a0f70f7b4b94940949c89e58a41852082902),(134,p 0x13c27bdc5494a089a48841842082102),(200,p 0x42101a294a)] ?_
  decide +kernel

theorem step15872 : Forces 20 259 18 [1,3,6,0,0,0,12,16,0,8,0,14,15,11,17,0,13,5,2] [] Required := by
  refine collision 6 8 13 15 28 ?_
  decide +kernel

theorem step15873 : Forces 20 259 18 [1,3,6,0,0,0,12,16,0,8,0,14,15,11,0,17,13,5,2] [] Required := by
  refine priced 16 [(1,p 0x9507b87bda6cc5a8b94940a49c89e58a41852082902),(2,p 0x213dee3262d45494a079a48841842082102),(2,p 0xf7bc5ad625291a294a),(1,p 0x7bde25291a294a),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step12830 : Forces 20 259 17 [1,3,6,0,0,0,12,16,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step15866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15867⟩, step15868⟩, step15869⟩, True.intro⟩, True.intro⟩, step15870⟩, True.intro⟩, step15871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15872⟩, step15873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12831 : Forces 20 259 17 [1,3,6,0,0,0,12,0,16,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x213def16b5884206962108)] ?_
  decide +kernel

theorem step12832 : Forces 20 259 17 [1,3,6,0,0,0,12,0,0,8,16,14,15,11,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x427bde4c84206962108)] ?_
  decide +kernel

theorem step12833 : Forces 20 259 17 [1,3,6,0,0,0,12,0,0,8,0,14,15,11,16,0,13,5,2] [] Required := by
  refine priced 10001 [(147,p 0x4e9c1e4e0e270691830f9eb51d6cc41caaa88e41872083902),(81,p 0x4e9c1e4e0e270690830f9eb51d64c41caa678e41872083902),(180,p 0x4e9c1e4e0e250690830f9cb51b64b41caa678e41872083902),(81,p 0x4e9c1e4e0e250690830f9cb51b64b41caa278e41872083902),(164,p 0x13a70790838e9ab51954a41c89e58a41852082902),(32,p 0x10840b96b5154c841c79648841842082102),(294,p 0x108405ad655121071e5922106)] ?_
  decide +kernel

theorem step12834 : Forces 20 259 17 [1,3,6,0,0,0,12,0,0,8,0,14,15,11,0,16,13,5,2] [] Required := by
  refine collision 11 13 15 17 29 ?_
  decide +kernel

theorem step9367 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,15,11,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step12826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12827⟩, step12828⟩, step12829⟩, True.intro⟩, step12830⟩, step12831⟩, True.intro⟩, step12832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12833⟩, step12834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9368 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,0,11,15,0,13,5,2] [] Required := by
  refine priced 9999 [(327,p 0x9d383c9c1c8d06b0f9cb51b64b41caa678e41872083902),(65,p 0x9d383c9c1c8d06b0f9cb51b64b41caa278e41862083102),(66,p 0x9d383c9c1c8d06b0f9cb51b64b41caa278c41862083102),(65,p 0x9d383c9c1c8506b0f9cb51b64b41caa278c41862083102),(65,p 0x9d383c9c1c84f6b0e9cb51b64b41caa278c41862083102),(131,p 0x9d383c841c7cf6b0d9ab51954a41c89e58a41852082902),(65,p 0x46841e74d6b0c96b5154c841c79648841842082102),(196,p 0x6b5a4c8420318c)] ?_
  decide +kernel

theorem step9369 : Forces 20 259 16 [1,3,6,0,0,0,12,0,0,8,0,14,0,11,0,15,13,5,2] [] Required := by
  refine priced 10002 [(109,p 0x4e9bdc9d06b0f9cb51b64b41caa688e41872083902),(31,p 0x4e9bdc8d06b0f9cb51b64b41caa678e41862083102),(281,p 0x4e9bdc8d06b0e9cb51b64b41caa678e41862083102),(31,p 0x4e9bdc8d06b0e9cb51b64b41caa278e41862083102),(109,p 0x4e9bdc84f6b0e9cb51b64b41c9a278c41862083102),(93,p 0x4683dc7ce6b0d98b51754a41c89e58a41852082902),(296,p 0x427bdc74e6b0c98b51554841c79a48841842082102),(265,p 0xd6b45ad621081a294a)] ?_
  decide +kernel

theorem step6433 : Forces 20 259 15 [1,3,6,0,0,0,12,0,0,8,0,14,0,11,0,0,13,5,2] [] Required := by
  refine splitGap ?_ step9360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9361⟩, step9362⟩, step9363⟩, True.intro⟩, step9364⟩, step9365⟩, True.intro⟩, step9366⟩, True.intro⟩, step9367⟩, True.intro⟩, step9368⟩, step9369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure20L259
