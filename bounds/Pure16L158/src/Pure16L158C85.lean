import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3408 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,8,0,9,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a32b9683954cf34618830c2),(4,p 0xf9ed61f356a32b94839344f34518828c2),(4,p 0xf9ed6192d6a2ea9283913cb24418820c2),(2,p 0x1ed68b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step7551 : Forces 16 158 12 [1,3,10,0,0,0,6,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41caa678c41862083102),(4,p 0x7cf6b0f9ab5195ca41c9a278c41852082902),(4,p 0x7cf6b0c96b51754941c89e58841842082102),(2,p 0xf6b45ad64c84206962108)] ?_
  decide +kernel

theorem step7552 : Forces 16 158 12 [1,3,10,11,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(19,p 0x3e7b587cf5a8cb25a0e55120a40e51872883942),(55,p 0x3e7b587cf5a8cae520e55120a40e51872883942),(19,p 0x3e7b587cf5a8cae520e5511ca40e51872883942),(818,p 0x3e7b586cc5a8caa520e44f18a40a51852882942),(632,p 0x7ce6b0c98b5154c841c89a2948),(502,p 0x5ad64c8420398c)] ?_
  decide +kernel

theorem step13150 : Forces 16 158 13 [1,3,10,0,11,0,6,0,0,8,0,9,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step13151 : Forces 16 158 13 [1,3,10,12,11,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step13152 : Forces 16 158 13 [1,3,10,0,11,12,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10001 [(105,p 0x1f3dac3e7ad46d92d0714830a41488e41872083902),(316,p 0x1f3dac3e7ad46d92d0714830941478e41872083902),(632,p 0xf9ed619316a2a992838841858841842082102),(736,p 0x6b5a2d6b264210),(316,p 0x4a52)] ?_
  decide +kernel

theorem step13153 : Forces 16 158 13 [1,3,10,0,11,0,6,12,0,8,0,9,0,5,2] [] Required := by
  refine priced 9999 [(149,p 0x1f3dac3e7ad46cc4a0624e54a31488e41872083902),(448,p 0x1f3dac3e6ad464b4a0524e4c831478a41852082902),(597,p 0x1f3dac3262d454a4a04a4e44731458841842082102),(149,p 0xb5ac318c)] ?_
  decide +kernel

theorem step13154 : Forces 16 158 13 [1,3,10,0,11,0,6,0,12,8,0,9,0,5,2] [] Required := by
  refine priced 9993 [(169,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(339,p 0x1f3dac3e6ad431692a520e4c831468a41852082902),(678,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(678,p 0x318c)] ?_
  decide +kernel

theorem step13155 : Forces 16 158 13 [1,3,10,0,11,0,6,0,0,8,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(217,p 0x1f3dac1ed58f6a8cae520e4c831478c41852082902),(218,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step13156 : Forces 16 158 13 [1,3,10,0,11,0,6,0,0,8,0,9,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cd5a8baa520e44831468a41852082902),(1,p 0xb5acaa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step7553 : Forces 16 158 12 [1,3,10,0,11,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13151⟩, True.intro⟩, step13152⟩, True.intro⟩, step13153⟩, step13154⟩, True.intro⟩, step13155⟩, True.intro⟩, step13156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7554 : Forces 16 158 12 [1,3,10,0,0,11,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 9997 [(312,p 0x3e7b587cf5a8db25a0e29062a88e41872083902),(938,p 0x3e7b5864c5a8ba64a0e21061e58841842082102),(313,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step7555 : Forces 16 158 12 [1,3,10,0,0,0,6,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x3e7b587cd5a8c96940a49c9a278c41852082902),(454,p 0x3e7b5864c5a8b94940a49c89e58a41842082102),(455,p 0x3e7b5864c5a8a94940949c89e58841842082102),(909,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step7556 : Forces 16 158 12 [1,3,10,0,0,0,6,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x3e7b587cf5a87ad264b41caaa78e41872083902),(152,p 0x3e7b5864c5a85ad254a41c89e58a41842082102),(454,p 0x3e7b5864c5a85ad254941c89e58a41842082102),(152,p 0x3e7b5864c5a85ad254941c89e58841842082102),(151,p 0x3e7b5864c5a85ad254941c79e58841842082102),(152,p 0x1a294a)] ?_
  decide +kernel

theorem step7557 : Forces 16 158 12 [1,3,10,0,0,0,6,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3e7b583dab1ed5195cb41caa678e41862083102),(400,p 0x3e7b583dab1ad5195ca41c9a278a41852082902),(133,p 0xf9ed61754941c89e58a41842082102),(133,p 0xf9ed61754941c89e58841842082102),(134,p 0xf9ed6174c941c89e58841842082102),(133,p 0x1ed69544841c79a2108)] ?_
  decide +kernel

theorem step7558 : Forces 16 158 12 [1,3,10,0,0,0,6,0,0,8,0,9,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0xf9eb51b64b41caa688e41872083902),(28,p 0xf9eb51964b41caa678e41872083902),(15,p 0xf9eb5195cb41caa678e41872083902),(36,p 0xf9eb5195cb41caa678c41862083102),(12,p 0xf9eb5195cb41caa278c41862083102),(43,p 0xf9ab5195cb41caa278c41862083102),(130,p 0xf9ab5195ca41c9a278c41862083102),(24,p 0xf9ab5195ca41c9a268c41862083102),(131,p 0xf9ab5195ca41c9a268c41852082902),(185,p 0xd98b51754941c89e58a41852082902),(154,p 0xc98b51754941c89e58841842082102),(131,p 0xc96b51754941c89e58841842082102),(370,p 0xc96b5154c841c79a48841842082102),(1103,p 0x16b59321081a294a)] ?_
  decide +kernel

theorem step3409 : Forces 16 158 11 [1,3,10,0,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step7551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7552⟩, step7553⟩, step7554⟩, True.intro⟩, step7555⟩, step7556⟩, True.intro⟩, step7557⟩, True.intro⟩, step7558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3410 : Forces 16 158 11 [1,3,0,10,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 84 [(1,p 0x7cf6b0f9eb51b64b41caa641483c718838c2),(1,p 0x7cf6b0f9ab5195ca41caa2394834518828c2),(1,p 0x7cf6b0f9ab5195ca41caa239482c518828c2),(1,p 0x7cf6b0f9ab5195ca41c9a239482c518828c2),(1,p 0x7cf6b0d98b51754a41c89e31482c418820c2),(4,p 0x7cf6b0d98b51754941c89e31482c418820c2),(1,p 0x7cf6b0c98b51754941c89e314824418820c2)] ?_
  decide +kernel

theorem step7559 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,8,0,9,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(4,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51754941c88e628b24418820c2),(2,p 0x3dad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step13157 : Forces 16 158 13 [1,3,11,0,10,0,6,0,0,8,0,9,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step13158 : Forces 16 158 13 [1,3,11,12,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step13159 : Forces 16 158 13 [1,3,11,0,10,12,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x1f3dac3e7ad46d92d0714830a41488e41872083902),(90,p 0x1f3dac325ad45532107162106),(270,p 0x7ce6b0c96b51544841c2108),(270,p 0x1f35ac16b59544841c2108)] ?_
  decide +kernel

theorem step13160 : Forces 16 158 13 [1,3,11,0,10,0,6,12,0,8,0,9,0,5,2] [] Required := by
  refine priced 9999 [(149,p 0x1f3dac3e7ad46cc4a0624e54a31488e41872083902),(448,p 0x1f3dac3e6ad464b4a0524e4c831478a41852082902),(597,p 0x1f3dac3262d454a4a04a4e44731458841842082102),(149,p 0xb5ac318c)] ?_
  decide +kernel

theorem step13161 : Forces 16 158 13 [1,3,11,0,10,0,6,0,12,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(192,p 0x1f3dac3e7ad43969325a0e54a31488e41872083902),(385,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(577,p 0x1f3dac3262d42d692a4a0e44731458841842082102)] ?_
  decide +kernel

theorem step13162 : Forces 16 158 13 [1,3,11,0,10,0,6,0,0,8,12,9,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(217,p 0x1f3dac1ed58f6a8cae520e4c831478c41852082902),(218,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step13163 : Forces 16 158 13 [1,3,11,0,10,0,6,0,0,8,0,9,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cd5a8baa520e44831468a41852082902),(1,p 0xb5acaa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step7560 : Forces 16 158 12 [1,3,11,0,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step13157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13158⟩, True.intro⟩, step13159⟩, True.intro⟩, step13160⟩, step13161⟩, True.intro⟩, step13162⟩, True.intro⟩, step13163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7561 : Forces 16 158 12 [1,3,0,11,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10000 [(847,p 0x3e7b587cd5a8cae520e4c8314398834518828c2),(170,p 0x3e7b5864c5a8aaa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7562 : Forces 16 158 12 [1,3,0,0,10,11,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 9998 [(220,p 0x3e7b587cf5a8db25a0e29061482913c718838c2),(110,p 0x3e7b587cf5a8cae5a0e290612828f3c618830c2),(219,p 0x3e7b587cf5a8cae5a0e290612828f34618830c2),(110,p 0x3e7b587cf5a8cae520e290612828f34618830c2),(110,p 0x3e73582d6b2a89083891c318818c2),(330,p 0x3e6b582d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step7563 : Forces 16 158 12 [1,3,0,0,10,0,6,11,0,8,0,9,0,5,2] [] Required := by
  refine priced 9996 [(163,p 0x3e7b587cf5a8c98940b49ca9262913c618830c2),(425,p 0x3e7b587cd5a8c96940a49c990628f2c518828c2),(33,p 0x3e7b586cc5a8b94940a49c890628d2c518828c2),(229,p 0x3e7b586cc5a8b94940a49c890628b2c418820c2),(326,p 0x3e7b5864c5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step7564 : Forces 16 158 12 [1,3,0,0,10,0,6,0,11,8,0,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x3e7b587cf5a87ad264b41ca9462913c718838c2),(1,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(2,p 0x3e7b5864c5a85ad254941c88e628b24418820c2),(1,p 0x3e7b5864c5a85ad254941c78e628b24418820c2)] ?_
  decide +kernel

theorem step7565 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,8,11,9,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3e7b583dab1ed5195cb41ca92628f3c618830c2),(400,p 0x3e7b583dab1ad5195ca41c990628f2c518828c2),(133,p 0xf9ed61754941c88e628b2c418820c2),(133,p 0xf9ed61754941c88e628b24418820c2),(134,p 0xf9ed6174c941c88e628b24418820c2),(133,p 0x1ed69544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7566 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,8,0,9,11,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3411 : Forces 16 158 11 [1,3,0,0,10,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step7559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7560⟩, step7561⟩, True.intro⟩, step7562⟩, True.intro⟩, step7563⟩, step7564⟩, True.intro⟩, step7565⟩, True.intro⟩, step7566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3412 : Forces 16 158 11 [1,3,0,0,0,10,6,0,0,8,0,9,0,5,2] [] Required := by
  refine priced 10003 [(132,p 0x7cf6b0f9eb51f64c41c5a0c5513c718838c2),(66,p 0x7cf6b0f9eb51b5ca41c520c4cf3c618830c2),(221,p 0x7cf6b0f9eb5195ca41c520c4cf3c618830c2),(66,p 0x7cf6b0f9eb5195ca41c520c44f34618830c2),(198,p 0x7cf6b0d98b51754941c420c3cb24418820c2),(374,p 0x7cf6b0c98b51554941c420c3cb24418820c2),(22,p 0x3e6b582d6b2a42103491c318818c2)] ?_
  decide +kernel

theorem step3413 : Forces 16 158 11 [1,3,0,0,0,0,6,10,0,8,0,9,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x7cf6b0f9eb51931281693954d13c618830c2),(1,p 0x7cf6b0f9eb5192d2816939544f2c518828c2),(2,p 0x7cf6b0f9ab517292814939344d2c518828c2),(2,p 0x7cf6b0c98b517292814939144b2c418820c2),(2,p 0x7cf6b0c98b51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step3414 : Forces 16 158 11 [1,3,0,0,0,0,6,0,10,8,0,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x7cf6b0f9eb50f5a4c9683955513c718838c2),(1,p 0x7cf6b0f98b50c5a4a94839344f2c518828c2),(2,p 0x7cf6b0c98b50b5a4a9283913cb24418820c2),(1,p 0x7cf6b0c98b50b5a4a92838f3cb24418820c2)] ?_
  decide +kernel

theorem step3415 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,8,10,9,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa32b9683954cf34618830c2),(4,p 0x7cf6b07b5635aa32b94839344f34518828c2),(4,p 0x1f3dac2ea9283913cb24418820c2),(2,p 0xf6b4990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3416 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,8,0,9,10,5,2] [] Required := by
  refine priced 10002 [(417,p 0x1f396a32a94839344f2c518828c2),(833,p 0x1b316a2ea9283913cd24418820c2),(417,p 0x2d6b2a890838f34b1c318818c2),(416,p 0x94a4294a)] ?_
  decide +kernel

theorem step1407 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,8,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step3408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3409⟩, step3410⟩, step3411⟩, step3412⟩, True.intro⟩, step3413⟩, step3414⟩, True.intro⟩, step3415⟩, True.intro⟩, step3416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3417 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,8,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32b9683954cf34618830c2),(4,p 0x7df356a32b94839344f34518828c2),(4,p 0x7d92d6a2ea9283913cb24418820c2),(2,p 0x64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3418 : Forces 16 158 11 [1,3,10,0,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step7567 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,8,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41caa6394834618830c2),(4,p 0x3ef9ab5195ca41c9a2394834518828c2),(4,p 0x3ec96b51754941c89e294824418820c2),(2,p 0xc96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step7568 : Forces 16 158 12 [1,3,11,10,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7569 : Forces 16 158 12 [1,3,0,10,11,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(155,p 0x1f7cf5a8dae5a0e54931441883c718838c2),(620,p 0x1f7cd5a8bae520e4c831439882c518828c2),(233,p 0x1f6cc5a8baa520e44731439882c518828c2),(77,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step13164 : Forces 16 158 13 [1,3,0,10,0,11,6,0,0,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8cae5a0e290626394834618830c2),(4,p 0x1f7cd5a8cae520e250622394834518828c2),(4,p 0x1f64b5a8baa4a0e21061e294824418820c2),(2,p 0x325ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step13165 : Forces 16 158 13 [1,3,12,10,0,11,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13166 : Forces 16 158 13 [1,3,0,10,12,11,6,0,0,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df3d6a32b96838a4184a0a3c618830c2),(400,p 0x7df356a32b948389418420a2c518828c2),(133,p 0x3ec96b51754941c420c2c418820c2),(133,p 0x3ec96b51754941c420c24418820c2),(134,p 0x3ec96b5174c941c420c24418820c2),(133,p 0x195cb5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step13167 : Forces 16 158 13 [1,3,0,10,0,11,6,12,0,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(156,p 0xfbe7ad464b4a05a4e29262641483c718838c2),(391,p 0xfbe7ad464b4a05a4e292622414834518828c2),(156,p 0x7d92d6a2e525025271e314824418820c2),(235,p 0x7d92d6a2e525025271e294824418820c2),(156,p 0x7d92d6a2a525025271e294824418820c2),(156,p 0x32b96b5094a4294a1c318818c2)] ?_
  decide +kernel

theorem step18001 : Forces 16 158 14 [1,3,0,10,0,11,6,0,12,8,0,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step18002 : Forces 16 158 14 [1,3,13,10,0,11,6,0,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18003 : Forces 16 158 14 [1,3,0,10,13,11,6,0,12,8,0,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0x7df3d6a1eb4972d0714830a41442083c718838c2),(1,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step18004 : Forces 16 158 14 [1,3,0,10,0,11,6,13,12,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(215,p 0x7df3d6a1eb48c5a05ace2d662a49483c718838c2),(108,p 0x3ef9eb50c5a45ad02d6726394834518828c2),(645,p 0xfb25ad42d691e294824418820c2),(107,p 0xfb25ad42d691e294824318818c2),(1183,p 0xc96b58529418c6),(215,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step18005 : Forces 16 158 14 [1,3,0,10,0,11,6,0,12,8,13,0,9,5,2] [] Required := by
  refine priced 101 [(4,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(2,p 0x7cf62c7b1431892e5a0e290622394834518828c2),(6,p 0x631844841c294a1c318818c2),(1,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step18006 : Forces 16 158 14 [1,3,0,10,0,11,6,0,12,8,0,13,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e25062239482c518828c2),(417,p 0x325ad42d692a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step13168 : Forces 16 158 13 [1,3,0,10,0,11,6,0,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18002⟩, True.intro⟩, step18003⟩, True.intro⟩, True.intro⟩, step18004⟩, True.intro⟩, True.intro⟩, step18005⟩, step18006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13169 : Forces 16 158 13 [1,3,0,10,0,11,6,0,0,8,12,0,9,5,2] [] Required := by
  refine priced 10003 [(86,p 0xf9ec58f628dae5a0e29062241483c718838c2),(345,p 0xf9ec58f628cae5a0e290622414834618830c2),(302,p 0xf9ec58f628cae5a0e290622394834518828c2),(388,p 0x18c61544841c294a24318818c2)] ?_
  decide +kernel

theorem step13170 : Forces 16 158 13 [1,3,0,10,0,11,6,0,0,8,0,12,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cc5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step7570 : Forces 16 158 12 [1,3,0,10,0,11,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13165⟩, True.intro⟩, step13166⟩, True.intro⟩, True.intro⟩, step13167⟩, step13168⟩, True.intro⟩, step13169⟩, step13170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7571 : Forces 16 158 12 [1,3,0,10,0,0,6,11,0,8,0,0,9,5,2] [] Required := by
  refine priced 10005 [(233,p 0x1f7cf5a8c96940b49caa241483c618830c2),(465,p 0x1f7cd5a8b96940b49c9a239482c518828c2),(232,p 0x1f64b5a8b94940949c89e294824418820c2),(233,p 0x1f64b5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step13171 : Forces 16 158 13 [1,3,0,10,0,0,6,0,11,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step13172 : Forces 16 158 13 [1,3,12,10,0,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13173 : Forces 16 158 13 [1,3,0,10,12,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step18007 : Forces 16 158 14 [1,3,0,10,0,12,6,0,11,8,0,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step18008 : Forces 16 158 14 [1,3,13,10,0,12,6,0,11,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18009 : Forces 16 158 14 [1,3,0,10,13,12,6,0,11,8,0,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0x7df3d6a1eb4972d0714830a41442083c718838c2),(1,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step18010 : Forces 16 158 14 [1,3,0,10,0,12,6,13,11,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step18011 : Forces 16 158 14 [1,3,0,10,0,12,6,0,11,8,13,0,9,5,2] [] Required := by
  refine priced 101 [(4,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(2,p 0x7cf62c7b1431892e5a0e290622394834518828c2),(6,p 0x631844841c294a1c318818c2),(1,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step18012 : Forces 16 158 14 [1,3,0,10,0,12,6,0,11,8,0,13,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e25062239482c518828c2),(417,p 0x325ad42d692a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step13174 : Forces 16 158 13 [1,3,0,10,0,12,6,0,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18008⟩, True.intro⟩, step18009⟩, True.intro⟩, True.intro⟩, step18010⟩, True.intro⟩, True.intro⟩, step18011⟩, step18012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13175 : Forces 16 158 13 [1,3,0,10,0,0,6,12,11,8,0,0,9,5,2] [] Required := by
  refine priced 9996 [(370,p 0xfbe72d4316916b40b59caa641482c518828c2),(1111,p 0x3ec96b50b5a489e294824418820c2),(741,p 0xb5ac294a)] ?_
  decide +kernel

theorem step13176 : Forces 16 158 13 [1,3,0,10,0,0,6,0,11,8,12,0,9,5,2] [] Required := by
  refine priced 10002 [(76,p 0xf9ec58f62873125cb41caa641483c718838c2),(151,p 0xf9ec58f6286b125cb41caa2394834618830c2),(455,p 0xf9ec58f62863125cb41caa2394834518828c2),(833,p 0x631844841c79629481c318818c2)] ?_
  decide +kernel

theorem step13177 : Forces 16 158 13 [1,3,0,10,0,0,6,0,11,8,0,12,9,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7572 : Forces 16 158 12 [1,3,0,10,0,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13172⟩, True.intro⟩, step13173⟩, step13174⟩, True.intro⟩, step13175⟩, True.intro⟩, True.intro⟩, step13176⟩, step13177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7573 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,8,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x1f3d8b1ec5195cb41caa2414834618830c2),(1,p 0x1f3d8b1ec5195cb41caa2394834618830c2),(3,p 0x1f3d8b1ec5195cb41caa2394834518828c2),(4,p 0x18c61544841c796294824318818c2)] ?_
  decide +kernel

theorem step7574 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,8,0,11,9,5,2] [] Required := by
  refine priced 10003 [(357,p 0xf9cb51754a41c89e39482c418820c2),(1072,p 0xd98b51754a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step3419 : Forces 16 158 11 [1,3,0,10,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7568⟩, True.intro⟩, step7569⟩, step7570⟩, True.intro⟩, step7571⟩, step7572⟩, True.intro⟩, step7573⟩, step7574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7575 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,8,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step7576 : Forces 16 158 12 [1,3,11,0,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step7577 : Forces 16 158 12 [1,3,0,11,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(155,p 0x1f7cf5a8dae5a0e54931441883c718838c2),(620,p 0x1f7cd5a8bae520e4c831439882c518828c2),(233,p 0x1f6cc5a8baa520e44731439882c518828c2),(77,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step7578 : Forces 16 158 12 [1,3,0,0,10,11,6,0,0,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(666,p 0x1b2d6b2a890838b1c318818c2)] ?_
  decide +kernel

theorem step7579 : Forces 16 158 12 [1,3,0,0,10,0,6,11,0,8,0,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step13178 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13179 : Forces 16 158 13 [1,3,12,0,10,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13180 : Forces 16 158 13 [1,3,0,12,10,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13181 : Forces 16 158 13 [1,3,0,0,10,12,6,0,11,8,0,0,9,5,2] [] Required := by
  refine priced 9997 [(256,p 0xfbe7ad43d692e5a0e29061482913c718838c2),(342,p 0xfbe7ad431692e5a0e290612828f34618830c2),(86,p 0x1f64b5a8990838b1c318818c2),(427,p 0x6cb5ac990838b1c318818c2),(171,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13182 : Forces 16 158 13 [1,3,0,0,10,0,6,12,11,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(159,p 0xfbe7ad4356916b40b59ca92628f34618830c2),(158,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(318,p 0xfba62d42d6916b40b59c990628f2c518828c2),(635,p 0x3ec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step13183 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,8,12,0,9,5,2] [] Required := by
  refine priced 9999 [(357,p 0xf9ec58f6286b125cb41ca92628f3c618830c2),(357,p 0xf9ec58e62863125cb41c990628f2c518828c2),(715,p 0x18c61121070e630b1c318818c2)] ?_
  decide +kernel

theorem step13184 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,8,0,12,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7580 : Forces 16 158 12 [1,3,0,0,10,0,6,0,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13179⟩, step13180⟩, True.intro⟩, step13181⟩, True.intro⟩, step13182⟩, True.intro⟩, True.intro⟩, step13183⟩, step13184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7581 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,8,11,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(834,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7582 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,8,0,11,9,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3420 : Forces 16 158 11 [1,3,0,0,10,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7576⟩, step7577⟩, True.intro⟩, step7578⟩, True.intro⟩, step7579⟩, step7580⟩, True.intro⟩, step7581⟩, step7582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3421 : Forces 16 158 11 [1,3,0,0,0,10,6,0,0,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step3422 : Forces 16 158 11 [1,3,0,0,0,0,6,10,0,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step7583 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,8,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7584 : Forces 16 158 12 [1,3,11,0,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step13185 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step13186 : Forces 16 158 13 [1,3,12,11,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step13187 : Forces 16 158 13 [1,3,0,11,12,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(166,p 0xfbe6ad431692e5a0e4c831439882c518828c2),(167,p 0xfbe6ad431692e520e4c831439882c518828c2),(500,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13188 : Forces 16 158 13 [1,3,0,11,0,12,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13189 : Forces 16 158 13 [1,3,0,11,0,0,6,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step13190 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,8,12,0,9,5,2] [] Required := by
  refine priced 10002 [(76,p 0xf9ec58f62873125cb41caa641483c718838c2),(151,p 0xf9ec58f6286b125cb41caa2394834618830c2),(455,p 0xf9ec58f62863125cb41caa2394834518828c2),(833,p 0x631844841c79629481c318818c2)] ?_
  decide +kernel

theorem step13191 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7585 : Forces 16 158 12 [1,3,0,11,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13186⟩, True.intro⟩, step13187⟩, step13188⟩, True.intro⟩, step13189⟩, True.intro⟩, True.intro⟩, step13190⟩, step13191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13192 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,8,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13193 : Forces 16 158 13 [1,3,12,0,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step18013 : Forces 16 158 14 [1,3,0,12,11,0,6,0,10,8,0,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step18014 : Forces 16 158 14 [1,3,13,12,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18015 : Forces 16 158 14 [1,3,0,12,11,13,6,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 21 [(1,p 0x7df3d6a1eb4972d0714830a41442083c718838c2),(1,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step18016 : Forces 16 158 14 [1,3,0,12,11,0,6,13,10,8,0,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step18017 : Forces 16 158 14 [1,3,0,12,11,0,6,0,10,8,13,0,9,5,2] [] Required := by
  refine priced 10002 [(203,p 0x7cf62c7b143d892e5a0e54931441883c718838c2),(67,p 0x7cf62c7b1435892e5a0e54931441883c618830c2),(271,p 0x7cf62c6b1431892e5a0e4c831439882c518828c2),(405,p 0x3e6b16318a2e520e44731439882c518828c2)] ?_
  decide +kernel

theorem step18018 : Forces 16 158 14 [1,3,0,12,11,0,6,0,10,8,0,13,9,5,2] [] Required := by
  refine priced 10003 [(526,p 0x3e6ad431692e520e4c8314398834518828c2),(527,p 0x3e62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13194 : Forces 16 158 13 [1,3,0,12,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step18013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18014⟩, True.intro⟩, True.intro⟩, step18015⟩, True.intro⟩, step18016⟩, True.intro⟩, True.intro⟩, step18017⟩, step18018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13195 : Forces 16 158 13 [1,3,0,0,11,12,6,0,10,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step13196 : Forces 16 158 13 [1,3,0,0,11,0,6,12,10,8,0,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step13197 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,8,12,0,9,5,2] [] Required := by
  refine priced 9999 [(357,p 0xf9ec58f6286b125cb41ca92628f3c618830c2),(357,p 0xf9ec58e62863125cb41c990628f2c518828c2),(715,p 0x18c61121070e630b1c318818c2)] ?_
  decide +kernel

theorem step13198 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,8,0,12,9,5,2] [] Required := by
  refine priced 9999 [(444,p 0x7cf5a862d254a41c990628f2c518828c2),(667,p 0x64b5a85ad254941c88e628b24418820c2),(667,p 0x325ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step7586 : Forces 16 158 12 [1,3,0,0,11,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step13192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13193⟩, step13194⟩, True.intro⟩, step13195⟩, True.intro⟩, step13196⟩, True.intro⟩, True.intro⟩, step13197⟩, step13198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7587 : Forces 16 158 12 [1,3,0,0,0,11,6,0,10,8,0,0,9,5,2] [] Required := by
  refine priced 10007 [(233,p 0x1f7cf5a87ad264b41c5a0c5513c718838c2),(155,p 0x1f7cf5a87ad25cb41c520c4d13c718838c2),(155,p 0x1f6cc5a85ad254941c420c3cd24418820c2),(465,p 0x1f64b5a85ad254941c420c3cb24418820c2),(155,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step7588 : Forces 16 158 12 [1,3,0,0,0,0,6,11,10,8,0,0,9,5,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7cf5a862d22d6816b3954cf3c618830c2),(400,p 0xfbe6ad4316916b41344f2c518828c2),(133,p 0x7d92d6a16b4913cb2c418820c2),(267,p 0x7d92d6a16b4913cb24418820c2),(133,p 0x32b96b50f3491c318818c2)] ?_
  decide +kernel

theorem step7589 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,8,11,0,9,5,2] [] Required := by
  refine priced 10001 [(135,p 0x1f3d8b1ec50f624b9683974d13c718838c2),(45,p 0x1f3d8b1ec50f624b9683954d13c718838c2),(586,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(225,p 0xc630890838f2cb1c318818c2),(450,p 0x318c10840f2c91c318818c2)] ?_
  decide +kernel

theorem step7590 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,8,0,11,9,5,2] [] Required := by
  refine priced 9999 [(208,p 0xf9eb50d5a4b94839544f2c518828c2),(417,p 0xf9ab50c5a4a9483933cf2c518828c2),(729,p 0xc96b50b5a4a9283913cb24418820c2),(938,p 0x1a294a)] ?_
  decide +kernel

theorem step3423 : Forces 16 158 11 [1,3,0,0,0,0,6,0,10,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step7583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7584⟩, step7585⟩, step7586⟩, step7587⟩, True.intro⟩, step7588⟩, True.intro⟩, True.intro⟩, step7589⟩, step7590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3424 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,8,10,0,9,5,2] [] Required := by
  refine priced 9999 [(104,p 0x3e7b163d8a3ab9683954d13c718838c2),(155,p 0x3e7b163d8a32b96839544f34618830c2),(207,p 0x3e7b163d8a32b96839544f34518828c2),(156,p 0x3e7b163d8a32b96839344f34518828c2),(103,p 0x3e7b16358a2eb96839344f2c518828c2),(415,p 0x318c2a890838f2cb1c318818c2),(259,p 0x318c2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step3425 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,8,0,10,9,5,2] [] Required := by
  refine priced 10002 [(417,p 0x1f396a32a94839344f2c518828c2),(833,p 0x1b316a2ea9283913cd24418820c2),(417,p 0x2d6b2a890838f34b1c318818c2),(416,p 0x94a4294a)] ?_
  decide +kernel

theorem step1408 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step3417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3418⟩, step3419⟩, step3420⟩, step3421⟩, True.intro⟩, step3422⟩, step3423⟩, True.intro⟩, step3424⟩, step3425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1409 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,0,8,0,0,5,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7cf62cfb2b9683954cf34618830c2),(4,p 0x1f7cf62cdb2b94839344f34518828c2),(4,p 0x1f7cc62cbaea9283913cb24418820c2),(2,p 0x1f318c2a990840d2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
