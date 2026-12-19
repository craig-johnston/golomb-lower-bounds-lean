import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6194 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11552 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,10,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11553 : Forces 16 158 13 [1,3,11,12,6,0,8,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11554 : Forces 16 158 13 [1,3,11,0,6,12,8,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step11555 : Forces 16 158 13 [1,3,11,0,6,0,8,12,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step16997 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,10,12,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step16998 : Forces 16 158 14 [1,3,11,13,6,0,8,0,9,10,12,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step16999 : Forces 16 158 14 [1,3,11,0,6,13,8,0,9,10,12,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17000 : Forces 16 158 14 [1,3,11,0,6,0,8,13,9,10,12,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17001 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,10,12,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23632 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,10,12,0,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23633 : Forces 16 158 17 [1,3,11,16,6,0,8,0,9,10,12,0,13,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step23634 : Forces 16 158 17 [1,3,11,0,6,16,8,0,9,10,12,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step23635 : Forces 16 158 17 [1,3,11,0,6,0,8,16,9,10,12,0,13,5,2] [] Required := by
  refine priced 10004 [(625,p 0xf9ec58c62863124c831468a41852082902),(313,p 0x7cd62c631444731468a41852082902),(1562,p 0x63183463142108)] ?_
  decide +kernel

theorem step23636 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,10,12,16,13,5,2] [] Required := by
  refine priced 10001 [(220,p 0x325a0e54931478e41872083902),(549,p 0x2e520e4c831478a41852082902),(110,p 0x2a520e44831468a41852082902),(550,p 0x8420318c)] ?_
  decide +kernel

theorem step21756 : Forces 16 158 16 [1,3,11,0,6,0,8,0,9,10,12,0,13,5,2] [] Required := by
  refine splitGap ?_ step23632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23633⟩, True.intro⟩, step23634⟩, True.intro⟩, step23635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19831 : Forces 16 158 15 [1,3,11,0,6,0,8,0,9,10,12,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step21756
  decide +kernel

theorem step17002 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,10,12,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step19831
  decide +kernel

theorem step11556 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,10,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step16997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16998⟩, True.intro⟩, step16999⟩, True.intro⟩, step17000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17001⟩, step17002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17003 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,10,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17004 : Forces 16 158 14 [1,3,11,13,6,0,8,0,9,10,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17005 : Forces 16 158 14 [1,3,11,0,6,13,8,0,9,10,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17006 : Forces 16 158 14 [1,3,11,0,6,0,8,13,9,10,0,12,0,5,2] [] Required := by
  refine priced 10005 [(63,p 0x7cf6b0f9ab50c5a45ad054931478c41852082902),(562,p 0x7cf6b0f9ab50c5a45ad04c931468a41852082902),(63,p 0x7cf6b0f98b50c5a45ad04c931468a41852082902),(375,p 0x3e7b5864c5a85ad24c831468a41852082902),(156,p 0x3e7b5864b5a85ad23c73142908)] ?_
  decide +kernel

theorem step17007 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,10,13,12,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23637 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,10,0,12,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step23638 : Forces 16 158 17 [1,3,11,16,6,0,8,0,9,10,0,12,13,5,2] [] Required := by
  refine collision 1 4 11 14 30 ?_
  decide +kernel

theorem step23639 : Forces 16 158 17 [1,3,11,0,6,16,8,0,9,10,0,12,13,5,2] [] Required := by
  refine collision 4 7 11 14 30 ?_
  decide +kernel

theorem step23640 : Forces 16 158 17 [1,3,11,0,6,0,8,16,9,10,0,12,13,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step23641 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,10,16,12,13,5,2] [] Required := by
  refine priced 10001 [(220,p 0x325a0e54931478e41872083902),(549,p 0x2e520e4c831478a41852082902),(110,p 0x2a520e44831468a41852082902),(550,p 0x8420318c)] ?_
  decide +kernel

theorem step21757 : Forces 16 158 16 [1,3,11,0,6,0,8,0,9,10,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step23637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23638⟩, True.intro⟩, step23639⟩, True.intro⟩, step23640⟩, True.intro⟩, True.intro⟩, step23641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19832 : Forces 16 158 15 [1,3,11,0,6,0,8,0,9,10,0,12,13,5,2] [] Required := by
  refine advance 0 3 ?_ step21757
  decide +kernel

theorem step17008 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,10,0,12,13,5,2] [] Required := by
  refine advance 1 3 ?_ step19832
  decide +kernel

theorem step11557 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17004⟩, True.intro⟩, step17005⟩, True.intro⟩, step17006⟩, True.intro⟩, True.intro⟩, step17007⟩, True.intro⟩, step17008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11558 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,10,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step6195 : Forces 16 158 12 [1,3,11,0,6,0,8,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11553⟩, True.intro⟩, step11554⟩, True.intro⟩, step11555⟩, True.intro⟩, True.intro⟩, step11556⟩, step11557⟩, step11558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6196 : Forces 16 158 12 [1,3,0,11,6,0,8,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(17,p 0x3efbe7ad43d6932620e5cb31451884c818840c2),(62,p 0x3efbe6ad431692e5a0e54931441883c718838c2),(717,p 0x3efbe6ad431692e520e4c8314398834518828c2),(43,p 0x3efb25ad42d692e520e44731431882c518828c2),(156,p 0x1f7d92d6a16b495250722398a24418820c2),(42,p 0x1f6d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step6197 : Forces 16 158 12 [1,3,0,0,6,11,8,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step6198 : Forces 16 158 12 [1,3,0,0,6,0,8,11,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step6199 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x3ef9ec58f6286b125cb41ca92628f3c618830c2),(322,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(161,p 0x3ef9ec58d62863125cb41c990628f2c518828c2),(162,p 0x3e63184c841c78c628b1c318818c2),(484,p 0xd6b418c6)] ?_
  decide +kernel

theorem step11559 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,10,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17009 : Forces 16 158 14 [1,3,12,0,6,0,8,0,9,10,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17010 : Forces 16 158 14 [1,3,12,13,6,0,8,0,9,10,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17011 : Forces 16 158 14 [1,3,12,0,6,13,8,0,9,10,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17012 : Forces 16 158 14 [1,3,12,0,6,0,8,13,9,10,0,11,0,5,2] [] Required := by
  refine priced 10005 [(63,p 0x7cf6b0f9ab50c5a45ad054931478c41852082902),(562,p 0x7cf6b0f9ab50c5a45ad04c931468a41852082902),(63,p 0x7cf6b0f98b50c5a45ad04c931468a41852082902),(375,p 0x3e7b5864c5a85ad24c831468a41852082902),(156,p 0x3e7b5864b5a85ad23c73142908)] ?_
  decide +kernel

theorem step17013 : Forces 16 158 14 [1,3,12,0,6,0,8,0,9,10,13,11,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17014 : Forces 16 158 14 [1,3,12,0,6,0,8,0,9,10,0,11,13,5,2] [] Required := by
  refine priced 9999 [(571,p 0x3e6ad431692a520e4c831468a41852082902),(286,p 0x3662d42d692a520e44831468a41852082902),(572,p 0x64b5a8990838f1cc5162106),(285,p 0x192d6a26420e3c73142908)] ?_
  decide +kernel

theorem step11560 : Forces 16 158 13 [1,3,12,0,6,0,8,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step17009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17010⟩, True.intro⟩, step17011⟩, True.intro⟩, step17012⟩, True.intro⟩, True.intro⟩, step17013⟩, True.intro⟩, step17014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11561 : Forces 16 158 13 [1,3,0,12,6,0,8,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11562 : Forces 16 158 13 [1,3,0,0,6,12,8,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(213,p 0x1f3dac3e7ad43d692e5a0e29061482913c718838c2),(425,p 0x1f3dac3e7ad431692e5a0e290612828f34618830c2),(426,p 0xf9ad60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step11563 : Forces 16 158 13 [1,3,0,0,6,0,8,12,9,10,0,11,0,5,2] [] Required := by
  refine priced 10001 [(312,p 0x1f3dac3e6ad4316916b40b59ca92628f34518828c2),(1,p 0x1f3dac3e6ad4316916b40b59ca92628f2c518828c2),(312,p 0xf9ed61f356a18b48b5a0990628f2c518828c2),(313,p 0x7cf6b0c98b50b5a4890628b2c418820c2),(312,p 0x7cf6b0c96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step11564 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,10,12,11,0,5,2] [] Required := by
  refine priced 9998 [(128,p 0x1f3dac1ed58f6a86b525cb41ca94628f3c618830c2),(128,p 0x1f3dac1ed58f6a86b525cb41ca92628f34618830c2),(257,p 0xf9ed60f6ac6b545ca41c992628f34518828c2),(128,p 0x7cf6b07b565ca41c890628d2c518828c2),(256,p 0x7cf6b0735654a41c890628d2c518828c2),(129,p 0x3e6b584c841c78c628b1c318818c2),(128,p 0x7b5a21081a318a1c318818c2)] ?_
  decide +kernel

theorem step11565 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,10,0,11,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step6200 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step11559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11560⟩, step11561⟩, True.intro⟩, step11562⟩, True.intro⟩, step11563⟩, True.intro⟩, True.intro⟩, step11564⟩, True.intro⟩, step11565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11566 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,10,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11567 : Forces 16 158 13 [1,3,12,0,6,0,8,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11568 : Forces 16 158 13 [1,3,0,12,6,0,8,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 3 5 12 15 18 ?_
  decide +kernel

theorem step11569 : Forces 16 158 13 [1,3,0,0,6,12,8,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step11570 : Forces 16 158 13 [1,3,0,0,6,0,8,12,9,10,0,0,11,5,2] [] Required := by
  refine priced 10001 [(667,p 0xfbe62d4316916b40b59c992628f2c518828c2),(666,p 0x3ec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step17015 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,10,12,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17016 : Forces 16 158 14 [1,3,13,0,6,0,8,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17017 : Forces 16 158 14 [1,3,0,13,6,0,8,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17018 : Forces 16 158 14 [1,3,0,0,6,13,8,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17019 : Forces 16 158 14 [1,3,0,0,6,0,8,13,9,10,12,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17020 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,10,12,13,11,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step11571 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step17015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17016⟩, step17017⟩, True.intro⟩, step17018⟩, True.intro⟩, step17019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11572 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,10,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6201 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step11566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11567⟩, step11568⟩, True.intro⟩, step11569⟩, True.intro⟩, step11570⟩, True.intro⟩, True.intro⟩, step11571⟩, step11572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2756 : Forces 16 158 11 [1,3,0,0,6,0,8,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6195⟩, step6196⟩, True.intro⟩, step6197⟩, True.intro⟩, step6198⟩, True.intro⟩, True.intro⟩, step6199⟩, step6200⟩, step6201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6202 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11573 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,0,10,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step11574 : Forces 16 158 13 [1,3,11,12,6,0,8,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step11575 : Forces 16 158 13 [1,3,11,0,6,12,8,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step11576 : Forces 16 158 13 [1,3,11,0,6,0,8,12,9,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7cf62cc98a48b5205a8e4c931478c41862083102),(741,p 0x1f7cf62cc98a48b520528e4c931468a41852082902),(123,p 0x1f318c14a5063182108),(741,p 0xd6b45294)] ?_
  decide +kernel

theorem step17021 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,12,10,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17022 : Forces 16 158 14 [1,3,11,13,6,0,8,0,9,12,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0x3ef9ec58d62863125ca41c99062873103186),(4,p 0x3ef98c595250722398a),(2,p 0xf98c608420318c)] ?_
  decide +kernel

theorem step17023 : Forces 16 158 14 [1,3,11,0,6,13,8,0,9,12,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step17024 : Forces 16 158 14 [1,3,11,0,6,0,8,13,9,12,10,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17025 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,12,10,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23642 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,12,10,0,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23643 : Forces 16 158 17 [1,3,11,16,6,0,8,0,9,12,10,0,13,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step23644 : Forces 16 158 17 [1,3,11,0,6,16,8,0,9,12,10,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step23645 : Forces 16 158 17 [1,3,11,0,6,0,8,16,9,12,10,0,13,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58d62863124c931478c41852082902)] ?_
  decide +kernel

theorem step23646 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,12,10,16,13,5,2] [] Required := by
  refine priced 10001 [(220,p 0x325a0e54931478e41872083902),(549,p 0x2e520e4c831478a41852082902),(110,p 0x2a520e44831468a41852082902),(550,p 0x8420318c)] ?_
  decide +kernel

theorem step21758 : Forces 16 158 16 [1,3,11,0,6,0,8,0,9,12,10,0,13,5,2] [] Required := by
  refine splitGap ?_ step23642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23643⟩, True.intro⟩, step23644⟩, True.intro⟩, step23645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19833 : Forces 16 158 15 [1,3,11,0,6,0,8,0,9,12,10,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step21758
  decide +kernel

theorem step17026 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,12,10,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step19833
  decide +kernel

theorem step11577 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,12,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step17021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17022⟩, True.intro⟩, step17023⟩, True.intro⟩, step17024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17025⟩, step17026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11578 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,0,10,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step17027 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,0,10,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step17028 : Forces 16 158 14 [1,3,11,13,6,0,8,0,9,0,10,0,12,5,2] [] Required := by
  refine collision 3 5 12 15 19 ?_
  decide +kernel

theorem step17029 : Forces 16 158 14 [1,3,11,0,6,13,8,0,9,0,10,0,12,5,2] [] Required := by
  refine collision 4 6 12 15 19 ?_
  decide +kernel

theorem step17030 : Forces 16 158 14 [1,3,11,0,6,0,8,13,9,0,10,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b520528e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step23647 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,13,10,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23648 : Forces 16 158 17 [1,3,11,16,6,0,8,0,9,13,10,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step23649 : Forces 16 158 17 [1,3,11,0,6,16,8,0,9,13,10,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step23650 : Forces 16 158 17 [1,3,11,0,6,0,8,16,9,13,10,0,12,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ec58c62863124c831468a41852082902),(1,p 0x63183c63142908)] ?_
  decide +kernel

theorem step23651 : Forces 16 158 17 [1,3,11,0,6,0,8,0,9,13,10,16,12,5,2] [] Required := by
  refine priced 10001 [(220,p 0x325a0e54931478e41872083902),(549,p 0x2e520e4c831478a41852082902),(110,p 0x2a520e44831468a41852082902),(550,p 0x8420318c)] ?_
  decide +kernel

theorem step21759 : Forces 16 158 16 [1,3,11,0,6,0,8,0,9,13,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step23647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23648⟩, True.intro⟩, step23649⟩, True.intro⟩, step23650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19834 : Forces 16 158 15 [1,3,11,0,6,0,8,0,9,13,10,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step21759
  decide +kernel

theorem step17031 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,13,10,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step19834
  decide +kernel

theorem step17032 : Forces 16 158 14 [1,3,11,0,6,0,8,0,9,0,10,13,12,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1b31492e520e4c831478a41852082902),(1304,p 0x294a1084063182108),(869,p 0x318c)] ?_
  decide +kernel

theorem step11579 : Forces 16 158 13 [1,3,11,0,6,0,8,0,9,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step17027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17028⟩, True.intro⟩, step17029⟩, True.intro⟩, step17030⟩, True.intro⟩, step17031⟩, True.intro⟩, step17032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6203 : Forces 16 158 12 [1,3,11,0,6,0,8,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11574⟩, True.intro⟩, step11575⟩, True.intro⟩, step11576⟩, True.intro⟩, step11577⟩, True.intro⟩, step11578⟩, step11579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6204 : Forces 16 158 12 [1,3,0,11,6,0,8,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9998 [(113,p 0x3ef9ec59b31492e5a0e4c9314398834618830c2),(717,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(113,p 0x3ef9ac5992d492e520e4c8314398834518828c2),(38,p 0x3ec98c5972d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step6205 : Forces 16 158 12 [1,3,0,0,6,11,8,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(2,p 0x3ef9ec59b31492e520e250610828f34518828c2),(1,p 0xf98c60a52899083891c318818c2),(1,p 0x3e6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step6206 : Forces 16 158 12 [1,3,0,0,6,0,8,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3ef9ec599314916a40b51c992628f2c518828c2),(477,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step6207 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,11,10,0,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x3ef9ec58f6286b125cb41ca92628f3c618830c2),(322,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(161,p 0x3ef9ec58d62863125cb41c990628f2c518828c2),(162,p 0x3e63184c841c78c628b1c318818c2),(484,p 0xd6b418c6)] ?_
  decide +kernel

theorem step6208 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x3e7b583dab3e62925cb41ca92628f34618830c2),(38,p 0x3e7b583dab3662925ca41c992628f34518828c2),(647,p 0x3e7b583dab3662925ca41c990628f34518828c2),(38,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(76,p 0x3e7b5835ab325a9254941c88e62891c318818c2),(76,p 0x1f3dac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step11580 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11581 : Forces 16 158 13 [1,3,12,0,6,0,8,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11582 : Forces 16 158 13 [1,3,0,12,6,0,8,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 3 5 12 15 18 ?_
  decide +kernel

theorem step11583 : Forces 16 158 13 [1,3,0,0,6,12,8,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step11584 : Forces 16 158 13 [1,3,0,0,6,0,8,12,9,0,10,0,11,5,2] [] Required := by
  refine priced 9996 [(145,p 0xf9ec59f354918a40b51c992628f2c518828c2),(725,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(144,p 0xf9ec5992d4916a40b51c992628d2c518828c2)] ?_
  decide +kernel

theorem step17033 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,12,10,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17034 : Forces 16 158 14 [1,3,13,0,6,0,8,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17035 : Forces 16 158 14 [1,3,0,13,6,0,8,0,9,12,10,0,11,5,2] [] Required := by
  refine priced 10003 [(64,p 0x7cf62c7b143d89325a0e54a31449883c718838c2),(509,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(191,p 0x3e7b16318a2e520e4c831439882c518828c2),(319,p 0x1f318b2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step17036 : Forces 16 158 14 [1,3,0,0,6,13,8,0,9,12,10,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step17037 : Forces 16 158 14 [1,3,0,0,6,0,8,13,9,12,10,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17038 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,12,10,13,11,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step11585 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step17033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17034⟩, step17035⟩, True.intro⟩, step17036⟩, True.intro⟩, step17037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11586 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(190,p 0x3e72925cb41ca92628f3c618830c2),(126,p 0x3262925ca41c992628f34518828c2),(570,p 0x3262925ca41c990628f2c518828c2),(190,p 0xb94a48942078c62891c318818c2),(63,p 0x2a529221080c63091c318818c2)] ?_
  decide +kernel

theorem step6209 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step11580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11581⟩, step11582⟩, True.intro⟩, step11583⟩, True.intro⟩, step11584⟩, True.intro⟩, step11585⟩, True.intro⟩, step11586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2757 : Forces 16 158 11 [1,3,0,0,6,0,8,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step6202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6203⟩, step6204⟩, True.intro⟩, step6205⟩, True.intro⟩, step6206⟩, True.intro⟩, step6207⟩, True.intro⟩, step6208⟩, step6209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2758 : Forces 16 158 11 [1,3,0,0,6,0,8,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 9996 [(61,p 0x7cf6b0fbe6a9264b41ca9462913c718838c2),(368,p 0x7cf6b0fb662925ca41c992628f2c518828c2),(491,p 0x7cf6b0fb2629254a41c990628f2c518828c2),(184,p 0x7cf6b0cae52924c841c78e628b1c318818c2),(798,p 0xa52818c6)] ?_
  decide +kernel

theorem step6210 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6211 : Forces 16 158 12 [1,3,11,0,6,0,8,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6212 : Forces 16 158 12 [1,3,0,11,6,0,8,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 12 15 17 ?_
  decide +kernel

theorem step6213 : Forces 16 158 12 [1,3,0,0,6,11,8,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6214 : Forces 16 158 12 [1,3,0,0,6,0,8,11,9,0,0,0,10,5,2] [] Required := by
  refine priced 10001 [(667,p 0x1f7d9314916a40b51c992628f2c518828c2),(666,p 0xfb2b96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step11587 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,11,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11588 : Forces 16 158 13 [1,3,12,0,6,0,8,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11589 : Forces 16 158 13 [1,3,0,12,6,0,8,0,9,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11590 : Forces 16 158 13 [1,3,0,0,6,12,8,0,9,11,0,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step11591 : Forces 16 158 13 [1,3,0,0,6,0,8,12,9,11,0,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step17039 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,11,12,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17040 : Forces 16 158 14 [1,3,13,0,6,0,8,0,9,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17041 : Forces 16 158 14 [1,3,0,13,6,0,8,0,9,11,12,0,10,5,2] [] Required := by
  refine priced 10003 [(64,p 0x7cf62c7b143d89325a0e54a31449883c718838c2),(509,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(191,p 0x3e7b16318a2e520e4c831439882c518828c2),(319,p 0x1f318b2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step17042 : Forces 16 158 14 [1,3,0,0,6,13,8,0,9,11,12,0,10,5,2] [] Required := by
  refine priced 10000 [(323,p 0x7cf62c7b1435892e5a0e290612829134618830c2),(322,p 0x7cf62c6b1431892e520e250612828f34518828c2),(968,p 0x358c12840b1c318818c2)] ?_
  decide +kernel

theorem step17043 : Forces 16 158 14 [1,3,0,0,6,0,8,13,9,11,12,0,10,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17044 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,11,12,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step11592 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step17039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17040⟩, step17041⟩, True.intro⟩, step17042⟩, True.intro⟩, step17043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11593 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,11,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6215 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step11587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11588⟩, step11589⟩, True.intro⟩, step11590⟩, True.intro⟩, step11591⟩, True.intro⟩, True.intro⟩, step11592⟩, step11593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11594 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11595 : Forces 16 158 13 [1,3,12,0,6,0,8,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11596 : Forces 16 158 13 [1,3,0,12,6,0,8,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11597 : Forces 16 158 13 [1,3,0,0,6,12,8,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 49 [(1,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(3,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2),(1,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11598 : Forces 16 158 13 [1,3,0,0,6,0,8,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 9996 [(145,p 0xf9ec59f354918a40b51c992628f2c518828c2),(725,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(144,p 0xf9ec5992d4916a40b51c992628d2c518828c2)] ?_
  decide +kernel

theorem step17045 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,12,11,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17046 : Forces 16 158 14 [1,3,13,0,6,0,8,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17047 : Forces 16 158 14 [1,3,0,13,6,0,8,0,9,12,11,0,10,5,2] [] Required := by
  refine priced 10003 [(64,p 0x7cf62c7b143d89325a0e54a31449883c718838c2),(509,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(191,p 0x3e7b16318a2e520e4c831439882c518828c2),(319,p 0x1f318b2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step17048 : Forces 16 158 14 [1,3,0,0,6,13,8,0,9,12,11,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step17049 : Forces 16 158 14 [1,3,0,0,6,0,8,13,9,12,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step17050 : Forces 16 158 14 [1,3,0,0,6,0,8,0,9,12,11,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step11599 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step17045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17046⟩, step17047⟩, True.intro⟩, step17048⟩, True.intro⟩, step17049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11600 : Forces 16 158 13 [1,3,0,0,6,0,8,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 10000 [(190,p 0x3e72925cb41ca92628f3c618830c2),(126,p 0x3262925ca41c992628f34518828c2),(570,p 0x3262925ca41c990628f2c518828c2),(190,p 0xb94a48942078c62891c318818c2),(63,p 0x2a529221080c63091c318818c2)] ?_
  decide +kernel

theorem step6216 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step11594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11595⟩, step11596⟩, True.intro⟩, step11597⟩, True.intro⟩, step11598⟩, True.intro⟩, step11599⟩, True.intro⟩, step11600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6217 : Forces 16 158 12 [1,3,0,0,6,0,8,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 9999 [(784,p 0xfb6629254a41c990628f2c518828c2),(392,p 0xcae5a9254941c88e628b24418820c2),(197,p 0xcae52924c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step2759 : Forces 16 158 11 [1,3,0,0,6,0,8,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step6210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6211⟩, step6212⟩, True.intro⟩, step6213⟩, True.intro⟩, step6214⟩, True.intro⟩, step6215⟩, step6216⟩, step6217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2760 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

end Pure16L158
