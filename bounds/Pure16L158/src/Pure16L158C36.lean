import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6218 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step6219 : Forces 16 158 12 [1,3,10,11,6,0,8,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step6220 : Forces 16 158 12 [1,3,10,0,6,11,8,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10005 [(167,p 0x3efbe7ad46572d0714830a41488e41872083902),(500,p 0x3efbe7ad46572d0714830941478c41862083102),(333,p 0x3ec96b59544841c2108),(333,p 0xfb25ad64c84202108),(667,p 0x6318)] ?_
  decide +kernel

theorem step6221 : Forces 16 158 12 [1,3,10,0,6,0,8,11,0,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(322,p 0x3efba62d45cb4a0524e44831468a41852082902),(323,p 0x3efb662d45ca4a0524e44831468a41852082902),(322,p 0x3ac96b5894a4318c),(645,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step11601 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11602 : Forces 16 158 13 [1,3,10,12,6,0,8,0,11,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11603 : Forces 16 158 13 [1,3,10,0,6,12,8,0,11,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step11604 : Forces 16 158 13 [1,3,10,0,6,0,8,12,11,9,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step21760 : Forces 16 158 16 [1,3,10,0,6,0,8,0,11,9,12,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step21761 : Forces 16 158 16 [1,3,10,15,6,0,8,0,11,9,12,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step21762 : Forces 16 158 16 [1,3,10,0,6,15,8,0,11,9,12,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step21763 : Forces 16 158 16 [1,3,10,0,6,0,8,15,11,9,12,0,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x3ef9ec58f628631254931478c41862083102),(416,p 0x3ef9ec58d62863124c831478c41852082902)] ?_
  decide +kernel

theorem step21764 : Forces 16 158 16 [1,3,10,0,6,0,8,0,11,9,12,15,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step21765 : Forces 16 158 16 [1,3,10,0,6,0,8,0,11,9,12,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step19835 : Forces 16 158 15 [1,3,10,0,6,0,8,0,11,9,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step21760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21761⟩, True.intro⟩, step21762⟩, True.intro⟩, step21763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21764⟩, step21765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17051 : Forces 16 158 14 [1,3,10,0,6,0,8,0,11,9,12,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step19835
  decide +kernel

theorem step11605 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,9,12,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17051
  decide +kernel

theorem step21766 : Forces 16 158 16 [1,3,10,0,6,0,8,0,11,9,0,12,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step21767 : Forces 16 158 16 [1,3,10,15,6,0,8,0,11,9,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step21768 : Forces 16 158 16 [1,3,10,0,6,15,8,0,11,9,0,12,0,5,2] [] Required := by
  refine priced 17 [(1,p 0xf9ed61f3d6a1ab4992d0714830a41488e41872083902),(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step21769 : Forces 16 158 16 [1,3,10,0,6,0,8,15,11,9,0,12,0,5,2] [] Required := by
  refine priced 9997 [(112,p 0xf9ed61f3d6a1eb48c5a062ce54a31488e41872083902),(225,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(674,p 0x3e7b586cc5a85ad244831468a41852082902),(1349,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step21770 : Forces 16 158 16 [1,3,10,0,6,0,8,0,11,9,15,12,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step21771 : Forces 16 158 16 [1,3,10,0,6,0,8,0,11,9,0,12,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step19836 : Forces 16 158 15 [1,3,10,0,6,0,8,0,11,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step21766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21767⟩, True.intro⟩, step21768⟩, True.intro⟩, step21769⟩, True.intro⟩, True.intro⟩, step21770⟩, True.intro⟩, step21771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17052 : Forces 16 158 14 [1,3,10,0,6,0,8,0,11,9,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step19836
  decide +kernel

theorem step11606 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,9,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17052
  decide +kernel

theorem step11607 : Forces 16 158 13 [1,3,10,0,6,0,8,0,11,9,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step6222 : Forces 16 158 12 [1,3,10,0,6,0,8,0,11,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11602⟩, True.intro⟩, step11603⟩, True.intro⟩, step11604⟩, True.intro⟩, True.intro⟩, step11605⟩, step11606⟩, step11607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6223 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,9,11,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3ef9ec58f628cae5a0e4c931478c41862083102),(1,p 0x35ad264210)] ?_
  decide +kernel

theorem step11608 : Forces 16 158 13 [1,3,10,0,6,0,8,0,0,9,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step11609 : Forces 16 158 13 [1,3,10,12,6,0,8,0,0,9,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step11610 : Forces 16 158 13 [1,3,10,0,6,12,8,0,0,9,0,11,0,5,2] [] Required := by
  refine priced 9998 [(481,p 0x1f3dac3e7ad46d92d0714830a41488e41872083902),(54,p 0x1f3dac3e7ad4657290714830941478e41872083902),(26,p 0x1f3dac3662d45d5290710830841468a41852082902),(722,p 0x7cd6b0b96b51544841c2108),(27,p 0xd6b44a52)] ?_
  decide +kernel

theorem step11611 : Forces 16 158 13 [1,3,10,0,6,0,8,12,0,9,0,11,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(1,p 0x1f3dac3e6ad464b4a0524e4c831468a41852082902),(1,p 0x1f3dac3e62d45ca4a0524e44831468a41852082902),(4,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(9,p 0x35ad16b5894a4318c)] ?_
  decide +kernel

theorem step21772 : Forces 16 158 16 [1,3,10,0,6,0,8,0,12,9,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step21773 : Forces 16 158 16 [1,3,10,15,6,0,8,0,12,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step21774 : Forces 16 158 16 [1,3,10,0,6,15,8,0,12,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step21775 : Forces 16 158 16 [1,3,10,0,6,0,8,15,12,9,0,11,0,5,2] [] Required := by
  refine priced 9997 [(112,p 0xf9ed61f3d6a1eb48c5a062ce54a31488e41872083902),(225,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(674,p 0x3e7b586cc5a85ad244831468a41852082902),(1349,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step21776 : Forces 16 158 16 [1,3,10,0,6,0,8,0,12,9,15,11,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step23652 : Forces 16 158 17 [1,3,10,0,6,0,8,0,12,9,0,11,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step23653 : Forces 16 158 17 [1,3,10,16,6,0,8,0,12,9,0,11,15,5,2] [] Required := by
  refine collision 3 5 12 15 22 ?_
  decide +kernel

theorem step23654 : Forces 16 158 17 [1,3,10,0,6,16,8,0,12,9,0,11,15,5,2] [] Required := by
  refine collision 4 6 12 15 22 ?_
  decide +kernel

theorem step23655 : Forces 16 158 17 [1,3,10,0,6,0,8,16,12,9,0,11,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cc5a862d244831468a41852082902)] ?_
  decide +kernel

theorem step23656 : Forces 16 158 17 [1,3,10,0,6,0,8,0,12,9,16,11,15,5,2] [] Required := by
  refine priced 10001 [(220,p 0x325a0e54931478e41872083902),(549,p 0x2e520e4c831478a41852082902),(110,p 0x2a520e44831468a41852082902),(550,p 0x8420318c)] ?_
  decide +kernel

theorem step21777 : Forces 16 158 16 [1,3,10,0,6,0,8,0,12,9,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step23652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23653⟩, True.intro⟩, step23654⟩, True.intro⟩, step23655⟩, True.intro⟩, True.intro⟩, step23656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19837 : Forces 16 158 15 [1,3,10,0,6,0,8,0,12,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step21772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21773⟩, True.intro⟩, step21774⟩, True.intro⟩, step21775⟩, True.intro⟩, True.intro⟩, step21776⟩, True.intro⟩, step21777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17053 : Forces 16 158 14 [1,3,10,0,6,0,8,0,12,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step19837
  decide +kernel

theorem step11612 : Forces 16 158 13 [1,3,10,0,6,0,8,0,12,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17053
  decide +kernel

theorem step11613 : Forces 16 158 13 [1,3,10,0,6,0,8,0,0,9,12,11,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(124,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(247,p 0x1f3dac1ed58d6a8cae520e4c831478c41852082902),(123,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902),(124,p 0x7b5a4c8420318c)] ?_
  decide +kernel

theorem step11614 : Forces 16 158 13 [1,3,10,0,6,0,8,0,0,9,0,11,12,5,2] [] Required := by
  refine priced 9999 [(417,p 0x7cd5a8baa520e44831468a41852082902),(416,p 0x6cc5a8baa520e44731458a41842082102),(1250,p 0x192d6a2a990838f1cc5162106)] ?_
  decide +kernel

theorem step6224 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step11608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11609⟩, True.intro⟩, step11610⟩, True.intro⟩, step11611⟩, step11612⟩, True.intro⟩, step11613⟩, True.intro⟩, step11614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6225 : Forces 16 158 12 [1,3,10,0,6,0,8,0,0,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step2761 : Forces 16 158 11 [1,3,10,0,6,0,8,0,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6219⟩, True.intro⟩, step6220⟩, True.intro⟩, step6221⟩, step6222⟩, True.intro⟩, step6223⟩, step6224⟩, step6225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2762 : Forces 16 158 11 [1,3,0,10,6,0,8,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(131,p 0x7df7cf5a8db25a0e54a31449883c718838c2),(599,p 0x7df7cd5a8cae520e4c8314398834518828c2),(19,p 0x7df64c5a8bae520e447314398834518828c2),(187,p 0x7df64c5a8bae520e44731431882c518828c2),(19,p 0x7df64b5a8baa520e44731431882c518828c2)] ?_
  decide +kernel

theorem step2763 : Forces 16 158 11 [1,3,0,0,6,10,8,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10008 [(100,p 0x7df7cf5a8cae5a0e29061482913c718838c2),(497,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(100,p 0x7df7cf5a8cae520e290612828f34618830c2),(199,p 0x7df2d6b2a990838b1c318818c2),(149,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step6226 : Forces 16 158 12 [1,3,0,0,6,0,8,10,0,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step11615 : Forces 16 158 13 [1,3,11,0,6,0,8,10,0,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step11616 : Forces 16 158 13 [1,3,11,12,6,0,8,10,0,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step11617 : Forces 16 158 13 [1,3,11,0,6,12,8,10,0,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step11618 : Forces 16 158 13 [1,3,11,0,6,0,8,10,12,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step11619 : Forces 16 158 13 [1,3,11,0,6,0,8,10,0,9,12,0,0,5,2] [] Required := by
  refine priced 10002 [(491,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(45,p 0x1f7cf62c731464b4a05a4e4c831468a41852082902),(104,p 0x1f7cf62c6b145cb4a0524e44831468a41852082902),(253,p 0x1f7cd62c63145cb4a0524e44831468a41852082902),(268,p 0xf98c6094a4318c)] ?_
  decide +kernel

theorem step11620 : Forces 16 158 13 [1,3,11,0,6,0,8,10,0,9,0,12,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(1,p 0x1f3dac3e6ad464b4a0524e4c831468a41852082902),(1,p 0x1f3dac3e62d45ca4a0524e44831468a41852082902),(4,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(9,p 0x35ad16b5894a4318c)] ?_
  decide +kernel

theorem step11621 : Forces 16 158 13 [1,3,11,0,6,0,8,10,0,9,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1294863182108)] ?_
  decide +kernel

theorem step6227 : Forces 16 158 12 [1,3,11,0,6,0,8,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11616⟩, True.intro⟩, step11617⟩, True.intro⟩, True.intro⟩, step11618⟩, True.intro⟩, step11619⟩, step11620⟩, step11621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6228 : Forces 16 158 12 [1,3,0,11,6,0,8,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(56,p 0x3efbe7ad464b4a05a4e549314398834618830c2),(777,p 0x3efbe6ad464b4a0524e4c8314398834518828c2),(56,p 0x3efb25ad45ca4a0524e4c8314398834518828c2),(111,p 0x3eeb25ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step6229 : Forces 16 158 12 [1,3,0,0,6,11,8,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(71,p 0x3efbe7ad464b4a05a4e29261492913c718838c2),(496,p 0x3efbe7ad464b4a05a4e292612928f34618830c2),(71,p 0x3efbe7ad464b4a0524e292612928f34618830c2),(213,p 0xfbec96b517292812938b24418820c2),(71,p 0x1f7cb5aca92940b1c318818c2),(213,p 0x7d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step6230 : Forces 16 158 12 [1,3,0,0,6,0,8,10,11,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(118,p 0x3efbe7ad4356918b40b59ca92628f34518828c2),(157,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(118,p 0x3efbe6ad4316916b40b59ca92628f2c518828c2),(589,p 0x1f7db316a16b48b5a0990628d2c518828c2),(197,p 0x7df64b5a878c628b1c318818c2),(98,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step6231 : Forces 16 158 12 [1,3,0,0,6,0,8,10,0,9,11,0,0,5,2] [] Required := by
  refine priced 10003 [(529,p 0x3ef9ec58f628c96940b49ca92628f34618830c2),(106,p 0x3ef9ec58f628c96940b49c990628d2c518828c2),(212,p 0x3ef9ac58c628b96940a49c890628d2c518828c2),(264,p 0x3e631825290c63091c318818c2)] ?_
  decide +kernel

theorem step6232 : Forces 16 158 12 [1,3,0,0,6,0,8,10,0,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(235,p 0x3e7b587cf5a8c98940b49ca94629134618830c2),(118,p 0x3e7b587cd5a8c96940a49c990628d2c518828c2),(588,p 0x3e7b587cc5a8b94940a49c990628d2c518828c2),(118,p 0x3e7b5864c5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step6233 : Forces 16 158 12 [1,3,0,0,6,0,8,10,0,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step2764 : Forces 16 158 11 [1,3,0,0,6,0,8,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6227⟩, step6228⟩, True.intro⟩, step6229⟩, True.intro⟩, True.intro⟩, step6230⟩, True.intro⟩, step6231⟩, step6232⟩, step6233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6234 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11622 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11623 : Forces 16 158 13 [1,3,11,12,6,0,8,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11624 : Forces 16 158 13 [1,3,11,0,6,12,8,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step11625 : Forces 16 158 13 [1,3,11,0,6,0,8,12,10,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step17054 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,9,12,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17055 : Forces 16 158 14 [1,3,11,13,6,0,8,0,10,9,12,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17056 : Forces 16 158 14 [1,3,11,0,6,13,8,0,10,9,12,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step17057 : Forces 16 158 14 [1,3,11,0,6,0,8,13,10,9,12,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step17058 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,9,12,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17059 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,9,12,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step11626 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,9,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step17054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17055⟩, True.intro⟩, step17056⟩, True.intro⟩, step17057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17058⟩, step17059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17060 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,9,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17061 : Forces 16 158 14 [1,3,11,13,6,0,8,0,10,9,0,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17062 : Forces 16 158 14 [1,3,11,0,6,13,8,0,10,9,0,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17063 : Forces 16 158 14 [1,3,11,0,6,0,8,13,10,9,0,12,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf6b0f98b50c5a45ad04c931468a41852082902),(666,p 0x3e7b5864c5a85ad244831458a41842082102)] ?_
  decide +kernel

theorem step17064 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,9,13,12,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23657 : Forces 16 158 17 [1,3,11,0,6,0,8,0,10,9,0,12,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step23658 : Forces 16 158 17 [1,3,11,16,6,0,8,0,10,9,0,12,13,5,2] [] Required := by
  refine collision 1 4 11 14 30 ?_
  decide +kernel

theorem step23659 : Forces 16 158 17 [1,3,11,0,6,16,8,0,10,9,0,12,13,5,2] [] Required := by
  refine collision 4 7 11 14 30 ?_
  decide +kernel

theorem step23660 : Forces 16 158 17 [1,3,11,0,6,0,8,16,10,9,0,12,13,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cc5a85ad244831458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23661 : Forces 16 158 17 [1,3,11,0,6,0,8,0,10,9,16,12,13,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step21778 : Forces 16 158 16 [1,3,11,0,6,0,8,0,10,9,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step23657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23658⟩, True.intro⟩, step23659⟩, True.intro⟩, step23660⟩, True.intro⟩, True.intro⟩, step23661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19838 : Forces 16 158 15 [1,3,11,0,6,0,8,0,10,9,0,12,13,5,2] [] Required := by
  refine advance 0 3 ?_ step21778
  decide +kernel

theorem step17065 : Forces 16 158 14 [1,3,11,0,6,0,8,0,10,9,0,12,13,5,2] [] Required := by
  refine advance 1 3 ?_ step19838
  decide +kernel

theorem step11627 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17061⟩, True.intro⟩, step17062⟩, True.intro⟩, step17063⟩, True.intro⟩, True.intro⟩, step17064⟩, True.intro⟩, step17065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11628 : Forces 16 158 13 [1,3,11,0,6,0,8,0,10,9,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step6235 : Forces 16 158 12 [1,3,11,0,6,0,8,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11623⟩, True.intro⟩, step11624⟩, True.intro⟩, step11625⟩, True.intro⟩, True.intro⟩, step11626⟩, step11627⟩, step11628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6236 : Forces 16 158 12 [1,3,0,11,6,0,8,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(29,p 0x3efbe6ad431692e5a0e54a31449883c718838c2),(800,p 0x3efbe6ad431692e520e4c8314398834518828c2),(28,p 0x3efbe62d431692e520e4c8314398834518828c2),(143,p 0x3eeb25ad42d692a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step6237 : Forces 16 158 12 [1,3,0,0,6,11,8,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step6238 : Forces 16 158 12 [1,3,0,0,6,0,8,11,10,9,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step6239 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,9,11,0,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x3ef9ec58f6286b125cb41ca92628f3c618830c2),(322,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(161,p 0x3ef9ec58d62863125cb41c990628f2c518828c2),(162,p 0x3e63184c841c78c628b1c318818c2),(484,p 0xd6b418c6)] ?_
  decide +kernel

theorem step11629 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,9,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17066 : Forces 16 158 14 [1,3,12,0,6,0,8,0,10,9,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17067 : Forces 16 158 14 [1,3,12,13,6,0,8,0,10,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17068 : Forces 16 158 14 [1,3,12,0,6,13,8,0,10,9,0,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17069 : Forces 16 158 14 [1,3,12,0,6,0,8,13,10,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7cf6b0f98b50c5a45ad04c931468a41852082902),(666,p 0x3e7b5864c5a85ad244831458a41842082102)] ?_
  decide +kernel

theorem step17070 : Forces 16 158 14 [1,3,12,0,6,0,8,0,10,9,13,11,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17071 : Forces 16 158 14 [1,3,12,0,6,0,8,0,10,9,0,11,13,5,2] [] Required := by
  refine priced 9999 [(571,p 0x3e6ad431692a520e4c831468a41852082902),(286,p 0x3662d42d692a520e44831468a41852082902),(572,p 0x64b5a8990838f1cc5162106),(285,p 0x192d6a26420e3c73142908)] ?_
  decide +kernel

theorem step11630 : Forces 16 158 13 [1,3,12,0,6,0,8,0,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step17066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17067⟩, True.intro⟩, step17068⟩, True.intro⟩, step17069⟩, True.intro⟩, True.intro⟩, step17070⟩, True.intro⟩, step17071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11631 : Forces 16 158 13 [1,3,0,12,6,0,8,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11632 : Forces 16 158 13 [1,3,0,0,6,12,8,0,10,9,0,11,0,5,2] [] Required := by
  refine priced 9999 [(213,p 0x1f3dac3e7ad43d692e5a0e29061482913c718838c2),(425,p 0x1f3dac3e7ad431692e5a0e290612828f34618830c2),(426,p 0xf9ad60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step11633 : Forces 16 158 13 [1,3,0,0,6,0,8,12,10,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(312,p 0x1f3dac3e6ad4316916b40b59ca92628f34518828c2),(1,p 0x1f3dac3e6ad4316916b40b59ca92628f2c518828c2),(312,p 0xf9ed61f356a18b48b5a0990628f2c518828c2),(313,p 0x7cf6b0c98b50b5a4890628b2c418820c2),(312,p 0x7cf6b0c96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step11634 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,9,12,11,0,5,2] [] Required := by
  refine priced 9998 [(128,p 0x1f3dac1ed58f6a86b525cb41ca94628f3c618830c2),(128,p 0x1f3dac1ed58f6a86b525cb41ca92628f34618830c2),(257,p 0xf9ed60f6ac6b545ca41c992628f34518828c2),(128,p 0x7cf6b07b565ca41c890628d2c518828c2),(256,p 0x7cf6b0735654a41c890628d2c518828c2),(129,p 0x3e6b584c841c78c628b1c318818c2),(128,p 0x7b5a21081a318a1c318818c2)] ?_
  decide +kernel

theorem step11635 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,9,0,11,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step6240 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step11629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11630⟩, step11631⟩, True.intro⟩, step11632⟩, True.intro⟩, step11633⟩, True.intro⟩, True.intro⟩, step11634⟩, True.intro⟩, step11635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11636 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,9,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11637 : Forces 16 158 13 [1,3,12,0,6,0,8,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11638 : Forces 16 158 13 [1,3,0,12,6,0,8,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 12 15 18 ?_
  decide +kernel

theorem step11639 : Forces 16 158 13 [1,3,0,0,6,12,8,0,10,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step11640 : Forces 16 158 13 [1,3,0,0,6,0,8,12,10,9,0,0,11,5,2] [] Required := by
  refine priced 10000 [(78,p 0xfbe7ad4356918b40b59ca9462913c618830c2),(428,p 0xfbe6ad4316916b40b59c992628f2c518828c2),(194,p 0x7db316a16b48b5a0990628d2c518828c2),(545,p 0x3ec96b50b5a488e628b24418820c2),(39,p 0x195cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step17072 : Forces 16 158 14 [1,3,0,0,6,0,8,0,10,9,12,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17073 : Forces 16 158 14 [1,3,13,0,6,0,8,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17074 : Forces 16 158 14 [1,3,0,13,6,0,8,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17075 : Forces 16 158 14 [1,3,0,0,6,13,8,0,10,9,12,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step17076 : Forces 16 158 14 [1,3,0,0,6,0,8,13,10,9,12,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step17077 : Forces 16 158 14 [1,3,0,0,6,0,8,0,10,9,12,13,11,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step11641 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step17072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17073⟩, step17074⟩, True.intro⟩, step17075⟩, True.intro⟩, step17076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11642 : Forces 16 158 13 [1,3,0,0,6,0,8,0,10,9,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6241 : Forces 16 158 12 [1,3,0,0,6,0,8,0,10,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step11636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11637⟩, step11638⟩, True.intro⟩, step11639⟩, True.intro⟩, step11640⟩, True.intro⟩, True.intro⟩, step11641⟩, step11642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2765 : Forces 16 158 11 [1,3,0,0,6,0,8,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6235⟩, step6236⟩, True.intro⟩, step6237⟩, True.intro⟩, step6238⟩, True.intro⟩, True.intro⟩, step6239⟩, step6240⟩, step6241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2766 : Forces 16 158 11 [1,3,0,0,6,0,8,0,0,9,10,0,0,5,2] [] Required := by
  refine priced 9996 [(202,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(370,p 0x7df3d8b1ec5195cb41c992628f34618830c2),(202,p 0x7df3d8b1ac5195cb41c990628f2c518828c2),(202,p 0xf98c61544841c68c628b1c318818c2),(68,p 0x3e631855121070c63091c318818c2),(67,p 0xf98c61321080c63091c318818c2),(101,p 0x35ad2642101c318818c2)] ?_
  decide +kernel

end Pure16L158
