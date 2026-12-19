import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8871 : Forces 16 158 12 [1,3,0,0,8,0,9,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14749 : Forces 16 158 13 [1,3,11,0,8,0,9,0,10,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step14750 : Forces 16 158 13 [1,3,11,12,8,0,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step14751 : Forces 16 158 13 [1,3,11,0,8,12,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1f7df3d6a18b4992d0714830a41488e41872083902),(435,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(652,p 0x3ec96b5884202108),(218,p 0x6cc6304210)] ?_
  decide +kernel

theorem step14752 : Forces 16 158 13 [1,3,11,0,8,0,9,12,10,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14753 : Forces 16 158 13 [1,3,11,0,8,0,9,0,10,6,12,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x1f7cf62c7b143d89325a0e5ca31488e41872083902),(286,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(238,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step14754 : Forces 16 158 13 [1,3,11,0,8,0,9,0,10,6,0,12,0,5,2] [] Required := by
  refine priced 10002 [(331,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(199,p 0x1f3dac3662d431692a520e44731468a41852082902),(265,p 0x1f3dac3262d42d692a520e44731458a41842082102),(265,p 0x1f3dac3262d42d692a4a0e3c731458841842082102),(463,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step14755 : Forces 16 158 13 [1,3,11,0,8,0,9,0,10,6,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step8872 : Forces 16 158 12 [1,3,11,0,8,0,9,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14750⟩, True.intro⟩, step14751⟩, True.intro⟩, step14752⟩, True.intro⟩, True.intro⟩, step14753⟩, step14754⟩, step14755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8873 : Forces 16 158 12 [1,3,0,11,8,0,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(51,p 0x3efbe7ad43d6936620e5ca31449883c718838c2),(25,p 0x3efbe7ad435692e5a0e54a31441883c718838c2),(76,p 0x3efbe6ad431692e5a0e4c8314398834518828c2),(559,p 0x3efbe6ad431692e520e4c8314398834518828c2),(76,p 0x3efba62d431692e520e4c831439882c518828c2),(203,p 0x3efb25ad42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step8874 : Forces 16 158 12 [1,3,0,0,8,11,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(267,p 0x3efbe7ad43d69325a0e29061482933c718838c2),(266,p 0x3efbe7ad431692e5a0e290612828f34618830c2),(267,p 0x1f7d92d6a16b495250710830b24418820c2),(400,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step8875 : Forces 16 158 12 [1,3,0,0,8,0,9,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(85,p 0x3efbe72d4316918b40b59ca92628f34518828c2),(254,p 0x1f7d9316a16b48b5a088e628b2c518828c2),(452,p 0xfbec96b50b5a488e628b24418820c2),(28,p 0x1f6572d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step8876 : Forces 16 158 12 [1,3,0,0,8,0,9,0,10,6,11,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(286,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(238,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step14756 : Forces 16 158 13 [1,3,0,0,8,0,9,0,10,6,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14757 : Forces 16 158 13 [1,3,12,0,8,0,9,0,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step14758 : Forces 16 158 13 [1,3,0,12,8,0,9,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(257,p 0x1f3dac3662d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step14759 : Forces 16 158 13 [1,3,0,0,8,12,9,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(371,p 0x1f3dac3a62d431692a520e250610828d2c518828c2),(370,p 0x3e6b582d6b1284091c318818c2)] ?_
  decide +kernel

theorem step14760 : Forces 16 158 13 [1,3,0,0,8,0,9,12,10,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(76,p 0x1f3dac3e7ad43d691ab40c59cb9462933c718838c2),(227,p 0x1f3dac3e6ad4316918b40b59ca92628f2c518828c2),(455,p 0xf9ed61b316a18b48b5a0990628d2c518828c2),(454,p 0x7cf6b0c96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step14761 : Forces 16 158 13 [1,3,0,0,8,0,9,0,10,6,12,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(4,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(4,p 0x3e7b5854941c88e628b24418820c2),(2,p 0x7b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step18843 : Forces 16 158 14 [1,3,0,0,8,0,9,0,10,6,0,11,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0x7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7cd5a862d25ca41c990628f34518828c2),(4,p 0x64b5a85ad254941c88e628b24418820c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step18844 : Forces 16 158 14 [1,3,13,0,8,0,9,0,10,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 12 14 17 ?_
  decide +kernel

theorem step18845 : Forces 16 158 14 [1,3,0,13,8,0,9,0,10,6,0,11,12,5,2] [] Required := by
  refine priced 10003 [(526,p 0x3e6ad431692e520e4c8314398834518828c2),(527,p 0x3e62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step18846 : Forces 16 158 14 [1,3,0,0,8,13,9,0,10,6,0,11,12,5,2] [] Required := by
  refine collision 4 7 11 15 30 ?_
  decide +kernel

theorem step18847 : Forces 16 158 14 [1,3,0,0,8,0,9,13,10,6,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 13 23 ?_
  decide +kernel

theorem step18848 : Forces 16 158 14 [1,3,0,0,8,0,9,0,10,6,13,11,12,5,2] [] Required := by
  refine collision 9 11 12 15 19 ?_
  decide +kernel

theorem step14762 : Forces 16 158 13 [1,3,0,0,8,0,9,0,10,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step18843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18844⟩, step18845⟩, True.intro⟩, step18846⟩, True.intro⟩, step18847⟩, True.intro⟩, True.intro⟩, step18848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8877 : Forces 16 158 12 [1,3,0,0,8,0,9,0,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step14756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14757⟩, step14758⟩, True.intro⟩, step14759⟩, True.intro⟩, step14760⟩, True.intro⟩, True.intro⟩, step14761⟩, True.intro⟩, step14762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8878 : Forces 16 158 12 [1,3,0,0,8,0,9,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 14 16 ?_
  decide +kernel

theorem step4088 : Forces 16 158 11 [1,3,0,0,8,0,9,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8872⟩, step8873⟩, True.intro⟩, step8874⟩, True.intro⟩, step8875⟩, True.intro⟩, True.intro⟩, step8876⟩, step8877⟩, step8878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4089 : Forces 16 158 11 [1,3,0,0,8,0,9,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(517,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(119,p 0x7df3d8b1ac5195cb41c990628f34518828c2),(40,p 0x7df3d8b1ac5195ca41c990628f34518828c2),(79,p 0x7df3d8b1ac5195ca41c890628d2c518828c2),(40,p 0x7df358b18c5175ca41c88e628d2c518828c2),(80,p 0x3e631855321070c630b1c318818c2),(298,p 0xf98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step8879 : Forces 16 158 12 [1,3,0,0,8,0,9,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(4,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51754941c88e628b24418820c2),(2,p 0x3dad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step14763 : Forces 16 158 13 [1,3,11,0,8,0,9,0,0,6,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step14764 : Forces 16 158 13 [1,3,11,12,8,0,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step14765 : Forces 16 158 13 [1,3,11,0,8,12,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x1f3dac3e7ad46572d0714830941478e41862083102),(363,p 0x1f3dac3e7ad4657290714830941478c41862083102),(182,p 0x1f35ac16b59544841c2108),(546,p 0x35ad264210)] ?_
  decide +kernel

theorem step18849 : Forces 16 158 14 [1,3,11,0,8,0,9,12,0,6,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18850 : Forces 16 158 14 [1,3,11,13,8,0,9,12,0,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step18851 : Forces 16 158 14 [1,3,11,0,8,13,9,12,0,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18852 : Forces 16 158 14 [1,3,11,0,8,0,9,12,13,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step18853 : Forces 16 158 14 [1,3,11,0,8,0,9,12,0,6,13,10,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0xf9ed60f6ac7b5464c4a05a4e54831478e41862083102),(334,p 0xf9ed60f6ac7b5464b4a0524e4c831478c41852082902),(333,p 0x3e7b585ca4a04a4e44731458841842082102),(333,p 0x94a4318c)] ?_
  decide +kernel

theorem step18854 : Forces 16 158 14 [1,3,11,0,8,0,9,12,0,6,0,10,13,5,2] [] Required := by
  refine priced 10001 [(476,p 0x3e7ad464b4a0524e54831478c41852082902),(953,p 0x3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step14766 : Forces 16 158 13 [1,3,11,0,8,0,9,12,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step18849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18850⟩, True.intro⟩, step18851⟩, True.intro⟩, True.intro⟩, step18852⟩, True.intro⟩, step18853⟩, True.intro⟩, step18854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18855 : Forces 16 158 14 [1,3,11,0,8,0,9,0,12,6,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step18856 : Forces 16 158 14 [1,3,11,13,8,0,9,0,12,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step18857 : Forces 16 158 14 [1,3,11,0,8,13,9,0,12,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0xf9ed61f3d6a1ab4992d0714830a41488e41872083902),(208,p 0xf9ed61f3d6a1ab4992d0714830a41478e41862083102),(208,p 0xd6b44210),(1667,p 0x6b5a)] ?_
  decide +kernel

theorem step18858 : Forces 16 158 14 [1,3,11,0,8,0,9,13,12,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step18859 : Forces 16 158 14 [1,3,11,0,8,0,9,0,12,6,13,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step18860 : Forces 16 158 14 [1,3,11,0,8,0,9,0,12,6,0,10,13,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step14767 : Forces 16 158 13 [1,3,11,0,8,0,9,0,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step18855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18856⟩, True.intro⟩, step18857⟩, True.intro⟩, step18858⟩, True.intro⟩, True.intro⟩, step18859⟩, True.intro⟩, step18860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14768 : Forces 16 158 13 [1,3,11,0,8,0,9,0,0,6,12,10,0,5,2] [] Required := by
  refine priced 9998 [(34,p 0x1f3dac1ed58f6a8db25a0e54931478c41862083102),(478,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(34,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(102,p 0x1f3dac1ed58f6a8cae520e4c831478c41852082902),(35,p 0x1f3dac1ed58f6a8cae520e4c831468a41852082902),(34,p 0x1f3dac1ed58f6a8cae520e44831468a41852082902),(136,p 0x1f3dac1ed58d6a8cae520e44831468a41852082902)] ?_
  decide +kernel

theorem step14769 : Forces 16 158 13 [1,3,11,0,8,0,9,0,0,6,0,10,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x7cd5a8baa520e44831468a41852082902),(2,p 0x64c5a8aaa420e3c731458841842082102),(1,p 0x5cb5a8aa2420e3c63142108),(1,p 0x5ad6548420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step8880 : Forces 16 158 12 [1,3,11,0,8,0,9,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step14763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14764⟩, True.intro⟩, step14765⟩, True.intro⟩, step14766⟩, step14767⟩, True.intro⟩, step14768⟩, True.intro⟩, step14769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8881 : Forces 16 158 12 [1,3,0,11,8,0,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x3e7b587cd5a8cae520e4c8314398834518828c2),(1,p 0x3e7b5864c5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8882 : Forces 16 158 12 [1,3,0,0,8,11,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3e7b587cf5a8db25a0e29061482913c718838c2),(322,p 0x3e7b587cf5a8cae520e290612828f34618830c2),(323,p 0xf9ed6172d6a2a99083891c318818c2)] ?_
  decide +kernel

theorem step14770 : Forces 16 158 13 [1,3,0,0,8,0,9,11,0,6,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8c96940b49ca92628f34618830c2),(4,p 0x3e7b587cd5a8c96940a49c990628f34518828c2),(4,p 0x3e7b5864b5a8b94940949c88e628b24418820c2),(2,p 0xf6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step18861 : Forces 16 158 14 [1,3,12,0,8,0,9,11,0,6,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18862 : Forces 16 158 14 [1,3,12,13,8,0,9,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step18863 : Forces 16 158 14 [1,3,12,0,8,13,9,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 10004 [(278,p 0xf9ed61f3d6a3262502d2714930a49488e41862083102),(278,p 0xf9ed61f3d6a325a50292714930949478c41862083102),(277,p 0x3e7b5864c5a8a94940949c58841842082102),(278,p 0x7cf6b0c98b5152928162106)] ?_
  decide +kernel

theorem step18864 : Forces 16 158 14 [1,3,12,0,8,0,9,11,13,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(119,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(475,p 0x3e7b586cc5a85ad244831468a41852082902),(208,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step18865 : Forces 16 158 14 [1,3,12,0,8,0,9,11,0,6,13,10,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0xf9ed60f6ac7b5464c4a05a4e54831478e41862083102),(334,p 0xf9ed60f6ac7b5464b4a0524e4c831478c41852082902),(333,p 0x3e7b585ca4a04a4e44731458841842082102),(333,p 0x94a4318c)] ?_
  decide +kernel

theorem step18866 : Forces 16 158 14 [1,3,12,0,8,0,9,11,0,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 12 15 20 ?_
  decide +kernel

theorem step14771 : Forces 16 158 13 [1,3,12,0,8,0,9,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step18861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18862⟩, True.intro⟩, step18863⟩, True.intro⟩, True.intro⟩, step18864⟩, True.intro⟩, step18865⟩, True.intro⟩, step18866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14772 : Forces 16 158 13 [1,3,0,12,8,0,9,11,0,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step14773 : Forces 16 158 13 [1,3,0,0,8,12,9,11,0,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step14774 : Forces 16 158 13 [1,3,0,0,8,0,9,11,12,6,0,10,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1f3dac3e7ad4356918b40b59ca94629134618830c2),(769,p 0x7cf6b0c98b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step14775 : Forces 16 158 13 [1,3,0,0,8,0,9,11,0,6,12,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed58f6a8c96940b49ca92628f34618830c2),(4,p 0x1f3dac1ed58d6a8c96940a49c990628f34518828c2),(4,p 0x7cf6b0b94940949c88e628b24418820c2),(2,p 0x7b5a25290c63091c318818c2)] ?_
  decide +kernel

theorem step14776 : Forces 16 158 13 [1,3,0,0,8,0,9,11,0,6,0,10,12,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step8883 : Forces 16 158 12 [1,3,0,0,8,0,9,11,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step14770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14771⟩, step14772⟩, True.intro⟩, step14773⟩, True.intro⟩, True.intro⟩, step14774⟩, True.intro⟩, step14775⟩, True.intro⟩, step14776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14777 : Forces 16 158 13 [1,3,0,0,8,0,9,0,11,6,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step18867 : Forces 16 158 14 [1,3,12,0,8,0,9,0,11,6,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step18868 : Forces 16 158 14 [1,3,12,13,8,0,9,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step18869 : Forces 16 158 14 [1,3,12,0,8,13,9,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(503,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(126,p 0x7cf6b0c98b50b5a4a94838841868a41852082902),(314,p 0x3dad16b5884202108),(755,p 0xd6b44210)] ?_
  decide +kernel

theorem step18870 : Forces 16 158 14 [1,3,12,0,8,0,9,13,11,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(119,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(475,p 0x3e7b586cc5a85ad244831468a41852082902),(208,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step18871 : Forces 16 158 14 [1,3,12,0,8,0,9,0,11,6,13,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step18872 : Forces 16 158 14 [1,3,12,0,8,0,9,0,11,6,0,10,13,5,2] [] Required := by
  refine priced 11 [(2,p 0x3262d42d692a4a0e3c731458841842082102),(1,p 0xb5ac42103c63142108)] ?_
  decide +kernel

theorem step14778 : Forces 16 158 13 [1,3,12,0,8,0,9,0,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step18867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18868⟩, True.intro⟩, step18869⟩, True.intro⟩, step18870⟩, True.intro⟩, True.intro⟩, step18871⟩, True.intro⟩, step18872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14779 : Forces 16 158 13 [1,3,0,12,8,0,9,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(257,p 0x1f3dac3662d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step14780 : Forces 16 158 13 [1,3,0,0,8,12,9,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(533,p 0x1f3dac3e7ad43969325a0e29061482913c718838c2),(134,p 0xf9ed6192d6a16b495250710830b24418820c2),(133,p 0xf9ad60b5ac99083891c318818c2),(133,p 0x7b5a2d6b1084091c318818c2),(134,p 0x1ed68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step14781 : Forces 16 158 13 [1,3,0,0,8,0,9,12,11,6,0,10,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1f3dac3e7ad4356918b40b59ca94629134618830c2),(769,p 0x7cf6b0c98b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step14782 : Forces 16 158 13 [1,3,0,0,8,0,9,0,11,6,12,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(4,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(4,p 0x3e7b5854941c88e628b24418820c2),(2,p 0x7b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step14783 : Forces 16 158 13 [1,3,0,0,8,0,9,0,11,6,0,10,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step8884 : Forces 16 158 12 [1,3,0,0,8,0,9,0,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step14777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14778⟩, step14779⟩, True.intro⟩, step14780⟩, True.intro⟩, step14781⟩, True.intro⟩, True.intro⟩, step14782⟩, True.intro⟩, step14783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8885 : Forces 16 158 12 [1,3,0,0,8,0,9,0,0,6,11,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5195cb41ca92628f34618830c2),(4,p 0x3e7b583dab1ad5195ca41c990628f34518828c2),(4,p 0xf9ed61754941c88e628b24418820c2),(2,p 0x1ed69321080c63091c318818c2)] ?_
  decide +kernel

theorem step8886 : Forces 16 158 12 [1,3,0,0,8,0,9,0,0,6,0,10,11,5,2] [] Required := by
  refine priced 10002 [(108,p 0xf9eb5195ca41c990628f2c518828c2),(430,p 0xf9ab51954a41c990628f2c518828c2),(107,p 0xf9ab51954a41c990628d2c518828c2),(36,p 0xd98b51754a41c88e628d2c518828c2),(287,p 0xd98b51754a41c88e628d2c418820c2),(36,p 0xd98b51754941c88e628d2c418820c2),(537,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4090 : Forces 16 158 11 [1,3,0,0,8,0,9,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step8879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8880⟩, step8881⟩, True.intro⟩, step8882⟩, True.intro⟩, step8883⟩, step8884⟩, True.intro⟩, step8885⟩, True.intro⟩, step8886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8887 : Forces 16 158 12 [1,3,0,0,8,0,9,0,0,6,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step8888 : Forces 16 158 12 [1,3,11,0,8,0,9,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step8889 : Forces 16 158 12 [1,3,0,11,8,0,9,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 10000 [(143,p 0x1f7cf5a8cae5a0e549314418834618830c2),(571,p 0x1f7cd5a8cae520e4c8314398834518828c2),(143,p 0x1f6cc5a8bae520e44831439882c518828c2),(143,p 0x1f64c5a8baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step8890 : Forces 16 158 12 [1,3,0,0,8,11,9,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(222,p 0x1f7cf5a8eae5a0e29061482913c718838c2),(222,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(223,p 0x1f7cf5a8cae520e290612828f34618830c2),(444,p 0x1b2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step14784 : Forces 16 158 13 [1,3,0,0,8,0,9,11,0,6,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14785 : Forces 16 158 13 [1,3,12,0,8,0,9,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14786 : Forces 16 158 13 [1,3,0,12,8,0,9,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step14787 : Forces 16 158 13 [1,3,0,0,8,12,9,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step14788 : Forces 16 158 13 [1,3,0,0,8,0,9,11,12,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(185,p 0xfbe7ad4356918b40b59ca94629134618830c2),(185,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(371,p 0x7db316a16b48b5a0890628d2c518828c2),(370,p 0x3ec96b50b5a488e628b24418820c2),(185,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14789 : Forces 16 158 13 [1,3,0,0,8,0,9,11,0,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(489,p 0xf9ec58f628c96940b49ca92629134618830c2),(111,p 0xf9ec58f628c96940b49c990628f2c518828c2),(122,p 0xf9ec58e628b96940a49c890628d2c518828c2),(45,p 0xf9ac58c628b96940a49c88e628d2c518828c2),(544,p 0x631829290c63091c318818c2)] ?_
  decide +kernel

theorem step14790 : Forces 16 158 13 [1,3,0,0,8,0,9,11,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step8891 : Forces 16 158 12 [1,3,0,0,8,0,9,11,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step14784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14785⟩, step14786⟩, True.intro⟩, step14787⟩, True.intro⟩, True.intro⟩, step14788⟩, True.intro⟩, step14789⟩, step14790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8892 : Forces 16 158 12 [1,3,0,0,8,0,9,0,11,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step8893 : Forces 16 158 12 [1,3,0,0,8,0,9,0,0,6,11,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step8894 : Forces 16 158 12 [1,3,0,0,8,0,9,0,0,6,0,11,10,5,2] [] Required := by
  refine priced 10002 [(108,p 0xf9eb5195ca41c990628f2c518828c2),(430,p 0xf9ab51954a41c990628f2c518828c2),(107,p 0xf9ab51954a41c990628d2c518828c2),(36,p 0xd98b51754a41c88e628d2c518828c2),(287,p 0xd98b51754a41c88e628d2c418820c2),(36,p 0xd98b51754941c88e628d2c418820c2),(537,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4091 : Forces 16 158 11 [1,3,0,0,8,0,9,0,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step8887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8888⟩, step8889⟩, True.intro⟩, step8890⟩, True.intro⟩, step8891⟩, step8892⟩, True.intro⟩, step8893⟩, step8894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
