import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7511 : Forces 16 158 12 [1,3,0,0,9,0,6,0,0,8,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(4,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51754941c88e628b24418820c2),(2,p 0x3dad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step13101 : Forces 16 158 13 [1,3,11,0,9,0,6,0,0,8,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step13102 : Forces 16 158 13 [1,3,11,12,9,0,6,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step13103 : Forces 16 158 13 [1,3,11,0,9,12,6,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 10007 [(370,p 0x1f3dac3e7ad46d92d0714830a41488e41872083902),(186,p 0x1f3dac3e7ad4657290714830941488e41872083902),(555,p 0x7cd6b0c96b51544841c2108),(556,p 0x35ad264210),(185,p 0xd6b44a52)] ?_
  decide +kernel

theorem step17983 : Forces 16 158 14 [1,3,11,0,9,0,6,12,0,8,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step17984 : Forces 16 158 14 [1,3,11,13,9,0,6,12,0,8,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step17985 : Forces 16 158 14 [1,3,11,0,9,13,6,12,0,8,0,10,0,5,2] [] Required := by
  refine priced 10001 [(469,p 0xf9ed61f3d6a3262502d2714930a49488e41872083902),(156,p 0xf9ed61f3d6a325a502d2714930949478c41862083102),(781,p 0x1ed68b5ac4a52),(157,p 0xd6b44a52)] ?_
  decide +kernel

theorem step17986 : Forces 16 158 14 [1,3,11,0,9,0,6,12,13,8,0,10,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17987 : Forces 16 158 14 [1,3,11,0,9,0,6,12,0,8,13,10,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0xf9ed60f6ac7b5464c4a05a4e54831478e41862083102),(334,p 0xf9ed60f6ac7b5464b4a0524e4c831478c41852082902),(333,p 0x3e7b585ca4a04a4e44731458841842082102),(333,p 0x94a4318c)] ?_
  decide +kernel

theorem step17988 : Forces 16 158 14 [1,3,11,0,9,0,6,12,0,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 12 14 18 ?_
  decide +kernel

theorem step13104 : Forces 16 158 13 [1,3,11,0,9,0,6,12,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17984⟩, True.intro⟩, step17985⟩, True.intro⟩, True.intro⟩, step17986⟩, True.intro⟩, step17987⟩, True.intro⟩, step17988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17989 : Forces 16 158 14 [1,3,11,0,9,0,6,0,12,8,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17990 : Forces 16 158 14 [1,3,11,13,9,0,6,0,12,8,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17991 : Forces 16 158 14 [1,3,11,0,9,13,6,0,12,8,0,10,0,5,2] [] Required := by
  refine priced 10007 [(278,p 0xf9ed61f3d6a1eb499310714830a41488e41872083902),(278,p 0xf9ed61f3d6a1ab4972d0714830a41488e41872083902),(555,p 0x7cd6b05ad644841c2108)] ?_
  decide +kernel

theorem step17992 : Forces 16 158 14 [1,3,11,0,9,0,6,13,12,8,0,10,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17993 : Forces 16 158 14 [1,3,11,0,9,0,6,0,12,8,13,10,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step17994 : Forces 16 158 14 [1,3,11,0,9,0,6,0,12,8,0,10,13,5,2] [] Required := by
  refine collision 8 10 12 15 20 ?_
  decide +kernel

theorem step13105 : Forces 16 158 13 [1,3,11,0,9,0,6,0,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17990⟩, True.intro⟩, step17991⟩, True.intro⟩, step17992⟩, True.intro⟩, True.intro⟩, step17993⟩, True.intro⟩, step17994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13106 : Forces 16 158 13 [1,3,11,0,9,0,6,0,0,8,12,10,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(217,p 0x1f3dac1ed58f6a8cae520e4c831478c41852082902),(218,p 0x1f3dac1ed58d6a8cae520e4c831468a41852082902)] ?_
  decide +kernel

theorem step13107 : Forces 16 158 13 [1,3,11,0,9,0,6,0,0,8,0,10,12,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cd5a8baa520e44831468a41852082902),(1,p 0xb5acaa2420e3c63142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step7512 : Forces 16 158 12 [1,3,11,0,9,0,6,0,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13102⟩, True.intro⟩, step13103⟩, True.intro⟩, step13104⟩, step13105⟩, True.intro⟩, step13106⟩, True.intro⟩, step13107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7513 : Forces 16 158 12 [1,3,0,11,9,0,6,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(847,p 0x3e7b587cd5a8cae520e4c8314398834518828c2),(170,p 0x3e7b5864c5a8aaa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7514 : Forces 16 158 12 [1,3,0,0,9,11,6,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(185,p 0x3e7b587cf5a8db25a0e29061482913c718838c2),(463,p 0x3e7b587cf5a8cae5a0e290612828f34618830c2),(93,p 0x3e6b582d6b2a990838b1c318818c2),(185,p 0x3e6b582d6b2a890838b1c318818c2),(93,p 0x3e6b582d6b2a89083891c318818c2),(185,p 0x1ed68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step7515 : Forces 16 158 12 [1,3,0,0,9,0,6,11,0,8,0,10,0,5,2] [] Required := by
  refine priced 9996 [(163,p 0x3e7b587cf5a8c98940b49ca9262913c618830c2),(425,p 0x3e7b587cd5a8c96940a49c990628f2c518828c2),(33,p 0x3e7b586cc5a8b94940a49c890628d2c518828c2),(229,p 0x3e7b586cc5a8b94940a49c890628b2c418820c2),(326,p 0x3e7b5864c5a8a94940949c890628b24418820c2)] ?_
  decide +kernel

theorem step13108 : Forces 16 158 13 [1,3,0,0,9,0,6,0,11,8,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17995 : Forces 16 158 14 [1,3,12,0,9,0,6,0,11,8,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17996 : Forces 16 158 14 [1,3,12,13,9,0,6,0,11,8,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17997 : Forces 16 158 14 [1,3,12,0,9,13,6,0,11,8,0,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17998 : Forces 16 158 14 [1,3,12,0,9,0,6,13,11,8,0,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17999 : Forces 16 158 14 [1,3,12,0,9,0,6,0,11,8,13,10,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step18000 : Forces 16 158 14 [1,3,12,0,9,0,6,0,11,8,0,10,13,5,2] [] Required := by
  refine priced 9999 [(571,p 0x3e6ad431692a520e4c831468a41852082902),(286,p 0x3662d42d692a520e44831468a41852082902),(572,p 0x64b5a8990838f1cc5162106),(285,p 0x192d6a26420e3c73142908)] ?_
  decide +kernel

theorem step13109 : Forces 16 158 13 [1,3,12,0,9,0,6,0,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17996⟩, True.intro⟩, step17997⟩, True.intro⟩, step17998⟩, True.intro⟩, True.intro⟩, step17999⟩, True.intro⟩, step18000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13110 : Forces 16 158 13 [1,3,0,12,9,0,6,0,11,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(831,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(66,p 0x1f3dac325ad42d692a520e4c831439882c518828c2),(33,p 0x1f3dac325ad42d692a520e4c831439882c418820c2),(67,p 0x1f3dac325ad42d692a4a0e44731439882c418820c2),(66,p 0x7cf6b0c96b515250722398a24418820c2)] ?_
  decide +kernel

theorem step13111 : Forces 16 158 13 [1,3,0,0,9,12,6,0,11,8,0,10,0,5,2] [] Required := by
  refine priced 2501 [(125,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(14,p 0x1f3dac3e6ad431692e520e290612828f34618830c2),(97,p 0xf9cd60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step13112 : Forces 16 158 13 [1,3,0,0,9,0,6,12,11,8,0,10,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step13113 : Forces 16 158 13 [1,3,0,0,9,0,6,0,11,8,12,10,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x1f3dac1ed58f6a87b5264c41ca92628f34618830c2),(257,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(85,p 0xf9ed60f6ac7b545cb41ca92628f34518828c2),(342,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(86,p 0xf9ed60f6ac6b545ca41c990628f2c518828c2),(342,p 0xd6b418c6)] ?_
  decide +kernel

theorem step13114 : Forces 16 158 13 [1,3,0,0,9,0,6,0,11,8,0,10,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step7516 : Forces 16 158 12 [1,3,0,0,9,0,6,0,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13109⟩, step13110⟩, True.intro⟩, step13111⟩, True.intro⟩, step13112⟩, True.intro⟩, True.intro⟩, step13113⟩, True.intro⟩, step13114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7517 : Forces 16 158 12 [1,3,0,0,9,0,6,0,0,8,11,10,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3e7b583dab1ed5195cb41ca92628f3c618830c2),(400,p 0x3e7b583dab1ad5195ca41c990628f2c518828c2),(133,p 0xf9ed61754941c88e628b2c418820c2),(133,p 0xf9ed61754941c88e628b24418820c2),(134,p 0xf9ed6174c941c88e628b24418820c2),(133,p 0x1ed69544841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7518 : Forces 16 158 12 [1,3,0,0,9,0,6,0,0,8,0,10,11,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3379 : Forces 16 158 11 [1,3,0,0,9,0,6,0,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step7511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7512⟩, step7513⟩, True.intro⟩, step7514⟩, True.intro⟩, step7515⟩, step7516⟩, True.intro⟩, step7517⟩, True.intro⟩, step7518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7519 : Forces 16 158 12 [1,3,0,0,9,0,6,0,0,8,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step7520 : Forces 16 158 12 [1,3,11,0,9,0,6,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7521 : Forces 16 158 12 [1,3,0,11,9,0,6,0,0,8,0,0,10,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1f7cd5a8cae520e4c8314398834518828c2),(172,p 0x1f6cc5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step7522 : Forces 16 158 12 [1,3,0,0,9,11,6,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7523 : Forces 16 158 12 [1,3,0,0,9,0,6,11,0,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step13115 : Forces 16 158 13 [1,3,0,0,9,0,6,0,11,8,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13116 : Forces 16 158 13 [1,3,12,0,9,0,6,0,11,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step13117 : Forces 16 158 13 [1,3,0,12,9,0,6,0,11,8,0,0,10,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13118 : Forces 16 158 13 [1,3,0,0,9,12,6,0,11,8,0,0,10,5,2] [] Required := by
  refine priced 9997 [(256,p 0xfbe7ad43d692e5a0e29061482913c718838c2),(342,p 0xfbe7ad431692e5a0e290612828f34618830c2),(86,p 0x1f64b5a8990838b1c318818c2),(427,p 0x6cb5ac990838b1c318818c2),(171,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13119 : Forces 16 158 13 [1,3,0,0,9,0,6,12,11,8,0,0,10,5,2] [] Required := by
  refine priced 10002 [(159,p 0xfbe7ad4356916b40b59ca92628f34618830c2),(158,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(318,p 0xfba62d42d6916b40b59c990628f2c518828c2),(635,p 0x3ec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step13120 : Forces 16 158 13 [1,3,0,0,9,0,6,0,11,8,12,0,10,5,2] [] Required := by
  refine priced 9999 [(357,p 0xf9ec58f6286b125cb41ca92628f3c618830c2),(357,p 0xf9ec58e62863125cb41c990628f2c518828c2),(715,p 0x18c61121070e630b1c318818c2)] ?_
  decide +kernel

theorem step13121 : Forces 16 158 13 [1,3,0,0,9,0,6,0,11,8,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7524 : Forces 16 158 12 [1,3,0,0,9,0,6,0,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13116⟩, step13117⟩, True.intro⟩, step13118⟩, True.intro⟩, step13119⟩, True.intro⟩, True.intro⟩, step13120⟩, step13121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7525 : Forces 16 158 12 [1,3,0,0,9,0,6,0,0,8,11,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(834,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7526 : Forces 16 158 12 [1,3,0,0,9,0,6,0,0,8,0,11,10,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3380 : Forces 16 158 11 [1,3,0,0,9,0,6,0,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7520⟩, step7521⟩, True.intro⟩, step7522⟩, True.intro⟩, step7523⟩, step7524⟩, True.intro⟩, step7525⟩, step7526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3381 : Forces 16 158 11 [1,3,0,0,0,9,6,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41c520c4cf34618830c2),(4,p 0xfbef9ab5195ca41c4a0c44f34518828c2),(4,p 0xfbec96b51754941c420c3cb24418820c2),(2,p 0x7d92d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step3382 : Forces 16 158 11 [1,3,10,0,0,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(189,p 0x7df7cf5a8cae5a0e29062678e41872083902),(188,p 0x7df7cf5a8cae5a0e29062278e41872083902),(755,p 0x7df64c5a8baa4a0e21061e58841842082102),(189,p 0x3ecae5ad455121071a2108),(377,p 0xdb25ad64c8420294a)] ?_
  decide +kernel

theorem step3383 : Forces 16 158 11 [1,3,0,10,0,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(134,p 0x7df7cf5a8fb25a0e2d062641483c718838c2),(268,p 0x7df7cf5a8cae5a0e29062241483c618830c2),(336,p 0x7df6cc5a8baa4a0e21061e314824418820c2),(344,p 0x7df64b5a8baa4a0e21061e314824418820c2),(39,p 0x7db64b5a8ba64a0e21061a294824418820c2),(48,p 0xfb2b96b51544841c294a24318818c2),(57,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step3384 : Forces 16 158 11 [1,3,0,0,10,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(34,p 0x7df7cf5a8fb2620e2d061482913c718838c2),(303,p 0x7df7cf5a8db25a0e29061482913c718838c2),(269,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(67,p 0x3efb25ad4555250710830b1c318818c2),(135,p 0x7df2d6b2a890838b1c318818c2),(370,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step3385 : Forces 16 158 11 [1,3,0,0,0,9,6,10,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(279,p 0x7df7cf5a8c98940b49c5a4c4d13c618830c2),(69,p 0x7df7cf5a8c96940b49c524c4d134618830c2),(70,p 0x7df7cf5a8c96940b49c524c45134618830c2),(70,p 0x7df7cf5a8c96940a49c524c45134618830c2),(139,p 0x7df74c5a8b94940a49c4a4c44d24418820c2),(140,p 0x3efb262d45ca4a04a4e3cb24418820c2),(69,p 0x3efb262d454a4a04a4e3cb24418820c2),(140,p 0x3efb25ad454a4a04a4e3cb24418820c2),(313,p 0x1f64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step3386 : Forces 16 158 11 [1,3,0,0,0,9,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 99 [(2,p 0x7df7cf5a87ad264c41c5a0c5513c718838c2),(2,p 0x7df7cf5a872d25cb41c520c4cf3c718838c2),(2,p 0x7df64c5a85ad254941c420c3cd24418820c2),(4,p 0x7df64b5a85ad254941c420c3cb24418820c2),(1,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step3387 : Forces 16 158 11 [1,3,0,0,0,9,6,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x7df3d8b1ec51f64c41c5a0c4d13c718838c2),(1,p 0x7df3d8b1ec51b64b41c5a0c4d13c718838c2),(1,p 0x7df358b18c5174c941c420c3cb24418820c2),(2,p 0x7cc6309a2420e2c91c318818c2)] ?_
  decide +kernel

theorem step3388 : Forces 16 158 11 [1,3,0,0,0,9,6,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(132,p 0x7cf6b0f9eb51f64c41c5a0c5513c718838c2),(66,p 0x7cf6b0f9eb51b5ca41c520c4cf3c618830c2),(221,p 0x7cf6b0f9eb5195ca41c520c4cf3c618830c2),(66,p 0x7cf6b0f9eb5195ca41c520c44f34618830c2),(198,p 0x7cf6b0d98b51754941c420c3cb24418820c2),(374,p 0x7cf6b0c98b51554941c420c3cb24418820c2),(22,p 0x3e6b582d6b2a42103491c318818c2)] ?_
  decide +kernel

theorem step3389 : Forces 16 158 11 [1,3,0,0,0,9,6,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 14 15 ?_
  decide +kernel

theorem step1403 : Forces 16 158 10 [1,3,0,0,0,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3382⟩, step3383⟩, step3384⟩, True.intro⟩, True.intro⟩, step3385⟩, step3386⟩, True.intro⟩, step3387⟩, step3388⟩, step3389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3390 : Forces 16 158 11 [1,3,0,0,0,0,6,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d281693954cf34618830c2),(4,p 0xfbef9ab5192d2814939344f34518828c2),(4,p 0xfbec96b51729281293913cb24418820c2),(2,p 0x7d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step3391 : Forces 16 158 11 [1,3,10,0,0,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(220,p 0x7df7cf5a8c98940b49caa688e41862083102),(110,p 0x7df7cd5a8c96940b49c9a278a41852082902),(403,p 0x7df6cc5a8b94940a49c8a258a41852082902),(256,p 0x7df64c5a8b94940a49c89e58841842082102),(110,p 0x7df64c5a8a94940949c89e58841842082102),(549,p 0xeb2b96b5094a47962108),(147,p 0x6d92d6b1a294a)] ?_
  decide +kernel

theorem step3392 : Forces 16 158 11 [1,3,0,10,0,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(186,p 0x7df7cf5a8c96940b49caa241483c618830c2),(24,p 0x7df7cf5a8c96940b49caa2414834518828c2),(489,p 0x7df7cd5a8b96940a49c9a239482c518828c2),(280,p 0x7df64c5a8b94940a49c89e314824418820c2),(70,p 0x7dd64b5a8b94940949c89a294824418820c2),(70,p 0x7db64b5a8b94940949c89a294824418820c2),(70,p 0x7db64b5a8a92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step3393 : Forces 16 158 11 [1,3,0,0,10,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(152,p 0x7df7cf5a8c98940b49ca9262913c618830c2),(76,p 0x7df7cf5a8c96940b49ca92628f34518828c2),(418,p 0x7df7cd5a8b96940a49c990628f2c518828c2),(419,p 0x7df64c5a8b94940a49c890628b2c418820c2),(190,p 0x3ecae5ad425290e63091c318818c2)] ?_
  decide +kernel

theorem step3394 : Forces 16 158 11 [1,3,0,0,0,10,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(279,p 0x7df7cf5a8c98940b49c5a4c4d13c618830c2),(69,p 0x7df7cf5a8c96940b49c524c4d134618830c2),(70,p 0x7df7cf5a8c96940b49c524c45134618830c2),(70,p 0x7df7cf5a8c96940a49c524c45134618830c2),(139,p 0x7df74c5a8b94940a49c4a4c44d24418820c2),(140,p 0x3efb262d45ca4a04a4e3cb24418820c2),(69,p 0x3efb262d454a4a04a4e3cb24418820c2),(140,p 0x3efb25ad454a4a04a4e3cb24418820c2),(313,p 0x1f64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step3395 : Forces 16 158 11 [1,3,0,0,0,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df7cf5a862d22d6816b3954cf3c618830c2),(400,p 0x3efbe6ad4316916b41344f2c518828c2),(133,p 0x1f7d92d6a16b4913cb2c418820c2),(267,p 0x1f7d92d6a16b4913cb24418820c2),(133,p 0xfb2b96b50f3491c318818c2)] ?_
  decide +kernel

theorem step3396 : Forces 16 158 11 [1,3,0,0,0,0,6,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 10001 [(107,p 0x7df3d8b1ec51931281893974d13c618830c2),(71,p 0x7df3d8b1ec5192d281693954513c618830c2),(71,p 0x7df3d8b1ec5192d2816939544f2c518828c2),(605,p 0x7df3d8b1ac5172d2816939344f2c518828c2),(36,p 0x1f64c62ca9294112c924418820c2),(427,p 0x1d318c12948f2c91c318818c2)] ?_
  decide +kernel

theorem step3397 : Forces 16 158 11 [1,3,0,0,0,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x7cf6b0f9eb51931281693954d13c618830c2),(1,p 0x7cf6b0f9eb5192d2816939544f2c518828c2),(2,p 0x7cf6b0f9ab517292814939344d2c518828c2),(2,p 0x7cf6b0c98b517292814939144b2c418820c2),(2,p 0x7cf6b0c98b51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step3398 : Forces 16 158 11 [1,3,0,0,0,0,6,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 14 15 ?_
  decide +kernel

theorem step1404 : Forces 16 158 10 [1,3,0,0,0,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3391⟩, step3392⟩, step3393⟩, step3394⟩, True.intro⟩, True.intro⟩, step3395⟩, True.intro⟩, step3396⟩, step3397⟩, step3398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3399 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,8,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4b9683954cf34618830c2),(4,p 0xfbef9ab50c5a4b94839344f34518828c2),(4,p 0xfbec96b50b5a4a9283913cb24418820c2),(2,p 0x7d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7527 : Forces 16 158 12 [1,3,10,0,0,0,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41caa678c41862083102),(4,p 0x7df7cd5a862d25ca41c9a278c41852082902),(4,p 0x7df64b5a85ad254941c89e58841842082102),(2,p 0x3ec96b5884206962108)] ?_
  decide +kernel

theorem step7528 : Forces 16 158 12 [1,3,10,11,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x3efb662d42d692a520e4cf1ca40a51852882942),(263,p 0x7df64b5a85ad254941c89e2948),(1316,p 0x7d964b5a85ad24c841c79a2948),(263,p 0x3ecae5ad421081e294a)] ?_
  decide +kernel

theorem step13122 : Forces 16 158 13 [1,3,10,0,11,0,6,0,9,8,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step13123 : Forces 16 158 13 [1,3,10,12,11,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step13124 : Forces 16 158 13 [1,3,10,0,11,12,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(308,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(307,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(308,p 0xfb25ad644841c2108),(462,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step13125 : Forces 16 158 13 [1,3,10,0,11,0,6,12,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(137,p 0x1f7df3d6a1eb48c5a062ce5ca31488e41872083902),(34,p 0x1f7dd316a18b48b5a05ace4c831478a41852082902),(343,p 0x1f7dd316a18b48b5a05ace4c831468a41852082902),(34,p 0x1f7d9316a16b48b5a05ace4c831468a41852082902),(788,p 0x7df64b5a85ad244731458841842082102),(102,p 0x5ad6)] ?_
  decide +kernel

theorem step13126 : Forces 16 158 13 [1,3,10,0,11,0,6,0,9,8,12,0,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(187,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(250,p 0xfbe6b16318a2a520e44731468a41852082902),(562,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step13127 : Forces 16 158 13 [1,3,10,0,11,0,6,0,9,8,0,12,0,5,2] [] Required := by
  refine priced 10003 [(288,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(72,p 0x1f3dac3662d431692a520e44731468a41852082902),(431,p 0x1f3dac3262d42d692a520e44731458a41842082102),(432,p 0x1f3dac3262d42d692a4a0e3c731458841842082102),(504,p 0x318c)] ?_
  decide +kernel

theorem step13128 : Forces 16 158 13 [1,3,10,0,11,0,6,0,9,8,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step7529 : Forces 16 158 12 [1,3,10,0,11,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13123⟩, True.intro⟩, step13124⟩, True.intro⟩, step13125⟩, True.intro⟩, True.intro⟩, step13126⟩, step13127⟩, step13128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7530 : Forces 16 158 12 [1,3,10,0,0,11,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step7531 : Forces 16 158 12 [1,3,10,0,0,0,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step7532 : Forces 16 158 12 [1,3,10,0,0,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(413,p 0x3ef9ec58c62863125ca41c99e68a41852082902),(331,p 0xfb663164c941c79e58841842082102),(41,p 0x3e63184c841c7962108),(372,p 0xf98c6084207962108),(248,p 0x294a)] ?_
  decide +kernel

theorem step7533 : Forces 16 158 12 [1,3,10,0,0,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x3e7b587cf5a87ad264b41caaa78e41872083902),(152,p 0x3e7b5864c5a85ad254a41c89e58a41842082102),(454,p 0x3e7b5864c5a85ad254941c89e58a41842082102),(152,p 0x3e7b5864c5a85ad254941c89e58841842082102),(151,p 0x3e7b5864c5a85ad254941c79e58841842082102),(152,p 0x1a294a)] ?_
  decide +kernel

theorem step7534 : Forces 16 158 12 [1,3,10,0,0,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884206962108)] ?_
  decide +kernel

theorem step3400 : Forces 16 158 11 [1,3,10,0,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7528⟩, step7529⟩, step7530⟩, True.intro⟩, step7531⟩, True.intro⟩, True.intro⟩, step7532⟩, step7533⟩, step7534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7535 : Forces 16 158 12 [1,3,0,10,0,0,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41caa6394834618830c2),(4,p 0x7df7cd5a862d25ca41c9a2394834518828c2),(4,p 0x7df64b5a85ad254941c89e294824418820c2),(2,p 0xfb25ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step7536 : Forces 16 158 12 [1,3,11,10,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x3efb662d42d692a520e4cf1ca40a51852882942),(263,p 0x7df64b5a85ad254941c89e2948),(1316,p 0x7d964b5a85ad24c841c79a2948),(263,p 0x3ecae5ad421081e294a)] ?_
  decide +kernel

theorem step7537 : Forces 16 158 12 [1,3,0,10,11,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(40,p 0x3efbe7ad43969325a0e5ca31449883c718838c2),(686,p 0x3efbe6ad431692e520e4c8314398834518828c2),(201,p 0x3efb662d42d692e520e4c831439882c518828c2),(81,p 0x3efb25ad42d692a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step7538 : Forces 16 158 12 [1,3,0,10,0,11,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step7539 : Forces 16 158 12 [1,3,0,10,0,0,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step7540 : Forces 16 158 12 [1,3,0,10,0,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x3ef9ec58f6287b1264b41cba641483c718838c2),(143,p 0x3ef9ec58e62863125cb41caa2394834518828c2),(285,p 0x3ef9ec58d62863125cb41c99e39482c518828c2),(143,p 0x3e63184c841c79a294824418820c2),(143,p 0x3e63184c841c796294824418820c2)] ?_
  decide +kernel

theorem step7541 : Forces 16 158 12 [1,3,0,10,0,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(143,p 0x3e7b587cf5a87ad264c41ccaa49483c718838c2),(571,p 0x3e7b587cc5a862d254a41c99e39482c518828c2),(143,p 0x3e7b5864c5a85ad254941c89e31482c418820c2),(286,p 0x3e7b5864b5a85ad254941c89e294824418820c2)] ?_
  decide +kernel

theorem step13129 : Forces 16 158 13 [1,3,0,10,0,0,6,0,9,8,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step13130 : Forces 16 158 13 [1,3,12,10,0,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step13131 : Forces 16 158 13 [1,3,0,10,12,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13132 : Forces 16 158 13 [1,3,0,10,0,12,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step13133 : Forces 16 158 13 [1,3,0,10,0,0,6,12,9,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step13134 : Forces 16 158 13 [1,3,0,10,0,0,6,0,9,8,12,0,11,5,2] [] Required := by
  refine priced 9999 [(333,p 0xf9ec58f6287b1264b41cba641483c718838c2),(250,p 0xf9ec58d62863125ca41c99e39482c518828c2),(84,p 0x7cd62c63145ca41c99e39482c518828c2),(333,p 0x36631654941c79a294824418820c2)] ?_
  decide +kernel

theorem step13135 : Forces 16 158 13 [1,3,0,10,0,0,6,0,9,8,0,12,11,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7542 : Forces 16 158 12 [1,3,0,10,0,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step13129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13130⟩, True.intro⟩, step13131⟩, step13132⟩, True.intro⟩, step13133⟩, True.intro⟩, True.intro⟩, step13134⟩, step13135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3401 : Forces 16 158 11 [1,3,0,10,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7536⟩, True.intro⟩, step7537⟩, step7538⟩, True.intro⟩, step7539⟩, True.intro⟩, True.intro⟩, step7540⟩, step7541⟩, step7542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7543 : Forces 16 158 12 [1,3,0,0,10,0,6,0,9,8,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13136 : Forces 16 158 13 [1,3,11,0,10,0,6,0,9,8,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step13137 : Forces 16 158 13 [1,3,11,12,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step13138 : Forces 16 158 13 [1,3,11,0,10,12,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(308,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(307,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(308,p 0xfb25ad644841c2108),(462,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step13139 : Forces 16 158 13 [1,3,11,0,10,0,6,12,9,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(137,p 0x1f7df3d6a1eb48c5a062ce5ca31488e41872083902),(34,p 0x1f7dd316a18b48b5a05ace4c831478a41852082902),(343,p 0x1f7dd316a18b48b5a05ace4c831468a41852082902),(34,p 0x1f7d9316a16b48b5a05ace4c831468a41852082902),(788,p 0x7df64b5a85ad244731458841842082102),(102,p 0x5ad6)] ?_
  decide +kernel

theorem step13140 : Forces 16 158 13 [1,3,11,0,10,0,6,0,9,8,12,0,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(187,p 0x1f7cf62c6b1431892e5a0e4c831478a41852082902),(250,p 0xfbe6b16318a2a520e44731468a41852082902),(562,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step13141 : Forces 16 158 13 [1,3,11,0,10,0,6,0,9,8,0,12,0,5,2] [] Required := by
  refine priced 9999 [(325,p 0x1f3dac3e7ad43d69325a0e54a31488e41872083902),(325,p 0x1f3dac3262d42d692a520e44731458a41842082102),(488,p 0x1f3dac3262d42d692a4a0e3c731458841842082102),(82,p 0x1ed68b5ac42103c63142108)] ?_
  decide +kernel

theorem step13142 : Forces 16 158 13 [1,3,11,0,10,0,6,0,9,8,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step7544 : Forces 16 158 12 [1,3,11,0,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13137⟩, True.intro⟩, step13138⟩, True.intro⟩, step13139⟩, True.intro⟩, True.intro⟩, step13140⟩, step13141⟩, step13142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7545 : Forces 16 158 12 [1,3,0,11,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(40,p 0x3efbe7ad43969325a0e5ca31449883c718838c2),(686,p 0x3efbe6ad431692e520e4c8314398834518828c2),(201,p 0x3efb662d42d692e520e4c831439882c518828c2),(81,p 0x3efb25ad42d692a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step7546 : Forces 16 158 12 [1,3,0,0,10,11,6,0,9,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step7547 : Forces 16 158 12 [1,3,0,0,10,0,6,11,9,8,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step7548 : Forces 16 158 12 [1,3,0,0,10,0,6,0,9,8,11,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(3,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step7549 : Forces 16 158 12 [1,3,0,0,10,0,6,0,9,8,0,11,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x3e7b587cf5a87ad264b41ca9462913c718838c2),(1,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(2,p 0x3e7b5864c5a85ad254941c88e628b24418820c2),(1,p 0x3e7b5864c5a85ad254941c78e628b24418820c2)] ?_
  decide +kernel

theorem step13143 : Forces 16 158 13 [1,3,0,0,10,0,6,0,9,8,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13144 : Forces 16 158 13 [1,3,12,0,10,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step13145 : Forces 16 158 13 [1,3,0,12,10,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13146 : Forces 16 158 13 [1,3,0,0,10,12,6,0,9,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step13147 : Forces 16 158 13 [1,3,0,0,10,0,6,12,9,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step13148 : Forces 16 158 13 [1,3,0,0,10,0,6,0,9,8,12,0,11,5,2] [] Required := by
  refine priced 9999 [(357,p 0xf9ec58f6286b125cb41ca92628f3c618830c2),(357,p 0xf9ec58e62863125cb41c990628f2c518828c2),(715,p 0x18c61121070e630b1c318818c2)] ?_
  decide +kernel

theorem step13149 : Forces 16 158 13 [1,3,0,0,10,0,6,0,9,8,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7550 : Forces 16 158 12 [1,3,0,0,10,0,6,0,9,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step13143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13144⟩, step13145⟩, True.intro⟩, step13146⟩, True.intro⟩, step13147⟩, True.intro⟩, True.intro⟩, step13148⟩, step13149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3402 : Forces 16 158 11 [1,3,0,0,10,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7544⟩, step7545⟩, True.intro⟩, step7546⟩, True.intro⟩, step7547⟩, True.intro⟩, True.intro⟩, step7548⟩, step7549⟩, step7550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3403 : Forces 16 158 11 [1,3,0,0,0,10,6,0,9,8,0,0,0,5,2] [] Required := by
  refine priced 99 [(2,p 0x7df7cf5a87ad264c41c5a0c5513c718838c2),(2,p 0x7df7cf5a872d25cb41c520c4cf3c718838c2),(2,p 0x7df64c5a85ad254941c420c3cd24418820c2),(4,p 0x7df64b5a85ad254941c420c3cb24418820c2),(1,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step3404 : Forces 16 158 11 [1,3,0,0,0,0,6,10,9,8,0,0,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df7cf5a862d22d6816b3954cf3c618830c2),(400,p 0x3efbe6ad4316916b41344f2c518828c2),(133,p 0x1f7d92d6a16b4913cb2c418820c2),(267,p 0x1f7d92d6a16b4913cb24418820c2),(133,p 0xfb2b96b50f3491c318818c2)] ?_
  decide +kernel

theorem step3405 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,8,10,0,0,5,2] [] Required := by
  refine priced 9999 [(325,p 0x7df3d8b1ec50f624c9883975513c718838c2),(325,p 0x7df3d8b1ac50c624b9683933cf2c518828c2),(163,p 0x7cc630990838f34b24418820c2),(407,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3406 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,8,0,10,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x7cf6b0f9eb50f5a4c9683955513c718838c2),(1,p 0x7cf6b0f98b50c5a4a94839344f2c518828c2),(2,p 0x7cf6b0c98b50b5a4a9283913cb24418820c2),(1,p 0x7cf6b0c98b50b5a4a92838f3cb24418820c2)] ?_
  decide +kernel

theorem step3407 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,8,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step1405 : Forces 16 158 10 [1,3,0,0,0,0,6,0,9,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3400⟩, step3401⟩, step3402⟩, step3403⟩, True.intro⟩, step3404⟩, True.intro⟩, True.intro⟩, step3405⟩, step3406⟩, step3407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1406 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,8,9,0,0,5,2] [] Required := by
  refine priced 9999 [(11,p 0xfbe7b163d8a3ac9683974d13c718838c2),(12,p 0xfbe7b163d8a32b9683954d13c718838c2),(69,p 0xfbe7b163d8a32b9683954cf3c618830c2),(310,p 0xfbe7b163d8a32b9683954cf34618830c2),(69,p 0xfbe7b163d8a32b96839344f34618830c2),(275,p 0xfbe7b16398a32b96839344f2c518828c2),(23,p 0xfbe6b16318a2eb9483913cd2c518828c2),(379,p 0x1f318c2a890838f2c924318818c2)] ?_
  decide +kernel

end Pure16L158
