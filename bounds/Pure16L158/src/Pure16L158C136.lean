import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4074 : Forces 16 158 11 [1,3,9,0,8,0,0,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195d754931478c41862083102),(4,p 0xfbef9ab5195d54c831478c41852082902),(4,p 0xfbec96b51755344731458841842082102),(2,p 0xfb25ad64d13c63182108)] ?_
  decide +kernel

theorem step4075 : Forces 16 158 11 [1,3,9,10,8,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8caebaa498a1cc40c61863083182),(4,p 0x1f7df356a32baa99062873103186),(4,p 0x7df64b5a8baa9a2398a),(2,p 0x7d92d6b2689e318c)] ?_
  decide +kernel

theorem step4076 : Forces 16 158 11 [1,3,9,0,8,10,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(308,p 0x7df7cf5a8caeb94730939478c41862083102),(115,p 0x7df7cf5a8caea94730839478c41862083102),(346,p 0x7df7cd5a8caea94730839478c41862083102),(385,p 0x7d92d6b2a89e39cc),(154,p 0x6cc6309a239ce),(154,p 0x6cc6304210)] ?_
  decide +kernel

theorem step8847 : Forces 16 158 12 [1,3,9,0,8,0,10,0,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step8848 : Forces 16 158 12 [1,3,9,11,8,0,10,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step8849 : Forces 16 158 12 [1,3,9,0,8,11,10,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x3efbe7ad46572d0714830a41488e41872083902),(465,p 0x3efbe7ad46572d0714830941478c41862083102),(117,p 0x3efbe7ad4657290714830941478c41862083102),(349,p 0xfb25ad64c84202108),(116,p 0x3663184c84202108),(349,p 0x1b318c264210),(116,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step8850 : Forces 16 158 12 [1,3,9,0,8,0,10,11,0,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3efb662d45cb4a0524e44831468a41852082902),(1,p 0x36c96b5894a4318c),(1,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step8851 : Forces 16 158 12 [1,3,9,0,8,0,10,0,11,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x3efb262d42d692a520e44731468a41852082902),(2222,p 0x36c96b588420318c),(1111,p 0x1b64b5ac318c),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step8852 : Forces 16 158 12 [1,3,9,0,8,0,10,0,0,6,11,0,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(384,p 0x3ef9ec58f628cae5a0e4c831478c41862083102),(769,p 0x35ad264210)] ?_
  decide +kernel

theorem step8853 : Forces 16 158 12 [1,3,9,0,8,0,10,0,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x3e7b587cf5a8cae520e54831478c41862083102),(322,p 0x3e7b586cc5a8caa520e44831468a41852082902),(323,p 0x3e7b586cc5a8baa520e44731468a41852082902),(1613,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step8854 : Forces 16 158 12 [1,3,9,0,8,0,10,0,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step4077 : Forces 16 158 11 [1,3,9,0,8,0,10,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8848⟩, True.intro⟩, step8849⟩, True.intro⟩, step8850⟩, step8851⟩, True.intro⟩, step8852⟩, step8853⟩, step8854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4078 : Forces 16 158 11 [1,3,9,0,8,0,0,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 9996 [(317,p 0x7df7cf5a8c96941554831478c41862083102),(635,p 0x7df6cc5a8b96941544831468a41852082902),(159,p 0x1f64b5ac4a523c63182108),(1270,p 0xdb25ad625291e318c)] ?_
  decide +kernel

theorem step4079 : Forces 16 158 11 [1,3,9,0,8,0,0,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(196,p 0x7df7cf5a87ad265754a31488e41872083902),(294,p 0x7df6cc5a862d25d544731468a41852082902),(392,p 0x7df64c5a85ad255344731468a41852082902),(196,p 0x3ecae5ad44cf3463142108),(295,p 0x3ac96b5913c63182108),(1470,p 0x1b64b5ac89e318c)] ?_
  decide +kernel

theorem step4080 : Forces 16 158 11 [1,3,9,0,8,0,0,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(541,p 0x7df3d8b1ec5195d754931478c41862083102),(135,p 0x7df3d8b1ac5195d54c831478c41852082902),(135,p 0x7df358b18c5195d544731458a41852082902),(405,p 0x3e63184d13c63182108)] ?_
  decide +kernel

theorem step4081 : Forces 16 158 11 [1,3,9,0,8,0,0,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(247,p 0x7cf6b0f9eb51b65754931478c41862083102),(370,p 0x7cf6b0f9eb5195d54c831478c41862083102),(247,p 0x7cf6b0c98b51755544731458a41852082902),(864,p 0x35ad2689e318c),(247,p 0x2239ce)] ?_
  decide +kernel

theorem step4082 : Forces 16 158 11 [1,3,9,0,8,0,0,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64d13c63182108)] ?_
  decide +kernel

theorem step1600 : Forces 16 158 10 [1,3,9,0,8,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4075⟩, True.intro⟩, step4076⟩, step4077⟩, step4078⟩, step4079⟩, True.intro⟩, step4080⟩, step4081⟩, step4082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1601 : Forces 16 158 10 [1,3,0,9,8,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xfbef9ab5195d7549314418834618830c2),(704,p 0xfbef9ab5195d54c8314398834518828c2),(141,p 0xfbec96b51755544731431882c518828c2)] ?_
  decide +kernel

theorem step1602 : Forces 16 158 10 [1,3,0,0,8,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xfbef9eb5195d528e614728f34618830c2),(370,p 0x7d92d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step4083 : Forces 16 158 11 [1,3,0,0,8,0,9,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step8855 : Forces 16 158 12 [1,3,10,0,8,0,9,0,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step8856 : Forces 16 158 12 [1,3,10,11,8,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step8857 : Forces 16 158 12 [1,3,10,0,8,11,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x3efbe7ad46572d0714830a41488e41872083902),(465,p 0x3efbe7ad46572d0714830941478c41862083102),(117,p 0x3efbe7ad4657290714830941478c41862083102),(349,p 0xfb25ad64c84202108),(116,p 0x3663184c84202108),(349,p 0x1b318c264210),(116,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step14707 : Forces 16 158 13 [1,3,10,0,8,0,9,11,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14708 : Forces 16 158 13 [1,3,10,12,8,0,9,11,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step14709 : Forces 16 158 13 [1,3,10,0,8,12,9,11,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step14710 : Forces 16 158 13 [1,3,10,0,8,0,9,11,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14711 : Forces 16 158 13 [1,3,10,0,8,0,9,11,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step22872 : Forces 16 158 16 [1,3,10,0,8,0,9,11,0,6,0,12,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step22873 : Forces 16 158 16 [1,3,10,15,8,0,9,11,0,6,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step24750 : Forces 16 158 17 [1,3,10,0,8,15,9,11,0,6,0,12,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d2714930949478c41862083102),(4,p 0x7cf6b0f9ab5192d2814938949878c41852082902),(4,p 0x3e7b5864b5a8b94940949c58841842082102),(2,p 0x3dad16b5894a42108)] ?_
  decide +kernel

theorem step24751 : Forces 16 158 17 [1,3,10,16,8,15,9,11,0,6,0,12,0,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step24752 : Forces 16 158 17 [1,3,10,0,8,15,9,11,16,6,0,12,0,5,2] [] Required := by
  refine priced 9998 [(227,p 0x1f3dac3e7ad4356918b40b59c88e41872083902),(682,p 0x7cf6b0d98b50b5a468a41852082902),(2273,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step24753 : Forces 16 158 17 [1,3,10,0,8,15,9,11,0,6,16,12,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x7cf6b07b563daa3262502d2714930949488e41862083102),(1,p 0x7cf6b07b563daa3262502d2714930949478c41862083102)] ?_
  decide +kernel

theorem step24754 : Forces 16 158 17 [1,3,10,0,8,15,9,11,0,6,0,12,16,5,2] [] Required := by
  refine collision 4 6 12 15 23 ?_
  decide +kernel

theorem step22874 : Forces 16 158 16 [1,3,10,0,8,15,9,11,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step24750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24752⟩, True.intro⟩, step24753⟩, True.intro⟩, step24754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22875 : Forces 16 158 16 [1,3,10,0,8,0,9,11,15,6,0,12,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xf9ed61f3d6a18b48b5a05ace54931478c41862083102),(1,p 0x7cf6b0f9ab50c5a45ad04c831468a41852082902),(3,p 0x3e7b5864c5a85ad244731458a41842082102)] ?_
  decide +kernel

theorem step22876 : Forces 16 158 16 [1,3,10,0,8,0,9,11,0,6,15,12,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0xf9ed60f6ac7b5464b4a05a4e54931478c41862083102),(454,p 0xf9ed60f6ac6b5464b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step22877 : Forces 16 158 16 [1,3,10,0,8,0,9,11,0,6,0,12,15,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step20984 : Forces 16 158 15 [1,3,10,0,8,0,9,11,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step22872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22873⟩, True.intro⟩, step22874⟩, True.intro⟩, True.intro⟩, step22875⟩, True.intro⟩, step22876⟩, True.intro⟩, step22877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18828 : Forces 16 158 14 [1,3,10,0,8,0,9,11,0,6,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20984
  decide +kernel

theorem step14712 : Forces 16 158 13 [1,3,10,0,8,0,9,11,0,6,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18828
  decide +kernel

theorem step14713 : Forces 16 158 13 [1,3,10,0,8,0,9,11,0,6,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1294863182108)] ?_
  decide +kernel

theorem step8858 : Forces 16 158 12 [1,3,10,0,8,0,9,11,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14708⟩, True.intro⟩, step14709⟩, True.intro⟩, True.intro⟩, step14710⟩, True.intro⟩, step14711⟩, step14712⟩, step14713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14714 : Forces 16 158 13 [1,3,10,0,8,0,9,0,11,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step14715 : Forces 16 158 13 [1,3,10,12,8,0,9,0,11,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step14716 : Forces 16 158 13 [1,3,10,0,8,12,9,0,11,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1f7df3d6a18b4992d0714830a41488e41872083902),(435,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(652,p 0x3ec96b5884202108),(218,p 0x6cc6304210)] ?_
  decide +kernel

theorem step14717 : Forces 16 158 13 [1,3,10,0,8,0,9,12,11,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14718 : Forces 16 158 13 [1,3,10,0,8,0,9,0,11,6,12,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x1f7cf62c7b143d89325a0e5ca31488e41872083902),(286,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(238,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step14719 : Forces 16 158 13 [1,3,10,0,8,0,9,0,11,6,0,12,0,5,2] [] Required := by
  refine priced 10002 [(143,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(214,p 0x1f3dac3662d431692a520e4c831468a41852082902),(643,p 0x1f3dac3662d431692a520e44731468a41852082902),(1429,p 0x35ad16b588420318c),(428,p 0xd6b4318c)] ?_
  decide +kernel

theorem step14720 : Forces 16 158 13 [1,3,10,0,8,0,9,0,11,6,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step8859 : Forces 16 158 12 [1,3,10,0,8,0,9,0,11,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14715⟩, True.intro⟩, step14716⟩, True.intro⟩, step14717⟩, True.intro⟩, True.intro⟩, step14718⟩, step14719⟩, step14720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8860 : Forces 16 158 12 [1,3,10,0,8,0,9,0,0,6,11,0,0,5,2] [] Required := by
  refine priced 9998 [(385,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(384,p 0x3ef9ec58f628cae5a0e4c831478c41862083102),(769,p 0x35ad264210)] ?_
  decide +kernel

theorem step14721 : Forces 16 158 13 [1,3,10,0,8,0,9,0,0,6,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step14722 : Forces 16 158 13 [1,3,10,12,8,0,9,0,0,6,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step14723 : Forces 16 158 13 [1,3,10,0,8,12,9,0,0,6,0,11,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x1f3dac3e7ad46572d0714830941478e41862083102),(363,p 0x1f3dac3e7ad4657290714830941478c41862083102),(182,p 0x1f35ac16b59544841c2108),(546,p 0x35ad264210)] ?_
  decide +kernel

theorem step22878 : Forces 16 158 16 [1,3,10,0,8,0,9,12,0,6,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step22879 : Forces 16 158 16 [1,3,10,15,8,0,9,12,0,6,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step24755 : Forces 16 158 17 [1,3,10,0,8,15,9,12,0,6,0,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d2714930949478c41862083102),(4,p 0x7cf6b0f9ab5192d2814938949878c41852082902),(4,p 0x3e7b5864b5a8b94940949c58841842082102),(2,p 0x3dad16b5894a42108)] ?_
  decide +kernel

theorem step24756 : Forces 16 158 17 [1,3,10,16,8,15,9,12,0,6,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step24757 : Forces 16 158 17 [1,3,10,0,8,15,9,12,16,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x1f3dac3e7ad4316918b40b59c78c41862083102),(351,p 0x7cf6b0d98b50b5a468a41852082902)] ?_
  decide +kernel

theorem step24758 : Forces 16 158 17 [1,3,10,0,8,15,9,12,0,6,16,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x7cf6b07b563daa3262502d2714930949488e41862083102),(1,p 0x7cf6b07b563daa3262502d2714930949478c41862083102)] ?_
  decide +kernel

theorem step24759 : Forces 16 158 17 [1,3,10,0,8,15,9,12,0,6,0,11,16,5,2] [] Required := by
  refine collision 4 6 12 15 23 ?_
  decide +kernel

theorem step22880 : Forces 16 158 16 [1,3,10,0,8,15,9,12,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24757⟩, True.intro⟩, step24758⟩, True.intro⟩, step24759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22881 : Forces 16 158 16 [1,3,10,0,8,0,9,12,15,6,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22882 : Forces 16 158 16 [1,3,10,0,8,0,9,12,0,6,15,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step24760 : Forces 16 158 17 [1,3,10,0,8,0,9,12,0,6,0,11,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad464b4a05a4e54931478c41862083102),(4,p 0x3e6ad464b4a0524e4c831478c41852082902),(4,p 0x325ad45ca4a04a4e44731458841842082102),(2,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step24761 : Forces 16 158 17 [1,3,10,16,8,0,9,12,0,6,0,11,15,5,2] [] Required := by
  refine collision 2 4 11 13 26 ?_
  decide +kernel

theorem step24762 : Forces 16 158 17 [1,3,10,0,8,16,9,12,0,6,0,11,15,5,2] [] Required := by
  refine collision 4 7 11 15 33 ?_
  decide +kernel

theorem step24763 : Forces 16 158 17 [1,3,10,0,8,0,9,12,16,6,0,11,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step24764 : Forces 16 158 17 [1,3,10,0,8,0,9,12,0,6,16,11,15,5,2] [] Required := by
  refine collision 9 11 12 15 22 ?_
  decide +kernel

theorem step22883 : Forces 16 158 16 [1,3,10,0,8,0,9,12,0,6,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step24760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24761⟩, True.intro⟩, step24762⟩, True.intro⟩, True.intro⟩, step24763⟩, True.intro⟩, step24764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20985 : Forces 16 158 15 [1,3,10,0,8,0,9,12,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22879⟩, True.intro⟩, step22880⟩, True.intro⟩, True.intro⟩, step22881⟩, True.intro⟩, step22882⟩, True.intro⟩, step22883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18829 : Forces 16 158 14 [1,3,10,0,8,0,9,12,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20985
  decide +kernel

theorem step14724 : Forces 16 158 13 [1,3,10,0,8,0,9,12,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18829
  decide +kernel

theorem step22884 : Forces 16 158 16 [1,3,10,0,8,0,9,0,12,6,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step22885 : Forces 16 158 16 [1,3,10,15,8,0,9,0,12,6,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step24765 : Forces 16 158 17 [1,3,10,0,8,15,9,0,12,6,0,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step24766 : Forces 16 158 17 [1,3,10,16,8,15,9,0,12,6,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step24767 : Forces 16 158 17 [1,3,10,0,8,15,9,16,12,6,0,11,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x1f3dac3e7ad43d6918b40c59c88e41872083902),(2,p 0x1f3dac3e7ad4356918b40b59c88e41872083902)] ?_
  decide +kernel

theorem step24768 : Forces 16 158 17 [1,3,10,0,8,15,9,0,12,6,16,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ed4992d0716830941478e41872083902),(1,p 0xd6b44210)] ?_
  decide +kernel

theorem step24769 : Forces 16 158 17 [1,3,10,0,8,15,9,0,12,6,0,11,16,5,2] [] Required := by
  refine collision 4 6 12 15 23 ?_
  decide +kernel

theorem step22886 : Forces 16 158 16 [1,3,10,0,8,15,9,0,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24767⟩, True.intro⟩, True.intro⟩, step24768⟩, True.intro⟩, step24769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22887 : Forces 16 158 16 [1,3,10,0,8,0,9,15,12,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0xf9ed61f3d6a1eb48c5a062ce54a31488e41872083902),(976,p 0x3e7b5864c5a85ad244731458a41842082102),(487,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step22888 : Forces 16 158 16 [1,3,10,0,8,0,9,0,12,6,15,11,0,5,2] [] Required := by
  refine priced 10001 [(220,p 0xf9ed60f6ac7b5435a9325a0e54931478e41872083902),(549,p 0x7cf6b07b5635aa2e520e4c831478a41852082902),(110,p 0x7cf6b07b5635aa2a520e44831468a41852082902),(550,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step24770 : Forces 16 158 17 [1,3,10,0,8,0,9,0,12,6,0,11,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step24771 : Forces 16 158 17 [1,3,10,16,8,0,9,0,12,6,0,11,15,5,2] [] Required := by
  refine collision 2 4 11 13 26 ?_
  decide +kernel

theorem step24772 : Forces 16 158 17 [1,3,10,0,8,16,9,0,12,6,0,11,15,5,2] [] Required := by
  refine collision 4 7 11 15 33 ?_
  decide +kernel

theorem step24773 : Forces 16 158 17 [1,3,10,0,8,0,9,16,12,6,0,11,15,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cc5a85ad244731458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step24774 : Forces 16 158 17 [1,3,10,0,8,0,9,0,12,6,16,11,15,5,2] [] Required := by
  refine collision 9 11 12 15 22 ?_
  decide +kernel

theorem step22889 : Forces 16 158 16 [1,3,10,0,8,0,9,0,12,6,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step24770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24771⟩, True.intro⟩, step24772⟩, True.intro⟩, step24773⟩, True.intro⟩, True.intro⟩, step24774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20986 : Forces 16 158 15 [1,3,10,0,8,0,9,0,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22885⟩, True.intro⟩, step22886⟩, True.intro⟩, step22887⟩, True.intro⟩, True.intro⟩, step22888⟩, True.intro⟩, step22889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18830 : Forces 16 158 14 [1,3,10,0,8,0,9,0,12,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20986
  decide +kernel

theorem step14725 : Forces 16 158 13 [1,3,10,0,8,0,9,0,12,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18830
  decide +kernel

theorem step14726 : Forces 16 158 13 [1,3,10,0,8,0,9,0,0,6,12,11,0,5,2] [] Required := by
  refine priced 9998 [(34,p 0x1f3dac1ed58f6a8db25a0e54931478c41862083102),(478,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(34,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(102,p 0x1f3dac1ed58f6a8cae520e4c831478c41852082902),(35,p 0x1f3dac1ed58f6a8cae520e4c831468a41852082902),(34,p 0x1f3dac1ed58f6a8cae520e44831468a41852082902),(136,p 0x1f3dac1ed58d6a8cae520e44831468a41852082902)] ?_
  decide +kernel

theorem step14727 : Forces 16 158 13 [1,3,10,0,8,0,9,0,0,6,0,11,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x7cd5a8baa520e44831468a41852082902),(2,p 0x64c5a8aaa420e3c731458841842082102),(1,p 0x5cb5a8aa2420e3c63142108),(1,p 0x5ad6548420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step8861 : Forces 16 158 12 [1,3,10,0,8,0,9,0,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step14721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14722⟩, True.intro⟩, step14723⟩, True.intro⟩, step14724⟩, step14725⟩, True.intro⟩, step14726⟩, True.intro⟩, step14727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8862 : Forces 16 158 12 [1,3,10,0,8,0,9,0,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step4084 : Forces 16 158 11 [1,3,10,0,8,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8856⟩, True.intro⟩, step8857⟩, True.intro⟩, step8858⟩, step8859⟩, True.intro⟩, step8860⟩, step8861⟩, step8862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4085 : Forces 16 158 11 [1,3,0,10,8,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 119 [(1,p 0x7df7cf5a8cae5a0e549314398834618830c2),(8,p 0x7df7cd5a8cae520e4c8314398834518828c2),(1,p 0x7df64c5a8bae520e4c831439882c518828c2),(2,p 0x7df64c5a8baa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step4086 : Forces 16 158 11 [1,3,0,0,8,10,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(326,p 0x7df7cf5a8db25a0e29061482913c718838c2),(280,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(140,p 0x3efb25ad4555210710830b1c318818c2),(93,p 0x1f74b5aca90840b1c318818c2),(350,p 0x1f64b5ac99084091c318818c2),(46,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step8863 : Forces 16 158 12 [1,3,0,0,8,0,9,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14728 : Forces 16 158 13 [1,3,11,0,8,0,9,10,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14729 : Forces 16 158 13 [1,3,11,12,8,0,9,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14730 : Forces 16 158 13 [1,3,11,0,8,12,9,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(169,p 0x1f7df3d6a325a502d2714930a49488e41872083902),(509,p 0x1f7df3d6a325a502d2714930949478c41862083102),(508,p 0x3ec96b58a4a42108),(339,p 0x366318)] ?_
  decide +kernel

theorem step14731 : Forces 16 158 13 [1,3,11,0,8,0,9,10,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14732 : Forces 16 158 13 [1,3,11,0,8,0,9,10,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step18831 : Forces 16 158 14 [1,3,11,0,8,0,9,10,0,6,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18832 : Forces 16 158 14 [1,3,11,13,8,0,9,10,0,6,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step18833 : Forces 16 158 14 [1,3,11,0,8,13,9,10,0,6,0,12,0,5,2] [] Required := by
  refine priced 10005 [(667,p 0xf9ed61f3d6a3262502d2714930a49488e41862083102),(2000,p 0x6b5a)] ?_
  decide +kernel

theorem step18834 : Forces 16 158 14 [1,3,11,0,8,0,9,10,13,6,0,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step18835 : Forces 16 158 14 [1,3,11,0,8,0,9,10,0,6,13,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step18836 : Forces 16 158 14 [1,3,11,0,8,0,9,10,0,6,0,12,13,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a62d45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step14733 : Forces 16 158 13 [1,3,11,0,8,0,9,10,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step18831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18832⟩, True.intro⟩, step18833⟩, True.intro⟩, True.intro⟩, step18834⟩, True.intro⟩, step18835⟩, True.intro⟩, step18836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14734 : Forces 16 158 13 [1,3,11,0,8,0,9,10,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step8864 : Forces 16 158 12 [1,3,11,0,8,0,9,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14729⟩, True.intro⟩, step14730⟩, True.intro⟩, True.intro⟩, step14731⟩, True.intro⟩, step14732⟩, step14733⟩, step14734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8865 : Forces 16 158 12 [1,3,0,11,8,0,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step8866 : Forces 16 158 12 [1,3,0,0,8,11,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step8867 : Forces 16 158 12 [1,3,0,0,8,0,9,10,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(85,p 0x3efbe72d4316918b40b59ca92628f34518828c2),(254,p 0x1f7d9316a16b48b5a088e628b2c518828c2),(452,p 0xfbec96b50b5a488e628b24418820c2),(28,p 0x1f6572d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step8868 : Forces 16 158 12 [1,3,0,0,8,0,9,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(534,p 0x3ef9ec58f628c96940b49ca92628f34618830c2),(59,p 0x3ef9ec58d628c96940b49c990628f34518828c2),(60,p 0x3ef9ec58d628c96940a49c990628f34518828c2),(59,p 0x3ef9ec58d628c96940a49c990628d2c518828c2),(119,p 0x3ef9ac58c628b96940a49c88e628b2c518828c2),(267,p 0x3e631825290c63091c318818c2)] ?_
  decide +kernel

theorem step14735 : Forces 16 158 13 [1,3,0,0,8,0,9,10,0,6,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8c96940b49ca92628f34618830c2),(4,p 0x3e7b587cd5a8c96940a49c990628f34518828c2),(4,p 0x3e7b5864b5a8b94940949c88e628b24418820c2),(2,p 0xf6b45ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step18837 : Forces 16 158 14 [1,3,12,0,8,0,9,10,0,6,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18838 : Forces 16 158 14 [1,3,12,13,8,0,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step18839 : Forces 16 158 14 [1,3,12,0,8,13,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(278,p 0xf9ed61f3d6a3262502d2714930a49488e41862083102),(278,p 0xf9ed61f3d6a325a50292714930949478c41862083102),(277,p 0x3e7b5864c5a8a94940949c58841842082102),(278,p 0x7cf6b0c98b5152928162106)] ?_
  decide +kernel

theorem step18840 : Forces 16 158 14 [1,3,12,0,8,0,9,10,13,6,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step18841 : Forces 16 158 14 [1,3,12,0,8,0,9,10,0,6,13,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step18842 : Forces 16 158 14 [1,3,12,0,8,0,9,10,0,6,0,11,13,5,2] [] Required := by
  refine priced 10001 [(476,p 0x3e7ad464b4a0524e54831478c41852082902),(953,p 0x3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step14736 : Forces 16 158 13 [1,3,12,0,8,0,9,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step18837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18838⟩, True.intro⟩, step18839⟩, True.intro⟩, True.intro⟩, step18840⟩, True.intro⟩, step18841⟩, True.intro⟩, step18842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14737 : Forces 16 158 13 [1,3,0,12,8,0,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(76,p 0x1f3dac3e7ad464b4a05a4e549314398834618830c2),(757,p 0x1f3dac3e6ad464b4a0524e4c8314398834518828c2),(152,p 0x1f3dac3262d454a4a0524e448314398834518828c2)] ?_
  decide +kernel

theorem step14738 : Forces 16 158 13 [1,3,0,0,8,12,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(444,p 0x1f3dac3e7ad464b4a05a4e29261492913c618830c2),(223,p 0x1f3dac3e7ad464b4a05a4e292612928f34618830c2),(222,p 0x3e7b5864b5a8a94940b1c318818c2),(667,p 0xd6b418c6)] ?_
  decide +kernel

theorem step14739 : Forces 16 158 13 [1,3,0,0,8,0,9,10,12,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(76,p 0x1f3dac3e7ad43d691ab40c59cb9462933c718838c2),(227,p 0x1f3dac3e6ad4316918b40b59ca92628f2c518828c2),(455,p 0xf9ed61b316a18b48b5a0990628d2c518828c2),(454,p 0x7cf6b0c96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step14740 : Forces 16 158 13 [1,3,0,0,8,0,9,10,0,6,12,11,0,5,2] [] Required := by
  refine priced 10002 [(106,p 0x1f3dac1ed58f6a8c98940b49ca92628f34618830c2),(320,p 0x1f3dac1ed58f6a8c96940b49ca92628f34618830c2),(106,p 0x1f3dac1ed58f6a8c96940b49c990628f34518828c2),(213,p 0x1f3dac1ed58d6a8c96940a49c990628f34518828c2),(106,p 0x1f3dac1ed58d6a8c96940a49c990628d2c518828c2),(426,p 0xd6b418c6)] ?_
  decide +kernel

theorem step14741 : Forces 16 158 13 [1,3,0,0,8,0,9,10,0,6,0,11,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step8869 : Forces 16 158 12 [1,3,0,0,8,0,9,10,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step14735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14736⟩, step14737⟩, True.intro⟩, step14738⟩, True.intro⟩, True.intro⟩, step14739⟩, True.intro⟩, step14740⟩, True.intro⟩, step14741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14742 : Forces 16 158 13 [1,3,0,0,8,0,9,10,0,6,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14743 : Forces 16 158 13 [1,3,12,0,8,0,9,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14744 : Forces 16 158 13 [1,3,0,12,8,0,9,10,0,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(142,p 0xfbe6ad464b4a05a4e549314418834618830c2),(638,p 0xfbe6ad464b4a0524e4c8314398834518828c2),(213,p 0xfb262d45cb4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step14745 : Forces 16 158 13 [1,3,0,0,8,12,9,10,0,6,0,0,11,5,2] [] Required := by
  refine priced 9999 [(645,p 0xfbe7ad464b4a0524e292612929134618830c2),(215,p 0x1f64b5a8a94940b1c318818c2),(430,p 0x195cb5a8a9294091c318818c2),(108,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step14746 : Forces 16 158 13 [1,3,0,0,8,0,9,10,12,6,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14747 : Forces 16 158 13 [1,3,0,0,8,0,9,10,0,6,12,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step14748 : Forces 16 158 13 [1,3,0,0,8,0,9,10,0,6,0,12,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step8870 : Forces 16 158 12 [1,3,0,0,8,0,9,10,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step14742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14743⟩, step14744⟩, True.intro⟩, step14745⟩, True.intro⟩, True.intro⟩, step14746⟩, True.intro⟩, step14747⟩, step14748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4087 : Forces 16 158 11 [1,3,0,0,8,0,9,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8864⟩, step8865⟩, True.intro⟩, step8866⟩, True.intro⟩, True.intro⟩, step8867⟩, True.intro⟩, step8868⟩, step8869⟩, step8870⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
