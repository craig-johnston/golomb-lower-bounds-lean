import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1819 : Forces 16 158 10 [1,6,0,0,4,0,0,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32baea92628f34618830c2),(4,p 0x1f7df356a32baa990628f34518828c2),(4,p 0x1f7d92d6a2eaa688e628b24418820c2),(2,p 0x1f64b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step4794 : Forces 16 158 11 [1,6,9,0,4,0,0,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195d754931478c41862083102),(4,p 0xfbef9ab5195d54c831478c41852082902),(4,p 0xfbec96b51755344731458841842082102),(2,p 0xfb25ad64d13c63182108)] ?_
  decide +kernel

theorem step4795 : Forces 16 158 11 [1,6,9,10,4,0,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8caebaa498a1cc40c61863083182),(4,p 0x1f7df356a32baa99062873103186),(4,p 0x7df64b5a8baa9a2398a),(2,p 0x7d92d6b2689e318c)] ?_
  decide +kernel

theorem step4796 : Forces 16 158 11 [1,6,9,0,4,10,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 5001 [(59,p 0x7df7cf5a8caeb94730a39488e41862083102),(235,p 0x7df7cf5a8caeb94730939478c41862083102),(59,p 0x7df7cd5a8caea94730939478c41862083102),(59,p 0x3ec96b5954c739c2108),(176,p 0x3ec96b59344739c2108),(59,p 0xf98c61344739c2108)] ?_
  decide +kernel

theorem step10098 : Forces 16 158 12 [1,6,9,0,4,0,10,0,0,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10099 : Forces 16 158 12 [1,6,9,11,4,0,10,0,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step10100 : Forces 16 158 12 [1,6,9,0,4,11,10,0,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step10101 : Forces 16 158 12 [1,6,9,0,4,0,10,11,0,8,0,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(2,p 0x3efbe7ad464b4a05a4e54931478c41852082902),(1,p 0x3efbe62d45ca4a0524e44831468a41852082902),(3,p 0x3efb662d45ca4a0524e44831468a41852082902),(2,p 0xfb25ad629291a318a)] ?_
  decide +kernel

theorem step16355 : Forces 16 158 13 [1,6,9,0,4,0,10,0,11,8,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16356 : Forces 16 158 13 [1,6,9,12,4,0,10,0,11,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step16357 : Forces 16 158 13 [1,6,9,0,4,12,10,0,11,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step16358 : Forces 16 158 13 [1,6,9,0,4,0,10,12,11,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x1f7df3d6a18b48b5a05ace54931478c41862083102),(451,p 0xfbef98b50c5a45ad04c831468a41852082902),(270,p 0x7df64c5a85ad244831468a41852082902),(360,p 0x7d92d6b1a318a)] ?_
  decide +kernel

theorem step16359 : Forces 16 158 13 [1,6,9,0,4,0,10,0,11,8,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16360 : Forces 16 158 13 [1,6,9,0,4,0,10,0,11,8,0,12,0,3,2] [] Required := by
  refine priced 9996 [(312,p 0x1f3dac3e7ad43569325a0e54a31478e41862083102),(313,p 0x1f3dac3e62d431692a520e44831468a41852082902),(312,p 0x1f3dac3662d42d692a520e44831468a41852082902),(313,p 0xf6b45ad621081a318a)] ?_
  decide +kernel

theorem step16361 : Forces 16 158 13 [1,6,9,0,4,0,10,0,11,8,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10102 : Forces 16 158 12 [1,6,9,0,4,0,10,0,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16356⟩, True.intro⟩, step16357⟩, True.intro⟩, step16358⟩, True.intro⟩, True.intro⟩, step16359⟩, step16360⟩, step16361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10103 : Forces 16 158 12 [1,6,9,0,4,0,10,0,0,8,11,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(416,p 0x3ef9ec58d628cae520e4c831478c41852082902),(417,p 0x39ad264210)] ?_
  decide +kernel

theorem step10104 : Forces 16 158 12 [1,6,9,0,4,0,10,0,0,8,0,11,0,3,2] [] Required := by
  refine priced 10002 [(90,p 0x3e7b587cf5a8cb25a0e54a31478e41862083102),(541,p 0x3e7b587ce5a8cae520e4c931478c41852082902),(270,p 0x3e7b586cc5a8baa520e44831468a41852082902),(180,p 0x3e7b5864b5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step10105 : Forces 16 158 12 [1,6,9,0,4,0,10,0,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4797 : Forces 16 158 11 [1,6,9,0,4,0,10,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10099⟩, True.intro⟩, step10100⟩, True.intro⟩, step10101⟩, step10102⟩, True.intro⟩, step10103⟩, step10104⟩, step10105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4798 : Forces 16 158 11 [1,6,9,0,4,0,0,10,0,8,0,0,0,3,2] [] Required := by
  refine priced 9998 [(367,p 0x7df7cf5a8c96941754931478c41862083102),(183,p 0x7df7cd5a8c9694154c931468c41852082902),(367,p 0x7df74c5a8b94941544831468a41852082902),(92,p 0x1f64b5aca9294113463142108),(92,p 0xfb25ad65494a089a318a),(92,p 0xfb25ad625291e318c)] ?_
  decide +kernel

theorem step10106 : Forces 16 158 12 [1,6,9,0,4,0,0,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25d754931478c41862083102),(4,p 0x7df7cd5a862d25d54c831478c41852082902),(4,p 0x7df64b5a85ad255344731458841842082102),(2,p 0x3ec96b5913c63182108)] ?_
  decide +kernel

theorem step10107 : Forces 16 158 12 [1,6,9,11,4,0,0,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step10108 : Forces 16 158 12 [1,6,9,0,4,11,0,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step16362 : Forces 16 158 13 [1,6,9,0,4,0,11,0,10,8,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16363 : Forces 16 158 13 [1,6,9,12,4,0,11,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step16364 : Forces 16 158 13 [1,6,9,0,4,12,11,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step16365 : Forces 16 158 13 [1,6,9,0,4,0,11,12,10,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x1f7df3d6a18b48b5a05ace54931478c41862083102),(451,p 0xfbef98b50c5a45ad04c831468a41852082902),(270,p 0x7df64c5a85ad244831468a41852082902),(360,p 0x7d92d6b1a318a)] ?_
  decide +kernel

theorem step16366 : Forces 16 158 13 [1,6,9,0,4,0,11,0,10,8,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16367 : Forces 16 158 13 [1,6,9,0,4,0,11,0,10,8,0,12,0,3,2] [] Required := by
  refine priced 9996 [(312,p 0x1f3dac3e7ad43569325a0e54a31478e41862083102),(313,p 0x1f3dac3e62d431692a520e44831468a41852082902),(312,p 0x1f3dac3662d42d692a520e44831468a41852082902),(313,p 0xf6b45ad621081a318a)] ?_
  decide +kernel

theorem step16368 : Forces 16 158 13 [1,6,9,0,4,0,11,0,10,8,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10109 : Forces 16 158 12 [1,6,9,0,4,0,11,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16363⟩, True.intro⟩, step16364⟩, True.intro⟩, step16365⟩, True.intro⟩, True.intro⟩, step16366⟩, step16367⟩, step16368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10110 : Forces 16 158 12 [1,6,9,0,4,0,0,11,10,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(392,p 0x3efbe7ad4356918b41754a31478c41862083102),(79,p 0x3efbe6ad4316916b4154c831478c41852082902),(78,p 0x3efbe62d4316916b4154c831468a41852082902),(314,p 0x1f7d9316a16b49544831468a41852082902),(510,p 0xfb25ad63c63182108)] ?_
  decide +kernel

theorem step10111 : Forces 16 158 12 [1,6,9,0,4,0,0,0,10,8,11,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x3ef9ec58f62863125d754931478c41862083102),(1,p 0x3ef9ec58d62863125d54c831478c41852082902),(1,p 0xf98c6113c63182108)] ?_
  decide +kernel

theorem step10112 : Forces 16 158 12 [1,6,9,0,4,0,0,0,10,8,0,11,0,3,2] [] Required := by
  refine priced 10002 [(312,p 0x3e7b587cf5a872d265754a31478e41862083102),(313,p 0x3e7b5874c5a862d255544831468a41852082902),(313,p 0x3e7b586cc5a85ad255544831468a41852082902),(312,p 0x7b5a2d6b2279a318a)] ?_
  decide +kernel

theorem step10113 : Forces 16 158 12 [1,6,9,0,4,0,0,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4799 : Forces 16 158 11 [1,6,9,0,4,0,0,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10107⟩, True.intro⟩, step10108⟩, step10109⟩, step10110⟩, True.intro⟩, True.intro⟩, step10111⟩, step10112⟩, step10113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4800 : Forces 16 158 11 [1,6,9,0,4,0,0,0,0,8,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x7df3d8b1ec5195d754931478c41862083102),(416,p 0x7df3d8b1ac5195d54c831478c41852082902),(417,p 0xe6b49a239ce)] ?_
  decide +kernel

theorem step4801 : Forces 16 158 11 [1,6,9,0,4,0,0,0,0,8,0,10,0,3,2] [] Required := by
  refine priced 10002 [(158,p 0x7cf6b0f9eb51965754a31478e41862083102),(173,p 0x7cf6b0f9eb5195d554931478c41862083102),(284,p 0x7cf6b0f9ab5195d54c831468c41852082902),(221,p 0x7cf6b0e98b51755544831468a41852082902),(237,p 0x1f3dac325ad455544f1cc5162106)] ?_
  decide +kernel

theorem step4802 : Forces 16 158 11 [1,6,9,0,4,0,0,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1820 : Forces 16 158 10 [1,6,9,0,4,0,0,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4795⟩, True.intro⟩, step4796⟩, step4797⟩, step4798⟩, step4799⟩, True.intro⟩, step4800⟩, step4801⟩, step4802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1821 : Forces 16 158 10 [1,6,0,9,4,0,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(141,p 0xfbef9ab5195d7549314418834618830c2),(704,p 0xfbef9ab5195d54c8314398834518828c2),(141,p 0xfbec96b51755544731431882c518828c2)] ?_
  decide +kernel

theorem step1822 : Forces 16 158 10 [1,6,0,0,4,9,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0xfbef9eb5195d528e614728f34618830c2),(370,p 0x7d92d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step4803 : Forces 16 158 11 [1,6,0,0,4,0,9,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10114 : Forces 16 158 12 [1,6,10,0,4,0,9,0,0,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10115 : Forces 16 158 12 [1,6,10,11,4,0,9,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10116 : Forces 16 158 12 [1,6,10,0,4,11,9,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10004 [(135,p 0x3efbe7ad46572d0714830a41488e41872083902),(406,p 0x3efbe7ad46572d0714830941478c41862083102),(135,p 0x3efbe72d46572d0714830941478c41862083102),(135,p 0x3ec96b5954c841c2108),(540,p 0xfb25ad64c84202108)] ?_
  decide +kernel

theorem step10117 : Forces 16 158 12 [1,6,10,0,4,0,9,11,0,8,0,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(2,p 0x3efbe7ad464b4a05a4e54931478c41852082902),(1,p 0x3efbe62d45ca4a0524e44831468a41852082902),(3,p 0x3efb662d45ca4a0524e44831468a41852082902),(2,p 0xfb25ad629291a318a)] ?_
  decide +kernel

theorem step16369 : Forces 16 158 13 [1,6,10,0,4,0,9,0,11,8,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16370 : Forces 16 158 13 [1,6,10,12,4,0,9,0,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step16371 : Forces 16 158 13 [1,6,10,0,4,12,9,0,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step16372 : Forces 16 158 13 [1,6,10,0,4,0,9,12,11,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x1f7df3d6a18b48b5a05ace54931478c41862083102),(451,p 0xfbef98b50c5a45ad04c831468a41852082902),(270,p 0x7df64c5a85ad244831468a41852082902),(360,p 0x7d92d6b1a318a)] ?_
  decide +kernel

theorem step16373 : Forces 16 158 13 [1,6,10,0,4,0,9,0,11,8,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16374 : Forces 16 158 13 [1,6,10,0,4,0,9,0,11,8,0,12,0,3,2] [] Required := by
  refine priced 196 [(3,p 0x1f3dac3e7ad43d69325a0e54a31488e41872083902),(8,p 0x1f3dac3e72d431692e520e4c931478c41852082902),(4,p 0x1f3dac3a62d42d692a520e44831468a41852082902),(1,p 0x1f3dac3662d42d692a520e44831468a41852082902),(4,p 0x3e7b5864b5a8a92838f1cc5162106)] ?_
  decide +kernel

theorem step16375 : Forces 16 158 13 [1,6,10,0,4,0,9,0,11,8,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10118 : Forces 16 158 12 [1,6,10,0,4,0,9,0,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16370⟩, True.intro⟩, step16371⟩, True.intro⟩, step16372⟩, True.intro⟩, True.intro⟩, step16373⟩, step16374⟩, step16375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10119 : Forces 16 158 12 [1,6,10,0,4,0,9,0,0,8,11,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(416,p 0x3ef9ec58d628cae520e4c831478c41852082902),(417,p 0x39ad264210)] ?_
  decide +kernel

theorem step10120 : Forces 16 158 12 [1,6,10,0,4,0,9,0,0,8,0,11,0,3,2] [] Required := by
  refine priced 10002 [(90,p 0x3e7b587cf5a8cb25a0e54a31478e41862083102),(541,p 0x3e7b587ce5a8cae520e4c931478c41852082902),(270,p 0x3e7b586cc5a8baa520e44831468a41852082902),(180,p 0x3e7b5864b5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step10121 : Forces 16 158 12 [1,6,10,0,4,0,9,0,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4804 : Forces 16 158 11 [1,6,10,0,4,0,9,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10115⟩, True.intro⟩, step10116⟩, True.intro⟩, step10117⟩, step10118⟩, True.intro⟩, step10119⟩, step10120⟩, step10121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4805 : Forces 16 158 11 [1,6,0,10,4,0,9,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7cf5a8dae5a0e54a31439883c618830c2),(128,p 0x7df7cf5a8dae5a0e549314398834618830c2),(257,p 0x7df7cd5a8cae520e4c9314398834518828c2),(128,p 0x7df7cc5a8bae520e44831431882c518828c2),(256,p 0x7df74c5a8baa520e44831431882c518828c2),(129,p 0x3edae5ad455321071e318a1c318818c2),(128,p 0x3ec96b59521081a318a1c318818c2)] ?_
  decide +kernel

theorem step4806 : Forces 16 158 11 [1,6,0,0,4,10,9,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x7df7cf5a8db2520e290614829134618830c2),(150,p 0x7df7cd5a8cae520e290612828f34618830c2),(301,p 0x7df7cd5a8cae520e250610828f34518828c2),(526,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step4807 : Forces 16 158 11 [1,6,0,0,4,0,9,10,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(186,p 0x7df7cf5a8c96940b49ca9462913c618830c2),(144,p 0x7df7cf5a8c96940b49ca92628f34518828c2),(415,p 0x7df7cc5a8b96940a49c990628d2c518828c2),(186,p 0x7df74c5a8b94940a49c890628d2c518828c2),(72,p 0x7df64b5a8a94940949c88e628b24318818c2),(129,p 0x3ec96b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step10122 : Forces 16 158 12 [1,6,0,0,4,0,9,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step10123 : Forces 16 158 12 [1,6,11,0,4,0,9,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step10124 : Forces 16 158 12 [1,6,0,11,4,0,9,0,10,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(118,p 0x3efbe7ad43969325a0e54a31441883c718838c2),(117,p 0x3efbe7ad431692e5a0e549314398834618830c2),(471,p 0x3efbe6ad431692e520e4c8314398834518828c2),(235,p 0x3efb262d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step10125 : Forces 16 158 12 [1,6,0,0,4,11,9,0,10,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x3efbe7ad4356932520e290614829134618830c2),(150,p 0x3efbe6ad431692e520e290612828f34618830c2),(301,p 0x3efbe6ad431692e520e250610828f34518828c2),(526,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10126 : Forces 16 158 12 [1,6,0,0,4,0,9,11,10,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(33,p 0x3efbe7ad4316916b40b59ca92628f34518828c2),(383,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(33,p 0x3efbe6ad4316916b40b59c992628f2c518828c2),(150,p 0x1f7df356a18b48b5a0990628d2c518828c2),(283,p 0x1f7d9316a16b48b5a0890628d2c518828c2),(299,p 0x7df64b5a878e628b24318818c2),(150,p 0x7d95cb5a868c628b1c318818c2)] ?_
  decide +kernel

theorem step10127 : Forces 16 158 12 [1,6,0,0,4,0,9,0,10,8,11,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(172,p 0x3ef9ec58d62863125cb41c992628f34518828c2),(173,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(172,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10128 : Forces 16 158 12 [1,6,0,0,4,0,9,0,10,8,0,11,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3e7b587cf5a872d264b41ca9462913c718838c2),(608,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(338,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step16376 : Forces 16 158 13 [1,6,0,0,4,0,9,0,10,8,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16377 : Forces 16 158 13 [1,6,12,0,4,0,9,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step16378 : Forces 16 158 13 [1,6,0,12,4,0,9,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step16379 : Forces 16 158 13 [1,6,0,0,4,12,9,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step16380 : Forces 16 158 13 [1,6,0,0,4,0,9,12,10,8,0,0,11,3,2] [] Required := by
  refine priced 17 [(1,p 0xfbe72d4316916b40b59ca92628f34518828c2),(1,p 0x3ec96b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step16381 : Forces 16 158 13 [1,6,0,0,4,0,9,0,10,8,12,0,11,3,2] [] Required := by
  refine priced 10004 [(345,p 0xf9ec58f62863125cb41ca92628f34618830c2),(115,p 0xf9ec58f62863125cb41c992628f34518828c2),(345,p 0xf9ec58d62863125ca41c990628f34518828c2),(229,p 0x63184c841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step16382 : Forces 16 158 13 [1,6,0,0,4,0,9,0,10,8,0,12,11,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10129 : Forces 16 158 12 [1,6,0,0,4,0,9,0,10,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16377⟩, step16378⟩, True.intro⟩, step16379⟩, True.intro⟩, step16380⟩, True.intro⟩, True.intro⟩, step16381⟩, step16382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4808 : Forces 16 158 11 [1,6,0,0,4,0,9,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10123⟩, step10124⟩, True.intro⟩, step10125⟩, True.intro⟩, step10126⟩, True.intro⟩, True.intro⟩, step10127⟩, step10128⟩, step10129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4809 : Forces 16 158 11 [1,6,0,0,4,0,9,0,0,8,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(416,p 0x7df3d8b1ac5195ca41c990628f34518828c2),(417,p 0x735a4c842018c6)] ?_
  decide +kernel

theorem step4810 : Forces 16 158 11 [1,6,0,0,4,0,9,0,0,8,0,10,0,3,2] [] Required := by
  refine priced 119 [(1,p 0x7cf6b0f9eb51b64b41ca9462913c718838c2),(1,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(7,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51554941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4811 : Forces 16 158 11 [1,6,0,0,4,0,9,0,0,8,0,0,10,3,2] [] Required := by
  refine priced 9999 [(132,p 0x3ef9eb51d5cb41ca9462913c618830c2),(394,p 0x3ef9cb5195ca41c990628f34518828c2),(263,p 0x3ee98b51754a41c890628d2c518828c2),(527,p 0x36b96b5154c841c78c628b1c318818c2),(131,p 0x32b96b5154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step1823 : Forces 16 158 10 [1,6,0,0,4,0,9,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4804⟩, step4805⟩, True.intro⟩, step4806⟩, True.intro⟩, step4807⟩, step4808⟩, True.intro⟩, step4809⟩, step4810⟩, step4811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1824 : Forces 16 158 10 [1,6,0,0,4,0,0,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 588 [(27,p 0xfbef9eb5192d282ea92628f34618830c2),(13,p 0xfbef98b5172d282a890628d2c518828c2),(11,p 0xfbed98b51729282a890628d2c518828c2),(3,p 0xfbec96b51529282678e628b24318818c2),(5,p 0xfbeb96b51529282278c628b1c318818c2),(1,p 0xfb6b96b51525282278c628b1c318818c2),(6,p 0xfb25ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step4812 : Forces 16 158 11 [1,6,0,0,4,0,0,0,9,8,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4baea92628f34618830c2),(4,p 0xfbef9ab50c5a4baa990628f34518828c2),(4,p 0xfbec96b50b5a4aa688e628b24418820c2),(2,p 0x7d92d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step4813 : Forces 16 158 11 [1,6,10,0,4,0,0,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step4814 : Forces 16 158 11 [1,6,0,10,4,0,0,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7cf5a86ad25d754a31439883c618830c2),(128,p 0x7df7cf5a86ad25d7549314398834618830c2),(257,p 0x7df7cd5a862d25d54c9314398834518828c2),(128,p 0x7df7cc5a85ad25d544831431882c518828c2),(256,p 0x7df74c5a85ad255544831431882c518828c2),(129,p 0x1f6d72d6a2689e318a1c318818c2),(128,p 0x7d92d6b2279a318a1c318818c2)] ?_
  decide +kernel

theorem step4815 : Forces 16 158 11 [1,6,0,0,4,10,0,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x7df7cf5a86ad265528e614729134618830c2),(150,p 0x7df7cd5a862d25d528e612728f34618830c2),(301,p 0x7df7cd5a862d25d524e610728f34518828c2),(526,p 0x1f64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step10130 : Forces 16 158 12 [1,6,0,0,4,0,10,0,9,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step10131 : Forces 16 158 12 [1,6,11,0,4,0,10,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step10132 : Forces 16 158 12 [1,6,0,11,4,0,10,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(118,p 0x3efbe7ad43969325a0e54a31441883c718838c2),(117,p 0x3efbe7ad431692e5a0e549314398834618830c2),(471,p 0x3efbe6ad431692e520e4c8314398834518828c2),(235,p 0x3efb262d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step10133 : Forces 16 158 12 [1,6,0,0,4,11,10,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x3efbe7ad4356932520e290614829134618830c2),(150,p 0x3efbe6ad431692e520e290612828f34618830c2),(301,p 0x3efbe6ad431692e520e250610828f34518828c2),(526,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10134 : Forces 16 158 12 [1,6,0,0,4,0,10,11,9,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(33,p 0x3efbe7ad4316916b40b59ca92628f34518828c2),(383,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(33,p 0x3efbe6ad4316916b40b59c992628f2c518828c2),(150,p 0x1f7df356a18b48b5a0990628d2c518828c2),(283,p 0x1f7d9316a16b48b5a0890628d2c518828c2),(299,p 0x7df64b5a878e628b24318818c2),(150,p 0x7d95cb5a868c628b1c318818c2)] ?_
  decide +kernel

theorem step10135 : Forces 16 158 12 [1,6,0,0,4,0,10,0,9,8,11,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(172,p 0x3ef9ec58d62863125cb41c992628f34518828c2),(173,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(172,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10136 : Forces 16 158 12 [1,6,0,0,4,0,10,0,9,8,0,11,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3e7b587cf5a872d264b41ca9462913c718838c2),(608,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(338,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step10137 : Forces 16 158 12 [1,6,0,0,4,0,10,0,9,8,0,0,11,3,2] [] Required := by
  refine priced 9998 [(370,p 0x1f7cf5a87ad264b41ca9462913c618830c2),(371,p 0x1f6cc5a85ad254a41c88e628d2c518828c2),(92,p 0x1f64b5a85ad254941c78e628b2c318818c2),(186,p 0xdae5ad44c841c78c628b1c318818c2),(92,p 0xcae5ad44c841c68c628b1c318818c2),(185,p 0xc96b58842068c62891c318818c2)] ?_
  decide +kernel

theorem step4816 : Forces 16 158 11 [1,6,0,0,4,0,10,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10131⟩, step10132⟩, True.intro⟩, step10133⟩, True.intro⟩, step10134⟩, True.intro⟩, True.intro⟩, step10135⟩, step10136⟩, step10137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4817 : Forces 16 158 11 [1,6,0,0,4,0,0,10,9,8,0,0,0,3,2] [] Required := by
  refine priced 10004 [(87,p 0x7df7cf5a872d231682ea9462913c618830c2),(87,p 0x7df7cf5a872d231682ea94628f34618830c2),(87,p 0x7df7cf5a862d231682ea94628f34618830c2),(261,p 0x7df7cd5a862d22d682a990628f34518828c2),(174,p 0x7df7cc5a862d22d682a990628d2c518828c2),(87,p 0x7df64c5a85ad22d682a990628d2c518828c2),(608,p 0x7d92d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4818 : Forces 16 158 11 [1,6,0,0,4,0,0,0,9,8,10,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x7df3d8b1ec50c624baea92628f34618830c2),(1,p 0x7df3d8b1ac50c624baa990628f34518828c2),(1,p 0x1f318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step4819 : Forces 16 158 11 [1,6,0,0,4,0,0,0,9,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(18,p 0x7cf6b0f9eb50d5a4caea9462913c618830c2),(70,p 0x7cf6b0f9eb50c5a4caaa94628f3c618830c2),(70,p 0x7cf6b0f9eb50c5a4baaa94628f34618830c2),(17,p 0x7cf6b0f9ab50c5a4baa992628f34518828c2),(597,p 0x7cf6b0f9ab50c5a4baa990628f34518828c2),(17,p 0x7cf6b0f98b50c5a4baa990628f34518828c2),(299,p 0x3e7b5864b5a8aa678e628b24318818c2)] ?_
  decide +kernel

theorem step4820 : Forces 16 158 11 [1,6,0,0,4,0,0,0,9,8,0,0,10,3,2] [] Required := by
  refine priced 10004 [(435,p 0x3ef9eb50f5a4caea9462913c618830c2),(435,p 0x3ec96b50b5a4aa678e628b2c418820c2),(434,p 0x64b5ac99e68c628b1c318818c2)] ?_
  decide +kernel

theorem step1825 : Forces 16 158 10 [1,6,0,0,4,0,0,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4813⟩, step4814⟩, True.intro⟩, step4815⟩, step4816⟩, step4817⟩, True.intro⟩, True.intro⟩, step4818⟩, step4819⟩, step4820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1826 : Forces 16 158 10 [1,6,0,0,4,0,0,0,0,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(527,p 0xfbe7b163d8a32baea92628f34618830c2),(109,p 0xfbe7b16358a32bae990628f34518828c2),(54,p 0xfbe7b16358a32baa990628f34518828c2),(73,p 0xfbe7b16358a32baa890628d2c518828c2),(36,p 0xfbe6b16318a2ebaa88e628b2c518828c2),(55,p 0x7cc630aa688c630b1c318818c2),(245,p 0x7cc6309a278c63091c318818c2),(54,p 0x3dad2688e73891c318818c2)] ?_
  decide +kernel

theorem step1827 : Forces 16 158 10 [1,6,0,0,4,0,0,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 10004 [(253,p 0xf9ed61f3d6a32baaa92628f34618830c2),(404,p 0xf9ed61f3d6a32baa992628f34518828c2),(202,p 0xf9ed619316a2eaaa890628d2c518828c2),(151,p 0xf9ed6192d6a2aaa678e628b24318818c2),(152,p 0x1344739c18c6),(202,p 0x94a418c6)] ?_
  decide +kernel

theorem step1828 : Forces 16 158 10 [1,6,0,0,4,0,0,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x7df356a32baa990628f34518828c2),(1,p 0x6d72d6a2a9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step840 : Forces 16 158 9 [1,6,0,0,4,0,0,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1820⟩, step1821⟩, True.intro⟩, step1822⟩, step1823⟩, step1824⟩, step1825⟩, True.intro⟩, step1826⟩, step1827⟩, step1828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step841 : Forces 16 158 9 [1,6,0,0,4,0,0,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(532,p 0x1f7cf62cfb2bae992628f34618830c2),(106,p 0x1f7cf62cdb2bae992628f34518828c2),(213,p 0x1f7cf62ccaebaa990628d2c518828c2),(213,p 0xf6b4aa689e318c1c318818c2),(213,p 0x94a439ce)] ?_
  decide +kernel

theorem step842 : Forces 16 158 9 [1,6,0,0,4,0,0,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(342,p 0x1f3dac3efb2baaa92628f34618830c2),(555,p 0x1f3dac3ecb2aaa990628d2c518828c2),(43,p 0x1f3dac36cb2aaa990628d2c518828c2),(86,p 0x1f3dac32baaaa678e628b1c318818c2),(85,p 0xd6b4aa689e318c1c318818c2)] ?_
  decide +kernel

theorem step843 : Forces 16 158 9 [1,6,0,0,4,0,0,0,0,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(588,p 0xfbeeb2baa992628f34518828c2),(196,p 0xfbecaeaaa890628f2c518828c2),(66,p 0xeaebaa9a278e628b1c318818c2),(261,p 0xdaebaa9a278c628b1c318818c2),(262,p 0xcaebaa9a268c628b1c318818c2),(196,p 0xcaeaaa89e68c628b1c318818c2)] ?_
  decide +kernel

theorem step298 : Forces 16 158 7 [1,0,6,0,4,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(86,p 0x3efbefbecaea94628f1c831a3082),(158,p 0x3efbefb2baea92628f1c831a3082),(37,p 0x3efbedb2baa992628f18831a3082),(25,p 0x3efbedb2baa992628f1883162882),(183,p 0x3efbedb2baa990628f1883162882),(24,p 0x3efbecb2baa990628d1883162882),(135,p 0x3efbecaebaa990628d1883162882),(24,p 0x3efbecaeaaa990628d1883162882),(220,p 0x3efb6caeaaa890628d1483162882),(123,p 0x1f65755544f18c60e1882),(354,p 0x1d65755344f18c60e1882),(98,p 0x6d95d54d11ce70e1882)] ?_
  decide +kernel

theorem step299 : Forces 16 158 7 [1,0,0,6,4,0,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x3efbefb6baea94628731079a3082),(128,p 0x3efbefb6baea92628731069a3082),(257,p 0x3efbedb2baa99262873106962882),(128,p 0x3efbecaebaa89062863105962882),(256,p 0x3efbacaeaaa89062863105962882),(129,p 0x1f6d75d54d13c631438e1882),(128,p 0x1f65755544f34631438e1882),(641,p 0xa1082)] ?_
  decide +kernel

theorem step300 : Forces 16 158 7 [1,0,0,0,4,6,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 714 [(1,p 0x3efbefbacae51cc28e52269a3082),(2,p 0x3efbefb2bae51cc24e52269a3082),(33,p 0x3efbefb2bae51cc24e51e69a3082),(1,p 0x3efbefb2baa51cc24e51e69a3082),(2,p 0x3efbedb2baa51cc24e51e69a3082),(1,p 0x3efbedb2baa49cc20e51e69a3082),(10,p 0x3efbedb2baa49cc20e51e6962882),(2,p 0x3efbebaebaa49cc20e51e6962882),(1,p 0x3efaebaaaa649cc20e51e6962882),(4,p 0x3efaeaaaaa649cc20e51a48e1882),(1,p 0x3efaeaaaaa641cc20e51a48e1882),(28,p 0x7d95d54d11ce71238e1882)] ?_
  decide +kernel

theorem step301 : Forces 16 158 7 [1,0,0,0,4,0,6,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3efbefb2b96839524c51e79a3082),(56,p 0x3efbefb2b96839324c51e6962882),(28,p 0x3efbeeb2b96839324c51e6962882),(253,p 0x3efbeeb2b94839324c51e6962882),(28,p 0x3efbecaeb94839324c51a5962882),(84,p 0x3efbecaea94839320c51a5962882),(141,p 0x3efbacaea94839320c51a5962882),(84,p 0x3efbacaea94839120c51a5962882),(56,p 0x3edaebaa990838f1cc51638e1882),(56,p 0x3ecaeaaa890838631838e1882),(337,p 0x6b5a5494a438a1082)] ?_
  decide +kernel

theorem step302 : Forces 16 158 7 [1,0,0,0,4,0,0,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(279,p 0x3efbefb262505d528c52279a3082),(28,p 0x3efbefb25a5055324c51e69a3082),(7,p 0x3efbedae5a5055324c51a6962882),(181,p 0x3efbedae5a5055320c51a6962882),(7,p 0x3efbecae5a5055320c51a6962882),(154,p 0x3efbecae5a5055320c51a5962882),(188,p 0x3efbecae5a5055120c51a5962882),(140,p 0x3efaebaa525044d18c51648e1882),(146,p 0xfb2baa992941134631438e1882),(7,p 0x39ad14a50631838a1082)] ?_
  decide +kernel

theorem step303 : Forces 16 158 7 [1,0,0,0,4,0,0,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(22,p 0x3efbef9ea4995d528c52279a3082),(51,p 0x3efbef9ea4975d528c52279a3082),(22,p 0x3efbef9ea4975d528c51e69a3082),(227,p 0x3efbed98a49755324c51e6962882),(276,p 0x3efbed98a49755320c51e6962882),(226,p 0x3efbec98a49755320c51e6962882),(35,p 0x3efb2b96a49554f1cc51a5962882),(60,p 0x3efaeb96a4954cf1cc51648e1882),(51,p 0x3ecaea94a49344d18c51638e1882),(197,p 0xfb2baa52924cf34631438e1882),(196,p 0x35ad14a50739c38a1082)] ?_
  decide +kernel

theorem step304 : Forces 16 158 7 [1,0,0,0,4,0,0,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(19,p 0x3efbe7ad46d95d528c51e79a3082),(18,p 0x3efbe7ad46575d528c51e69a3082),(375,p 0x3efbe7ad46575d524c51e69a3082),(131,p 0x3efbe7ad465755320c51e6962882),(262,p 0x3efb662d45d555120c51a5962882),(150,p 0x3efb25ad45d54cf1cc51658e1882),(112,p 0x3edae5ad455344f18c51638e1882),(94,p 0xfb25ad65513c631838e1882)] ?_
  decide +kernel

theorem step305 : Forces 16 158 7 [1,0,0,0,4,0,0,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 9997 [(408,p 0x3ef9ec59f6575d524c51e69a3082),(408,p 0x3ef9ec59b65755320c51e6962882),(204,p 0x3e631855344f18c61238e1882),(409,p 0x1ad69344739c38a1082)] ?_
  decide +kernel

theorem step306 : Forces 16 158 7 [1,0,0,0,4,0,0,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(85,p 0x3e7b587df7d965528c51e79e3882),(7,p 0x3e7b587df6d95d524c51e69a3082),(45,p 0x3e7b587df6d955524c51e69a3082),(74,p 0x3e7b587df65955524c51e69a3082),(39,p 0x3e7b587df65955520c51e69a3082),(6,p 0x3e7b587df65955520c51e6962882),(237,p 0x3e7b587db65755320c51e6962882),(201,p 0x3e7b587d965555320c51a6962882),(352,p 0x3e7b586595554d11cc5164922082),(55,p 0x3e7b5865555344f18c51238e1882),(30,p 0x12948631838a1082),(694,p 0xa1082)] ?_
  decide +kernel

theorem step307 : Forces 16 158 7 [1,0,0,0,4,0,0,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 9997 [(51,p 0x1f7df6575d524c51e79a3082),(204,p 0x1f7df6575d524c51e69a3082),(51,p 0x1f7dd65755524c51e69a3082),(408,p 0x1f7db65755320c51e6962882),(102,p 0x1f7d95d755120c51a5962882),(102,p 0x1f5d75534cf1cc51648e1882),(51,p 0x1b5d555344f1cc51638e1882),(102,p 0x195d55533cd18c51238e1882),(51,p 0x65755344f18c61238e1882),(256,p 0x55344739c38a1082)] ?_
  decide +kernel

theorem step308 : Forces 16 158 7 [1,0,0,0,0,4,0,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 118 [(4,p 0x7df7df6575ca39899e69a3082),(4,p 0x7df7db65754939889e6962882),(4,p 0x7df6575d54c83987964922082),(2,p 0x1f65755344739c59238e1882),(7,p 0xa1082)] ?_
  decide +kernel

theorem step844 : Forces 16 158 9 [1,6,0,0,0,4,0,0,0,0,0,0,0,3,2] [8] Required := by
  refine priced 118 [(4,p 0x3efbefb2bae51cc4cf34618830c2),(4,p 0x3efbedb2baa49cc44f34518828c2),(4,p 0x3efb2baeaa641cc3cb24418820c2),(2,p 0xfb2baa9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
