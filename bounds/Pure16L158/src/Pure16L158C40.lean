import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6338 : Forces 16 158 12 [1,3,0,0,6,0,9,0,8,0,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step6339 : Forces 16 158 12 [1,3,11,0,6,0,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6340 : Forces 16 158 12 [1,3,0,11,6,0,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 12 15 17 ?_
  decide +kernel

theorem step6341 : Forces 16 158 12 [1,3,0,0,6,11,9,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6342 : Forces 16 158 12 [1,3,0,0,6,0,9,11,8,0,0,0,10,5,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7db314916a40a51c992628f2c518828c2),(381,p 0x1f7d92d4916a40a51c992628f2c518828c2),(285,p 0x1f7d92d4916a40a51c990628d2c518828c2),(96,p 0xfb2b94a48a52078c628b1c318818c2),(190,p 0x6575ca52478c628b1c318818c2),(191,p 0x657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step11762 : Forces 16 158 13 [1,3,0,0,6,0,9,0,8,11,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11763 : Forces 16 158 13 [1,3,12,0,6,0,9,0,8,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11764 : Forces 16 158 13 [1,3,0,12,6,0,9,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11765 : Forces 16 158 13 [1,3,0,0,6,12,9,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0xfbe7ad431692e5a0e290612828f34618830c2),(666,p 0x1b2d6b12840b1c318818c2)] ?_
  decide +kernel

theorem step11766 : Forces 16 158 13 [1,3,0,0,6,0,9,12,8,11,0,0,10,5,2] [] Required := by
  refine priced 10002 [(541,p 0x7df356a18b48b5a0992628f2c518828c2),(360,p 0x7df316a16b48b5a0990628f2c518828c2),(180,p 0x1b5cb5a878c628b1c318818c2),(180,p 0x64b5ac78c628b1c318818c2),(271,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step17153 : Forces 16 158 14 [1,3,0,0,6,0,9,0,8,11,12,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17154 : Forces 16 158 14 [1,3,13,0,6,0,9,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17155 : Forces 16 158 14 [1,3,0,13,6,0,9,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step17156 : Forces 16 158 14 [1,3,0,0,6,13,9,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step17157 : Forces 16 158 14 [1,3,0,0,6,0,9,13,8,11,12,0,10,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17158 : Forces 16 158 14 [1,3,0,0,6,0,9,0,8,11,12,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step11767 : Forces 16 158 13 [1,3,0,0,6,0,9,0,8,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step17153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17154⟩, step17155⟩, True.intro⟩, step17156⟩, True.intro⟩, step17157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11768 : Forces 16 158 13 [1,3,0,0,6,0,9,0,8,11,0,12,10,5,2] [] Required := by
  refine priced 10002 [(179,p 0x7cd5a862d254a41c990628f2c518828c2),(535,p 0x7cc5a862d254a41c990628f2c518828c2),(179,p 0x7cc5a862d254a41c990628d2c518828c2),(178,p 0x64b5a85ad254941c78e628b24318818c2),(358,p 0x325ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6343 : Forces 16 158 12 [1,3,0,0,6,0,9,0,8,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step11762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11763⟩, step11764⟩, True.intro⟩, step11765⟩, True.intro⟩, step11766⟩, True.intro⟩, True.intro⟩, step11767⟩, step11768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11769 : Forces 16 158 13 [1,3,0,0,6,0,9,0,8,0,11,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11770 : Forces 16 158 13 [1,3,12,0,6,0,9,0,8,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11771 : Forces 16 158 13 [1,3,0,12,6,0,9,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0xf9ec59f35492e5a0e54931441883c718838c2),(509,p 0xf9ec59b31492e520e4c8314398834518828c2),(339,p 0xf9ec5992d492e520e4c831439882c518828c2),(113,p 0xf98c5972d492a4a0e44731439882c518828c2),(56,p 0x14a508420318c)] ?_
  decide +kernel

theorem step11772 : Forces 16 158 13 [1,3,0,0,6,12,9,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 49 [(1,p 0xf9ec59f35492e5a0e290612828f3c618830c2),(3,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2),(1,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step11773 : Forces 16 158 13 [1,3,0,0,6,0,9,12,8,0,11,0,10,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step17159 : Forces 16 158 14 [1,3,0,0,6,0,9,0,8,12,11,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17160 : Forces 16 158 14 [1,3,13,0,6,0,9,0,8,12,11,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17161 : Forces 16 158 14 [1,3,0,13,6,0,9,0,8,12,11,0,10,5,2] [] Required := by
  refine priced 10003 [(64,p 0x7cf62c7b143d89325a0e54a31449883c718838c2),(509,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(191,p 0x3e7b16318a2e520e4c831439882c518828c2),(319,p 0x1f318b2a4a0e44731431882c418820c2)] ?_
  decide +kernel

theorem step17162 : Forces 16 158 14 [1,3,0,0,6,13,9,0,8,12,11,0,10,5,2] [] Required := by
  refine priced 10000 [(323,p 0x7cf62c7b1435892e5a0e290612829134618830c2),(322,p 0x7cf62c6b1431892e520e250612828f34518828c2),(968,p 0x358c12840b1c318818c2)] ?_
  decide +kernel

theorem step17163 : Forces 16 158 14 [1,3,0,0,6,0,9,13,8,12,11,0,10,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step17164 : Forces 16 158 14 [1,3,0,0,6,0,9,0,8,12,11,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step11774 : Forces 16 158 13 [1,3,0,0,6,0,9,0,8,12,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step17159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17160⟩, step17161⟩, True.intro⟩, step17162⟩, True.intro⟩, step17163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11775 : Forces 16 158 13 [1,3,0,0,6,0,9,0,8,0,11,12,10,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3e62925cb41ca92628f3c618830c2),(400,p 0x3662925ca41c990628f2c518828c2),(133,p 0x2e5a9254941c88e628b2c418820c2),(133,p 0x2e5a9254941c88e628b24418820c2),(134,p 0x2e5a924c941c88e628b24418820c2),(133,p 0x2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6344 : Forces 16 158 12 [1,3,0,0,6,0,9,0,8,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step11769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11770⟩, step11771⟩, True.intro⟩, step11772⟩, True.intro⟩, step11773⟩, True.intro⟩, step11774⟩, True.intro⟩, step11775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6345 : Forces 16 158 12 [1,3,0,0,6,0,9,0,8,0,0,11,10,5,2] [] Required := by
  refine priced 10001 [(690,p 0xfb662925ca41c990628f34518828c2),(344,p 0xcae5a9254941c88e628b24418820c2),(345,p 0xcae52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step2804 : Forces 16 158 11 [1,3,0,0,6,0,9,0,8,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step6338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6339⟩, step6340⟩, True.intro⟩, step6341⟩, True.intro⟩, step6342⟩, True.intro⟩, step6343⟩, step6344⟩, step6345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1254 : Forces 16 158 10 [1,3,0,0,6,0,0,9,8,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(101,p 0xfbefbe6a9231482ea94629134618830c2),(152,p 0xfbefb662922d482aa92628f34618830c2),(202,p 0xfbefb662922d482a992628d2c518828c2),(252,p 0xfbefb262922d482a990628d2c518828c2),(202,p 0xfbeeb25a922d482a990628d2c518828c2),(101,p 0x7db5d529492278c628b1c318818c2),(253,p 0x7d95d529491e68c628b1c318818c2)] ?_
  decide +kernel

theorem step2805 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4baea92628f34618830c2),(4,p 0xfbef9ab50c5a4baa990628f34518828c2),(4,p 0xfbec96b50b5a4aa688e628b24418820c2),(2,p 0x7d92d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step6346 : Forces 16 158 12 [1,3,10,0,6,0,0,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25d754931478c41862083102),(4,p 0x7df7cd5a862d25d54c831478c41852082902),(4,p 0x7df64b5a85ad255344731458841842082102),(2,p 0x3ec96b5913c63182108)] ?_
  decide +kernel

theorem step6347 : Forces 16 158 12 [1,3,10,11,6,0,0,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step6348 : Forces 16 158 12 [1,3,10,0,6,11,0,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11776 : Forces 16 158 13 [1,3,10,0,6,0,11,0,8,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11777 : Forces 16 158 13 [1,3,10,12,6,0,11,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11778 : Forces 16 158 13 [1,3,10,0,6,12,11,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step11779 : Forces 16 158 13 [1,3,10,0,6,0,11,12,8,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step11780 : Forces 16 158 13 [1,3,10,0,6,0,11,0,8,9,12,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b143589325a0e54931478c41862083102),(2,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(1,p 0xfbe6b16318a2e520e44731468a41852082902),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step11781 : Forces 16 158 13 [1,3,10,0,6,0,11,0,8,9,0,12,0,5,2] [] Required := by
  refine priced 10002 [(143,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(428,p 0x1f3dac3662d431692a520e44731468a41852082902),(429,p 0x1f3dac3262d42d692a4a0e44731468a41852082902),(2286,p 0x35ad16b588420318c)] ?_
  decide +kernel

theorem step11782 : Forces 16 158 13 [1,3,10,0,6,0,11,0,8,9,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6349 : Forces 16 158 12 [1,3,10,0,6,0,11,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11777⟩, True.intro⟩, step11778⟩, True.intro⟩, step11779⟩, True.intro⟩, True.intro⟩, step11780⟩, step11781⟩, step11782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6350 : Forces 16 158 12 [1,3,10,0,6,0,0,11,8,9,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x3efbe6ad4316916b41754931478c41862083102),(1,p 0x3efbe62d4316916b4154c831468a41852082902),(3,p 0xeb25ad63c63182108)] ?_
  decide +kernel

theorem step6351 : Forces 16 158 12 [1,3,10,0,6,0,0,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x3ef9ec58f62863125d754931478c41862083102),(1,p 0x3ef9ec58d62863125d54c831478c41852082902),(1,p 0xf98c6113c63182108),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step6352 : Forces 16 158 12 [1,3,10,0,6,0,0,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10005 [(215,p 0x3e7b587cf5a86ad25d554931478c41862083102),(108,p 0x3e7b587cd5a862d25d554931478c41862083102),(645,p 0x3e7b586cc5a862d255544731468a41852082902),(1290,p 0x1ad68b5ac89e318c),(323,p 0xd6b489e318c)] ?_
  decide +kernel

theorem step6353 : Forces 16 158 12 [1,3,10,0,6,0,0,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5913c63182108)] ?_
  decide +kernel

theorem step2806 : Forces 16 158 11 [1,3,10,0,6,0,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6347⟩, True.intro⟩, step6348⟩, step6349⟩, step6350⟩, True.intro⟩, True.intro⟩, step6351⟩, step6352⟩, step6353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2807 : Forces 16 158 11 [1,3,0,10,6,0,0,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 5001 [(52,p 0x7df7cd5a862d25d54c9314398834618830c2),(366,p 0x7df7cd5a862d25d54c8314398834518828c2),(52,p 0x7df64c5a85ad25d54c8314398834518828c2),(13,p 0x7df64b5a85ad255544731431882c518828c2),(13,p 0x3edae5ad42d692a9a2398a24418820c2)] ?_
  decide +kernel

theorem step2808 : Forces 16 158 11 [1,3,0,0,6,10,0,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x7df7cf5a86ad265728e61472913c718838c2),(222,p 0x7df7cf5a86ad265528e614729134618830c2),(111,p 0x7df7cf5a86ad25d528e614729134618830c2),(112,p 0x7df7cf5a862d25d528e614728f34618830c2),(111,p 0x7df7ce5a862d25d528e612728f34618830c2),(555,p 0x1f64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step6354 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11783 : Forces 16 158 13 [1,3,11,0,6,0,10,0,8,9,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step11784 : Forces 16 158 13 [1,3,11,12,6,0,10,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step11785 : Forces 16 158 13 [1,3,11,0,6,12,10,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step11786 : Forces 16 158 13 [1,3,11,0,6,0,10,12,8,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step11787 : Forces 16 158 13 [1,3,11,0,6,0,10,0,8,9,12,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62c7b143589325a0e54931478c41862083102),(2,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(1,p 0xfbe6b16318a2e520e44731468a41852082902),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17165 : Forces 16 158 14 [1,3,11,0,6,0,10,0,8,9,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17166 : Forces 16 158 14 [1,3,11,13,6,0,10,0,8,9,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17167 : Forces 16 158 14 [1,3,11,0,6,13,10,0,8,9,0,12,0,5,2] [] Required := by
  refine priced 10001 [(440,p 0xf9ed61f3d6a1ab4992d0714830a41488e41872083902),(126,p 0xf9ed61f3d6a1ab4992d0714830a41478c41862083102),(63,p 0x1f3dac325ad454941c2908),(755,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step17168 : Forces 16 158 14 [1,3,11,0,6,0,10,13,8,9,0,12,0,5,2] [] Required := by
  refine priced 9999 [(182,p 0xf9ed61f3d6a18b48c5a05ace54a31478c41862083102),(545,p 0x7cf6b0f98b50c5a45ad04c831468a41852082902),(303,p 0x3e7b586cc5a85ad244831468a41852082902),(788,p 0xd6b4318c)] ?_
  decide +kernel

theorem step17169 : Forces 16 158 14 [1,3,11,0,6,0,10,0,8,9,13,12,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17170 : Forces 16 158 14 [1,3,11,0,6,0,10,0,8,9,0,12,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step11788 : Forces 16 158 13 [1,3,11,0,6,0,10,0,8,9,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17166⟩, True.intro⟩, step17167⟩, True.intro⟩, step17168⟩, True.intro⟩, True.intro⟩, step17169⟩, True.intro⟩, step17170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11789 : Forces 16 158 13 [1,3,11,0,6,0,10,0,8,9,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6355 : Forces 16 158 12 [1,3,11,0,6,0,10,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11784⟩, True.intro⟩, step11785⟩, True.intro⟩, step11786⟩, True.intro⟩, True.intro⟩, step11787⟩, step11788⟩, step11789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6356 : Forces 16 158 12 [1,3,0,11,6,0,10,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step6357 : Forces 16 158 12 [1,3,0,0,6,11,10,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step6358 : Forces 16 158 12 [1,3,0,0,6,0,10,11,8,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(118,p 0x3efbe7ad4356918b40b59ca92628f34518828c2),(157,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(118,p 0x3efbe6ad4316916b40b59ca92628f2c518828c2),(589,p 0x1f7db316a16b48b5a0990628d2c518828c2),(197,p 0x7df64b5a878c628b1c318818c2),(98,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step6359 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,9,11,0,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x3ef9ec58f6286b125cb41ca92628f3c618830c2),(322,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(161,p 0x3ef9ec58d62863125cb41c990628f2c518828c2),(162,p 0x3e63184c841c78c628b1c318818c2),(484,p 0xd6b418c6)] ?_
  decide +kernel

theorem step11790 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17171 : Forces 16 158 14 [1,3,12,0,6,0,10,0,8,9,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17172 : Forces 16 158 14 [1,3,12,13,6,0,10,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17173 : Forces 16 158 14 [1,3,12,0,6,13,10,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(440,p 0xf9ed61f3d6a1ab4992d0714830a41488e41872083902),(126,p 0xf9ed61f3d6a1ab4992d0714830a41478c41862083102),(63,p 0x1f3dac325ad454941c2908),(755,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step17174 : Forces 16 158 14 [1,3,12,0,6,0,10,13,8,9,0,11,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x7cf6b0f9ab50c5a45ad04c931478a41852082902),(286,p 0x3e7b586cc5a85ad24c831468a41852082902),(143,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17175 : Forces 16 158 14 [1,3,12,0,6,0,10,0,8,9,13,11,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step19844 : Forces 16 158 15 [1,3,12,0,6,0,10,0,8,9,0,11,13,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step19845 : Forces 16 158 15 [1,3,12,14,6,0,10,0,8,9,0,11,13,5,2] [] Required := by
  refine collision 3 5 12 15 20 ?_
  decide +kernel

theorem step19846 : Forces 16 158 15 [1,3,12,0,6,14,10,0,8,9,0,11,13,5,2] [] Required := by
  refine collision 4 6 12 15 20 ?_
  decide +kernel

theorem step19847 : Forces 16 158 15 [1,3,12,0,6,0,10,14,8,9,0,11,13,5,2] [] Required := by
  refine collision 7 10 11 15 31 ?_
  decide +kernel

theorem step19848 : Forces 16 158 15 [1,3,12,0,6,0,10,0,8,9,14,11,13,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step17176 : Forces 16 158 14 [1,3,12,0,6,0,10,0,8,9,0,11,13,5,2] [] Required := by
  refine splitGap ?_ step19844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19845⟩, True.intro⟩, step19846⟩, True.intro⟩, step19847⟩, True.intro⟩, True.intro⟩, step19848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11791 : Forces 16 158 13 [1,3,12,0,6,0,10,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step17171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17172⟩, True.intro⟩, step17173⟩, True.intro⟩, step17174⟩, True.intro⟩, True.intro⟩, step17175⟩, True.intro⟩, step17176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11792 : Forces 16 158 13 [1,3,0,12,6,0,10,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11793 : Forces 16 158 13 [1,3,0,0,6,12,10,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 9999 [(213,p 0x1f3dac3e7ad43d692e5a0e29061482913c718838c2),(425,p 0x1f3dac3e7ad431692e5a0e290612828f34618830c2),(426,p 0xf9ad60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step11794 : Forces 16 158 13 [1,3,0,0,6,0,10,12,8,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(312,p 0x1f3dac3e6ad4316916b40b59ca92628f34518828c2),(1,p 0x1f3dac3e6ad4316916b40b59ca92628f2c518828c2),(312,p 0xf9ed61f356a18b48b5a0990628f2c518828c2),(313,p 0x7cf6b0c98b50b5a4890628b2c418820c2),(312,p 0x7cf6b0c96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step11795 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,9,12,11,0,5,2] [] Required := by
  refine priced 9998 [(128,p 0x1f3dac1ed58f6a86b525cb41ca94628f3c618830c2),(128,p 0x1f3dac1ed58f6a86b525cb41ca92628f34618830c2),(257,p 0xf9ed60f6ac6b545ca41c992628f34518828c2),(128,p 0x7cf6b07b565ca41c890628d2c518828c2),(256,p 0x7cf6b0735654a41c890628d2c518828c2),(129,p 0x3e6b584c841c78c628b1c318818c2),(128,p 0x7b5a21081a318a1c318818c2)] ?_
  decide +kernel

theorem step11796 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6360 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step11790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11791⟩, step11792⟩, True.intro⟩, step11793⟩, True.intro⟩, step11794⟩, True.intro⟩, True.intro⟩, step11795⟩, True.intro⟩, step11796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11797 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,9,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11798 : Forces 16 158 13 [1,3,12,0,6,0,10,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11799 : Forces 16 158 13 [1,3,0,12,6,0,10,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 12 15 18 ?_
  decide +kernel

theorem step11800 : Forces 16 158 13 [1,3,0,0,6,12,10,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step11801 : Forces 16 158 13 [1,3,0,0,6,0,10,12,8,9,0,0,11,5,2] [] Required := by
  refine priced 10002 [(541,p 0x7df356a18b48b5a0992628f2c518828c2),(360,p 0x7df316a16b48b5a0990628f2c518828c2),(180,p 0x1b5cb5a878c628b1c318818c2),(180,p 0x64b5ac78c628b1c318818c2),(271,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step11802 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,9,12,0,11,5,2] [] Required := by
  refine priced 10002 [(377,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(378,p 0xf9ec58d62863125ca41c990628f34518828c2),(377,p 0x63184c841c68c628b1c318818c2),(189,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step11803 : Forces 16 158 13 [1,3,0,0,6,0,10,0,8,9,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6361 : Forces 16 158 12 [1,3,0,0,6,0,10,0,8,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step11797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11798⟩, step11799⟩, True.intro⟩, step11800⟩, True.intro⟩, step11801⟩, True.intro⟩, True.intro⟩, step11802⟩, step11803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2809 : Forces 16 158 11 [1,3,0,0,6,0,10,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step6354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6355⟩, step6356⟩, True.intro⟩, step6357⟩, True.intro⟩, step6358⟩, True.intro⟩, True.intro⟩, step6359⟩, step6360⟩, step6361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2810 : Forces 16 158 11 [1,3,0,0,6,0,0,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(256,p 0x7df7cf5a86ad231682ea94628f34618830c2),(65,p 0x7df7cf5a862d231682aa92628f34618830c2),(32,p 0x7df7cc5a862d22d682a990628d2c518828c2),(544,p 0x7df74c5a85ad22d682a990628d2c518828c2),(129,p 0x7dd2d6b2268c628b1c318818c2),(192,p 0x7d92d6b1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step2811 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,9,10,0,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x7df3d8b1ec50d624caea92628f34618830c2),(389,p 0x7df3d8b1ec50c624baea92628f34618830c2),(247,p 0x7df3d8b1ac50c624baa990628f34518828c2),(35,p 0x3ef98c58c628baa88e628b2c518828c2),(142,p 0x1f318c2688c630b1c318818c2),(282,p 0x1f318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step6362 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb50c5a4baea92628f34618830c2),(4,p 0x7cf6b0f9ab50c5a4baa990628f34518828c2),(4,p 0x7cf6b0c96b50b5a4aa688e628b24418820c2),(2,p 0x7b5a2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step6363 : Forces 16 158 12 [1,3,11,0,6,0,0,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(260,p 0x3e7b587cf5a87ad265754a31478e41862083102),(65,p 0x3e7b587cf5a86ad25d554931478c41862083102),(65,p 0x3e7b587ce5a862d25d554931478c41862083102),(519,p 0x3e7b586cc5a862d255544731468a41852082902),(909,p 0xd6b489e318c)] ?_
  decide +kernel

theorem step6364 : Forces 16 158 12 [1,3,0,11,6,0,0,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step6365 : Forces 16 158 12 [1,3,0,0,6,11,0,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step11804 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,9,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17177 : Forces 16 158 14 [1,3,12,0,6,0,11,0,8,9,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17178 : Forces 16 158 14 [1,3,12,13,6,0,11,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17179 : Forces 16 158 14 [1,3,12,0,6,13,11,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0xf9ed61f3d6a1cb4992d0714830a41488e41872083902),(555,p 0x1f35ac16b5894202108)] ?_
  decide +kernel

theorem step17180 : Forces 16 158 14 [1,3,12,0,6,0,11,13,8,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x7cf6b0f9ab50c5a45ad04c931478a41852082902),(286,p 0x3e7b586cc5a85ad24c831468a41852082902),(143,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step17181 : Forces 16 158 14 [1,3,12,0,6,0,11,0,8,9,13,10,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17182 : Forces 16 158 14 [1,3,12,0,6,0,11,0,8,9,0,10,13,5,2] [] Required := by
  refine priced 10001 [(536,p 0x3e6ad431692e520e4c831468a41852082902),(357,p 0x3662d42d692a520e44731468a41852082902),(178,p 0x64b5a8a90838f1cc5162106),(1429,p 0xb5ac42103463142108)] ?_
  decide +kernel

theorem step11805 : Forces 16 158 13 [1,3,12,0,6,0,11,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step17177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17178⟩, True.intro⟩, step17179⟩, True.intro⟩, step17180⟩, True.intro⟩, True.intro⟩, step17181⟩, True.intro⟩, step17182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11806 : Forces 16 158 13 [1,3,0,12,6,0,11,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 10001 [(54,p 0x1f3dac3e6ad431692e520e54931441883c718838c2),(784,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(54,p 0x1f3dac3e6ad431692a520e4c8314398834518828c2),(81,p 0xf9ed6192d6a2a4a0e447314398834518828c2)] ?_
  decide +kernel

theorem step11807 : Forces 16 158 13 [1,3,0,0,6,12,11,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 2501 [(125,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(14,p 0x1f3dac3e6ad431692e520e290612828f34618830c2),(97,p 0xf9cd60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step11808 : Forces 16 158 13 [1,3,0,0,6,0,11,12,8,9,0,10,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step11809 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,9,12,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(4,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(4,p 0x3e7b5854941c88e628b24418820c2),(2,p 0x7b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step11810 : Forces 16 158 13 [1,3,0,0,6,0,11,0,8,9,0,10,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step6366 : Forces 16 158 12 [1,3,0,0,6,0,11,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step11804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11805⟩, step11806⟩, True.intro⟩, step11807⟩, True.intro⟩, step11808⟩, True.intro⟩, True.intro⟩, step11809⟩, True.intro⟩, step11810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6367 : Forces 16 158 12 [1,3,0,0,6,0,0,11,8,9,0,10,0,5,2] [] Required := by
  refine priced 10002 [(165,p 0x3e7b587cf5a86ad231682aa92628f34618830c2),(184,p 0x3e7b587cd5a862d22d682aa92628f34618830c2),(542,p 0x3e7b5874c5a862d22d682a990628d2c518828c2),(156,p 0xf9ed6192d6a2678c628b1c318818c2),(119,p 0x3e73582d6b2268c628b1c318818c2),(37,p 0x3e6b582d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step6368 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed58f6a8baea92628f34618830c2),(4,p 0x1f3dac1ed58d6a8baa990628f34518828c2),(4,p 0x7cf6b0aa688e628b24418820c2),(2,p 0x3dad2278c63091c318818c2)] ?_
  decide +kernel

theorem step6369 : Forces 16 158 12 [1,3,0,0,6,0,0,0,8,9,0,10,11,5,2] [] Required := by
  refine priced 9996 [(40,p 0xf9cb50c5a4baaa92628f34618830c2),(648,p 0xf9ab50c5a4baa990628f34518828c2),(162,p 0x64b5a8aa678e628d24418820c2),(81,p 0x64b5a8aa678e628b1c318818c2),(526,p 0x64b5a89a278c628b1c318818c2),(81,p 0xb5ac9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step2812 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step6362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6363⟩, step6364⟩, True.intro⟩, step6365⟩, step6366⟩, step6367⟩, True.intro⟩, True.intro⟩, step6368⟩, True.intro⟩, step6369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2813 : Forces 16 158 11 [1,3,0,0,6,0,0,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step1255 : Forces 16 158 10 [1,3,0,0,6,0,0,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2806⟩, step2807⟩, True.intro⟩, step2808⟩, step2809⟩, step2810⟩, True.intro⟩, True.intro⟩, step2811⟩, step2812⟩, step2813⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
