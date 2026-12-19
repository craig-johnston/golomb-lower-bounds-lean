import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1809 : Forces 16 158 10 [1,6,0,0,4,0,0,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524baea92628f34618830c2),(4,p 0x1f7df6cc524baa990628f34518828c2),(4,p 0x1f7d95cb524aa688e628b24418820c2),(2,p 0x1f657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step1810 : Forces 16 158 10 [1,6,9,0,4,0,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(714,p 0xfbefb262925d54c831478c41852082902),(238,p 0xfbefb262925d54c831468a41852082902),(477,p 0x7d95d529492279a318a),(238,p 0xa52839ce)] ?_
  decide +kernel

theorem step1811 : Forces 16 158 10 [1,6,0,9,4,0,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(60,p 0xfbefbe6a9265754a31449883c718838c2),(121,p 0xfbefbe62925d7549314398834618830c2),(602,p 0xfbefb662925d54c8314398834518828c2),(181,p 0xfbecae5a9255544731431882c518828c2),(120,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step1812 : Forces 16 158 10 [1,6,0,0,4,9,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 196 [(5,p 0xfbefbe6a925d528e612728f34618830c2),(3,p 0xfbefb662925d528e612728f34618830c2),(4,p 0xfbefb662925d524e612728f34518828c2),(1,p 0xfbefb662925d524e610728f2c518828c2),(3,p 0xfbefb262925d524e610728f2c518828c2),(8,p 0x7d95d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step4776 : Forces 16 158 11 [1,6,0,0,4,0,9,0,8,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10066 : Forces 16 158 12 [1,6,10,0,4,0,9,0,8,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10067 : Forces 16 158 12 [1,6,10,11,4,0,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10068 : Forces 16 158 12 [1,6,10,0,4,11,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(377,p 0x3efbef98a4972d0714830941478c41862083102),(378,p 0x3efbed98a497290712830841478c41852082902),(377,p 0xfb2baa52924c841c2908),(189,p 0xfb2b94a5084202108)] ?_
  decide +kernel

theorem step10069 : Forces 16 158 12 [1,6,10,0,4,0,9,11,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x3efbec98a48b520528e4c931468a41852082902),(278,p 0x3efb2b96a48a520528e44831468a41852082902),(278,p 0x7d95d529491a318a)] ?_
  decide +kernel

theorem step16327 : Forces 16 158 13 [1,6,10,0,4,0,9,0,8,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16328 : Forces 16 158 13 [1,6,10,12,4,0,9,0,8,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step16329 : Forces 16 158 13 [1,6,10,0,4,12,9,0,8,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step16330 : Forces 16 158 13 [1,6,10,0,4,0,9,12,8,11,0,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x1f7df3d6a18b48b5a05ace54931478c41862083102),(451,p 0xfbef98b50c5a45ad04c831468a41852082902),(270,p 0x7df64c5a85ad244831468a41852082902),(360,p 0x7d92d6b1a318a)] ?_
  decide +kernel

theorem step16331 : Forces 16 158 13 [1,6,10,0,4,0,9,0,8,11,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16332 : Forces 16 158 13 [1,6,10,0,4,0,9,0,8,11,0,12,0,3,2] [] Required := by
  refine priced 196 [(3,p 0x1f3dac3e7ad43d69325a0e54a31488e41872083902),(8,p 0x1f3dac3e72d431692e520e4c931478c41852082902),(4,p 0x1f3dac3a62d42d692a520e44831468a41852082902),(1,p 0x1f3dac3662d42d692a520e44831468a41852082902),(4,p 0x3e7b5864b5a8a92838f1cc5162106)] ?_
  decide +kernel

theorem step16333 : Forces 16 158 13 [1,6,10,0,4,0,9,0,8,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10070 : Forces 16 158 12 [1,6,10,0,4,0,9,0,8,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16328⟩, True.intro⟩, step16329⟩, True.intro⟩, step16330⟩, True.intro⟩, True.intro⟩, step16331⟩, step16332⟩, step16333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10071 : Forces 16 158 12 [1,6,10,0,4,0,9,0,8,0,11,0,0,3,2] [] Required := by
  refine priced 10000 [(500,p 0x3ef9ec59f31492e5a0e4c931478c41862083102),(167,p 0x3ef9ec59931492e520e4c931478c41852082902),(166,p 0x3ef9ec5992d492e520e44831468a41852082902),(167,p 0xf98c617294926420e3463142108),(167,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step10072 : Forces 16 158 12 [1,6,10,0,4,0,9,0,8,0,0,11,0,3,2] [] Required := by
  refine priced 10001 [(444,p 0x3e7b587db31492e520e4c931478c41852082902),(223,p 0x3e7b587db31492e520e4c831478c41852082902),(222,p 0x3e7b587d931492a520e4c831478a41852082902),(222,p 0x3e7b586572949264a0e3c73142908)] ?_
  decide +kernel

theorem step10073 : Forces 16 158 12 [1,6,10,0,4,0,9,0,8,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4777 : Forces 16 158 11 [1,6,10,0,4,0,9,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10067⟩, True.intro⟩, step10068⟩, True.intro⟩, step10069⟩, True.intro⟩, step10070⟩, step10071⟩, step10072⟩, step10073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4778 : Forces 16 158 11 [1,6,0,10,4,0,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7df35492e5a0e54a31439883c618830c2),(128,p 0x7df7df35492e5a0e549314398834618830c2),(257,p 0x7df7db31492e520e4c9314398834518828c2),(128,p 0x7df7d92d492e520e44831431882c518828c2),(256,p 0x7df7592d492a520e44831431882c518828c2),(129,p 0x3edaeb94a49321071e318a1c318818c2),(128,p 0xfb2baa529221081a318a1c318818c2)] ?_
  decide +kernel

theorem step4779 : Forces 16 158 11 [1,6,0,0,4,10,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x7df7df354932520e290614829134618830c2),(150,p 0x7df7db31492e520e290612828f34618830c2),(301,p 0x7df7db31492e520e250610828f34518828c2),(526,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step4780 : Forces 16 158 11 [1,6,0,0,4,0,9,10,8,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7df354916a40b51ca94628f3c618830c2),(128,p 0x7df7df354916a40b51ca92628f34618830c2),(257,p 0x7df7db314916a40a51c992628f34518828c2),(128,p 0x7df7d92d4916a40a51c890628d2c518828c2),(256,p 0x7df7592d4914a40a51c890628d2c518828c2),(129,p 0x1f6d75ca52478c628b1c318818c2),(128,p 0x7d95d529491a318a1c318818c2)] ?_
  decide +kernel

theorem step10074 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,10,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step10075 : Forces 16 158 12 [1,6,11,0,4,0,9,0,8,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step10076 : Forces 16 158 12 [1,6,0,11,4,0,9,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(118,p 0x3efbe7ad43969325a0e54a31441883c718838c2),(117,p 0x3efbe7ad431692e5a0e549314398834618830c2),(471,p 0x3efbe6ad431692e520e4c8314398834518828c2),(235,p 0x3efb262d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step10077 : Forces 16 158 12 [1,6,0,0,4,11,9,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x3efbe7ad4356932520e290614829134618830c2),(150,p 0x3efbe6ad431692e520e290612828f34618830c2),(301,p 0x3efbe6ad431692e520e250610828f34518828c2),(526,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10078 : Forces 16 158 12 [1,6,0,0,4,0,9,11,8,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(239,p 0x1f7df356a18b48b5a0990628f34518828c2),(287,p 0x1f7df316a18b48b5a0990628f34518828c2),(48,p 0x1f7d9316a16b48b5a0990628d2c518828c2),(144,p 0x7df64b5a878e628b1c318818c2),(335,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step10079 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,10,11,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(172,p 0x3ef9ec58d62863125cb41c992628f34518828c2),(173,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(172,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10080 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,10,0,11,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3e7b587cf5a872d264b41ca9462913c718838c2),(608,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(338,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step16334 : Forces 16 158 13 [1,6,0,0,4,0,9,0,8,10,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16335 : Forces 16 158 13 [1,6,12,0,4,0,9,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step16336 : Forces 16 158 13 [1,6,0,12,4,0,9,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step16337 : Forces 16 158 13 [1,6,0,0,4,12,9,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step16338 : Forces 16 158 13 [1,6,0,0,4,0,9,12,8,10,0,0,11,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7df356a16b48b5a0992628f2c518828c2),(477,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step16339 : Forces 16 158 13 [1,6,0,0,4,0,9,0,8,10,12,0,11,3,2] [] Required := by
  refine priced 10004 [(345,p 0xf9ec58f62863125cb41ca92628f34618830c2),(115,p 0xf9ec58f62863125cb41c992628f34518828c2),(345,p 0xf9ec58d62863125ca41c990628f34518828c2),(229,p 0x63184c841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step16340 : Forces 16 158 13 [1,6,0,0,4,0,9,0,8,10,0,12,11,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10081 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16335⟩, step16336⟩, True.intro⟩, step16337⟩, True.intro⟩, step16338⟩, True.intro⟩, True.intro⟩, step16339⟩, step16340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4781 : Forces 16 158 11 [1,6,0,0,4,0,9,0,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10075⟩, step10076⟩, True.intro⟩, step10077⟩, True.intro⟩, step10078⟩, True.intro⟩, True.intro⟩, step10079⟩, step10080⟩, step10081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4782 : Forces 16 158 11 [1,6,0,0,4,0,9,0,8,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(43,p 0x7df3d8b3e62925cb41c992628f34518828c2),(129,p 0x7df3d8b3662925cb41c992628f34518828c2),(173,p 0x7df3d8b3662925ca41c990628f34518828c2),(43,p 0x7df3d8b3662925ca41c990628f2c518828c2),(129,p 0x7df3d8b325a925ca41c990628f2c518828c2),(733,p 0xd6b418c6)] ?_
  decide +kernel

theorem step4783 : Forces 16 158 11 [1,6,0,0,4,0,9,0,8,0,0,10,0,3,2] [] Required := by
  refine priced 10005 [(50,p 0x7cf6b0fbe7a9264c41ca9462913c618830c2),(199,p 0x7cf6b0fb662925ca41c992628f34518828c2),(398,p 0x7cf6b0fb662925ca41c990628f34518828c2),(199,p 0x7cf6b0fb2629254a41c990628f34518828c2),(224,p 0x7cf6b0cae529254941c78e628b1c318818c2),(25,p 0x7cf6b0baa52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10082 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,0,0,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10083 : Forces 16 158 12 [1,6,11,0,4,0,9,0,8,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(909,p 0x1f7d92d492a520e44831468a41852082902),(455,p 0x195d7294926420e3c63142908),(909,p 0x65754a52442103463142108),(454,p 0x32b94a508420318c)] ?_
  decide +kernel

theorem step10084 : Forces 16 158 12 [1,6,0,11,4,0,9,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 12 15 15 ?_
  decide +kernel

theorem step10085 : Forces 16 158 12 [1,6,0,0,4,11,9,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 12 15 15 ?_
  decide +kernel

theorem step10086 : Forces 16 158 12 [1,6,0,0,4,0,9,11,8,0,0,0,10,3,2] [] Required := by
  refine priced 25 [(1,p 0x1f7db314916a40a51c992628f34518828c2),(1,p 0x1f7d92d4916a40a51c990628f2c518828c2),(1,p 0xfb2b96a48a52088e628b2c318818c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step16341 : Forces 16 158 13 [1,6,0,0,4,0,9,0,8,11,0,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16342 : Forces 16 158 13 [1,6,12,0,4,0,9,0,8,11,0,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16343 : Forces 16 158 13 [1,6,0,12,4,0,9,0,8,11,0,0,10,3,2] [] Required := by
  refine priced 10001 [(260,p 0xfbe7ad439692e5a0e549314418834618830c2),(259,p 0xfbe6ad431692e520e4c831439882c518828c2),(650,p 0xfb25ad42d692a4a0e3c731431882c418820c2),(389,p 0x16b588420318c),(130,p 0x8420318c)] ?_
  decide +kernel

theorem step16344 : Forces 16 158 13 [1,6,0,0,4,12,9,0,8,11,0,0,10,3,2] [] Required := by
  refine priced 10000 [(323,p 0xfbe7ad435692e5a0e290612829134618830c2),(322,p 0xfbe6ad431692e520e250612828f34518828c2),(968,p 0x1b2d6b12840b1c318818c2),(645,p 0x5ad6)] ?_
  decide +kernel

theorem step16345 : Forces 16 158 13 [1,6,0,0,4,0,9,12,8,11,0,0,10,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7df356a16b48b5a0992628f2c518828c2),(477,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step16346 : Forces 16 158 13 [1,6,0,0,4,0,9,0,8,11,12,0,10,3,2] [] Required := by
  refine priced 10004 [(345,p 0xf9ec58f62863125cb41ca92628f34618830c2),(115,p 0xf9ec58f62863125cb41c992628f34518828c2),(345,p 0xf9ec58d62863125ca41c990628f34518828c2),(229,p 0x63184c841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step16347 : Forces 16 158 13 [1,6,0,0,4,0,9,0,8,11,0,12,10,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10087 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16342⟩, step16343⟩, True.intro⟩, step16344⟩, True.intro⟩, step16345⟩, True.intro⟩, True.intro⟩, step16346⟩, step16347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10088 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,0,11,0,10,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662925ca41c990628f34518828c2),(217,p 0x318c2e52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10089 : Forces 16 158 12 [1,6,0,0,4,0,9,0,8,0,0,11,10,3,2] [] Required := by
  refine priced 9998 [(128,p 0xfbe6a925cb41ca94628f3c618830c2),(128,p 0xfbe6a925cb41ca92628f34618830c2),(257,p 0xfb662925ca41c992628f34518828c2),(128,p 0xfb25a925ca41c890628d2c518828c2),(256,p 0xeb25a9254a41c890628d2c518828c2),(129,p 0xbae52924c841c78c628b1c318818c2),(128,p 0xbaa529221081a318a1c318818c2)] ?_
  decide +kernel

theorem step4784 : Forces 16 158 11 [1,6,0,0,4,0,9,0,8,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step10082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10083⟩, step10084⟩, True.intro⟩, step10085⟩, True.intro⟩, step10086⟩, True.intro⟩, step10087⟩, step10088⟩, step10089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1813 : Forces 16 158 10 [1,6,0,0,4,0,9,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4777⟩, step4778⟩, True.intro⟩, step4779⟩, True.intro⟩, step4780⟩, True.intro⟩, step4781⟩, step4782⟩, step4783⟩, step4784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1814 : Forces 16 158 10 [1,6,0,0,4,0,0,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(101,p 0xfbefbe6a9231482ea94629134618830c2),(152,p 0xfbefb662922d482aa92628f34618830c2),(202,p 0xfbefb662922d482a992628d2c518828c2),(252,p 0xfbefb262922d482a990628d2c518828c2),(202,p 0xfbeeb25a922d482a990628d2c518828c2),(101,p 0x7db5d529492278c628b1c318818c2),(253,p 0x7d95d529491e68c628b1c318818c2)] ?_
  decide +kernel

theorem step4785 : Forces 16 158 11 [1,6,0,0,4,0,0,0,8,9,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4baea92628f34618830c2),(4,p 0xfbef9ab50c5a4baa990628f34518828c2),(4,p 0xfbec96b50b5a4aa688e628b24418820c2),(2,p 0x7d92d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step4786 : Forces 16 158 11 [1,6,10,0,4,0,0,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step4787 : Forces 16 158 11 [1,6,0,10,4,0,0,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7cf5a86ad25d754a31439883c618830c2),(128,p 0x7df7cf5a86ad25d7549314398834618830c2),(257,p 0x7df7cd5a862d25d54c9314398834518828c2),(128,p 0x7df7cc5a85ad25d544831431882c518828c2),(256,p 0x7df74c5a85ad255544831431882c518828c2),(129,p 0x1f6d72d6a2689e318a1c318818c2),(128,p 0x7d92d6b2279a318a1c318818c2)] ?_
  decide +kernel

theorem step4788 : Forces 16 158 11 [1,6,0,0,4,10,0,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x7df7cf5a86ad265528e614729134618830c2),(150,p 0x7df7cd5a862d25d528e612728f34618830c2),(301,p 0x7df7cd5a862d25d524e610728f34518828c2),(526,p 0x1f64b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step10090 : Forces 16 158 12 [1,6,0,0,4,0,10,0,8,9,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step10091 : Forces 16 158 12 [1,6,11,0,4,0,10,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step10092 : Forces 16 158 12 [1,6,0,11,4,0,10,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(118,p 0x3efbe7ad43969325a0e54a31441883c718838c2),(117,p 0x3efbe7ad431692e5a0e549314398834618830c2),(471,p 0x3efbe6ad431692e520e4c8314398834518828c2),(235,p 0x3efb262d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step10093 : Forces 16 158 12 [1,6,0,0,4,11,10,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x3efbe7ad4356932520e290614829134618830c2),(150,p 0x3efbe6ad431692e520e290612828f34618830c2),(301,p 0x3efbe6ad431692e520e250610828f34518828c2),(526,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10094 : Forces 16 158 12 [1,6,0,0,4,0,10,11,8,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(287,p 0x3efbe6ad4316916b40b59ca92628f34518828c2),(239,p 0x1f7df356a18b48b5a0990628f34518828c2),(287,p 0x1f7df316a18b48b5a0990628f34518828c2),(48,p 0x1f7d9316a16b48b5a0990628d2c518828c2),(144,p 0x7df64b5a878e628b1c318818c2),(335,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step10095 : Forces 16 158 12 [1,6,0,0,4,0,10,0,8,9,11,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(172,p 0x3ef9ec58d62863125cb41c992628f34518828c2),(173,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(172,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10096 : Forces 16 158 12 [1,6,0,0,4,0,10,0,8,9,0,11,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3e7b587cf5a872d264b41ca9462913c718838c2),(608,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(338,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step16348 : Forces 16 158 13 [1,6,0,0,4,0,10,0,8,9,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16349 : Forces 16 158 13 [1,6,12,0,4,0,10,0,8,9,0,0,11,3,2] [] Required := by
  refine priced 9997 [(333,p 0xfbe7ad43d69325a0e54a31478e41862083102),(667,p 0xfb25ad42d692a4a0e3c731458a41842082102),(333,p 0x6572d6a26420e3463142908),(667,p 0x64b5ac42103463142108)] ?_
  decide +kernel

theorem step16350 : Forces 16 158 13 [1,6,0,12,4,0,10,0,8,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step16351 : Forces 16 158 13 [1,6,0,0,4,12,10,0,8,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step16352 : Forces 16 158 13 [1,6,0,0,4,0,10,12,8,9,0,0,11,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7df356a16b48b5a0992628f2c518828c2),(477,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step16353 : Forces 16 158 13 [1,6,0,0,4,0,10,0,8,9,12,0,11,3,2] [] Required := by
  refine priced 10004 [(345,p 0xf9ec58f62863125cb41ca92628f34618830c2),(115,p 0xf9ec58f62863125cb41c992628f34518828c2),(345,p 0xf9ec58d62863125ca41c990628f34518828c2),(229,p 0x63184c841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step16354 : Forces 16 158 13 [1,6,0,0,4,0,10,0,8,9,0,12,11,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10097 : Forces 16 158 12 [1,6,0,0,4,0,10,0,8,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16349⟩, step16350⟩, True.intro⟩, step16351⟩, True.intro⟩, step16352⟩, True.intro⟩, True.intro⟩, step16353⟩, step16354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4789 : Forces 16 158 11 [1,6,0,0,4,0,10,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10091⟩, step10092⟩, True.intro⟩, step10093⟩, True.intro⟩, step10094⟩, True.intro⟩, True.intro⟩, step10095⟩, step10096⟩, step10097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4790 : Forces 16 158 11 [1,6,0,0,4,0,0,10,8,9,0,0,0,3,2] [] Required := by
  refine priced 10004 [(87,p 0x7df7cf5a872d231682ea9462913c618830c2),(87,p 0x7df7cf5a872d231682ea94628f34618830c2),(87,p 0x7df7cf5a862d231682ea94628f34618830c2),(261,p 0x7df7cd5a862d22d682a990628f34518828c2),(174,p 0x7df7cc5a862d22d682a990628d2c518828c2),(87,p 0x7df64c5a85ad22d682a990628d2c518828c2),(608,p 0x7d92d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4791 : Forces 16 158 11 [1,6,0,0,4,0,0,0,8,9,10,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x7df3d8b1ec50c624baea92628f34618830c2),(1,p 0x7df3d8b1ac50c624baa990628f34518828c2),(1,p 0x1f318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step4792 : Forces 16 158 11 [1,6,0,0,4,0,0,0,8,9,0,10,0,3,2] [] Required := by
  refine priced 10001 [(18,p 0x7cf6b0f9eb50d5a4caea9462913c618830c2),(70,p 0x7cf6b0f9eb50c5a4caaa94628f3c618830c2),(70,p 0x7cf6b0f9eb50c5a4baaa94628f34618830c2),(17,p 0x7cf6b0f9ab50c5a4baa992628f34518828c2),(597,p 0x7cf6b0f9ab50c5a4baa990628f34518828c2),(17,p 0x7cf6b0f98b50c5a4baa990628f34518828c2),(299,p 0x3e7b5864b5a8aa678e628b24318818c2)] ?_
  decide +kernel

theorem step4793 : Forces 16 158 11 [1,6,0,0,4,0,0,0,8,9,0,0,10,3,2] [] Required := by
  refine priced 10004 [(435,p 0x3ef9eb50f5a4caea9462913c618830c2),(435,p 0x3ec96b50b5a4aa678e628b2c418820c2),(434,p 0x64b5ac99e68c628b1c318818c2)] ?_
  decide +kernel

theorem step1815 : Forces 16 158 10 [1,6,0,0,4,0,0,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4786⟩, step4787⟩, True.intro⟩, step4788⟩, step4789⟩, step4790⟩, True.intro⟩, True.intro⟩, step4791⟩, step4792⟩, step4793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1816 : Forces 16 158 10 [1,6,0,0,4,0,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 9998 [(16,p 0xfbe7b167cf524caea92628f34618830c2),(141,p 0xfbe7b167cc524baea92628f34618830c2),(15,p 0xfbe7b167cc524baea92628f34518828c2),(63,p 0xfbe7b166cc524baa992628f34518828c2),(549,p 0xfbe7b166cc524baa990628f34518828c2),(62,p 0xfbe7b1664c524baa990628d2c518828c2),(251,p 0x3e63185ca5249a278c628b1c318818c2),(94,p 0x3e6318294a2679a318a1c318818c2),(173,p 0x1ad68739c18c6)] ?_
  decide +kernel

theorem step1817 : Forces 16 158 10 [1,6,0,0,4,0,0,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 9998 [(139,p 0xf9ed61f6cc524baaa92628f34618830c2),(694,p 0xf9ed61f6cc524baa990628f34518828c2),(278,p 0xf9ed6195ca524aa678e628b1c318818c2)] ?_
  decide +kernel

theorem step1818 : Forces 16 158 10 [1,6,0,0,4,0,0,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x7df6cc524baa990628f34518828c2),(1,p 0x6d75ca5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step839 : Forces 16 158 9 [1,6,0,0,4,0,0,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1810⟩, step1811⟩, True.intro⟩, step1812⟩, step1813⟩, step1814⟩, True.intro⟩, step1815⟩, step1816⟩, step1817⟩, step1818⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
