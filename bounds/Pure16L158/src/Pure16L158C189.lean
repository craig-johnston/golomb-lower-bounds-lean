import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4758 : Forces 16 158 11 [1,6,0,0,4,0,8,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10026 : Forces 16 158 12 [1,6,10,0,4,0,8,0,9,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10027 : Forces 16 158 12 [1,6,10,11,4,0,8,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10028 : Forces 16 158 12 [1,6,10,0,4,11,8,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(377,p 0x3efbef98a4972d0714830941478c41862083102),(378,p 0x3efbed98a497290712830841478c41852082902),(377,p 0xfb2baa52924c841c2908),(189,p 0xfb2b94a5084202108)] ?_
  decide +kernel

theorem step10029 : Forces 16 158 12 [1,6,10,0,4,0,8,11,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x3efbec98a48b520528e4c931468a41852082902),(278,p 0x3efb2b96a48a520528e44831468a41852082902),(278,p 0x7d95d529491a318a)] ?_
  decide +kernel

theorem step16278 : Forces 16 158 13 [1,6,10,0,4,0,8,0,9,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16279 : Forces 16 158 13 [1,6,10,12,4,0,8,0,9,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step16280 : Forces 16 158 13 [1,6,10,0,4,12,8,0,9,11,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step16281 : Forces 16 158 13 [1,6,10,0,4,0,8,12,9,11,0,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step16282 : Forces 16 158 13 [1,6,10,0,4,0,8,0,9,11,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16283 : Forces 16 158 13 [1,6,10,0,4,0,8,0,9,11,0,12,0,3,2] [] Required := by
  refine priced 73 [(4,p 0x1f3dac3e6ad431692e520e4c931478c41852082902),(1,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(1,p 0x1f3dac3e62d431692a520e4c831468a41852082902),(1,p 0x1f3dac3a62d42d692a520e44831468a41852082902),(2,p 0xf6b45ad621081a318a)] ?_
  decide +kernel

theorem step16284 : Forces 16 158 13 [1,6,10,0,4,0,8,0,9,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10030 : Forces 16 158 12 [1,6,10,0,4,0,8,0,9,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16279⟩, True.intro⟩, step16280⟩, True.intro⟩, step16281⟩, True.intro⟩, True.intro⟩, step16282⟩, step16283⟩, step16284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10031 : Forces 16 158 12 [1,6,10,0,4,0,8,0,9,0,11,0,0,3,2] [] Required := by
  refine priced 10000 [(500,p 0x3ef9ec59f31492e5a0e4c931478c41862083102),(167,p 0x3ef9ec59931492e520e4c931478c41852082902),(166,p 0x3ef9ec5992d492e520e44831468a41852082902),(167,p 0xf98c617294926420e3463142108),(167,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step10032 : Forces 16 158 12 [1,6,10,0,4,0,8,0,9,0,0,11,0,3,2] [] Required := by
  refine priced 10001 [(444,p 0x3e7b587db31492e520e4c931478c41852082902),(223,p 0x3e7b587db31492e520e4c831478c41852082902),(222,p 0x3e7b587d931492a520e4c831478a41852082902),(222,p 0x3e7b586572949264a0e3c73142908)] ?_
  decide +kernel

theorem step10033 : Forces 16 158 12 [1,6,10,0,4,0,8,0,9,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4759 : Forces 16 158 11 [1,6,10,0,4,0,8,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10027⟩, True.intro⟩, step10028⟩, True.intro⟩, step10029⟩, True.intro⟩, step10030⟩, step10031⟩, step10032⟩, step10033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4760 : Forces 16 158 11 [1,6,0,10,4,0,8,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7df35492e5a0e54a31439883c618830c2),(128,p 0x7df7df35492e5a0e549314398834618830c2),(257,p 0x7df7db31492e520e4c9314398834518828c2),(128,p 0x7df7d92d492e520e44831431882c518828c2),(256,p 0x7df7592d492a520e44831431882c518828c2),(129,p 0x3edaeb94a49321071e318a1c318818c2),(128,p 0xfb2baa529221081a318a1c318818c2)] ?_
  decide +kernel

theorem step4761 : Forces 16 158 11 [1,6,0,0,4,10,8,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x7df7df354932520e290614829134618830c2),(150,p 0x7df7db31492e520e290612828f34618830c2),(301,p 0x7df7db31492e520e250610828f34518828c2),(526,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step4762 : Forces 16 158 11 [1,6,0,0,4,0,8,10,9,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7df354916a40b51ca94628f3c618830c2),(128,p 0x7df7df354916a40b51ca92628f34618830c2),(257,p 0x7df7db314916a40a51c992628f34518828c2),(128,p 0x7df7d92d4916a40a51c890628d2c518828c2),(256,p 0x7df7592d4914a40a51c890628d2c518828c2),(129,p 0x1f6d75ca52478c628b1c318818c2),(128,p 0x7d95d529491a318a1c318818c2)] ?_
  decide +kernel

theorem step10034 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,10,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16285 : Forces 16 158 13 [1,6,11,0,4,0,8,0,9,10,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16286 : Forces 16 158 13 [1,6,11,12,4,0,8,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16287 : Forces 16 158 13 [1,6,11,0,4,12,8,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(54,p 0x1f7df3d6a18b4972d0714830941488e41872083902),(596,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(55,p 0x1f7d9316a16b495290714830941478c41862083102),(623,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step16288 : Forces 16 158 13 [1,6,11,0,4,0,8,12,9,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x1f7df3d6a18b48b5a05ace54931478c41862083102),(451,p 0xfbef98b50c5a45ad04c831468a41852082902),(270,p 0x7df64c5a85ad244831468a41852082902),(360,p 0x7d92d6b1a318a)] ?_
  decide +kernel

theorem step16289 : Forces 16 158 13 [1,6,11,0,4,0,8,0,9,10,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16290 : Forces 16 158 13 [1,6,11,0,4,0,8,0,9,10,0,12,0,3,2] [] Required := by
  refine priced 73 [(4,p 0x1f3dac3e6ad431692e520e4c931478c41852082902),(1,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(1,p 0x1f3dac3e62d431692a520e4c831468a41852082902),(1,p 0x1f3dac3a62d42d692a520e44831468a41852082902),(2,p 0xf6b45ad621081a318a)] ?_
  decide +kernel

theorem step16291 : Forces 16 158 13 [1,6,11,0,4,0,8,0,9,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step10035 : Forces 16 158 12 [1,6,11,0,4,0,8,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16286⟩, True.intro⟩, step16287⟩, True.intro⟩, step16288⟩, True.intro⟩, True.intro⟩, step16289⟩, step16290⟩, step16291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10036 : Forces 16 158 12 [1,6,0,11,4,0,8,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(118,p 0x3efbe7ad43969325a0e54a31441883c718838c2),(117,p 0x3efbe7ad431692e5a0e549314398834618830c2),(471,p 0x3efbe6ad431692e520e4c8314398834518828c2),(235,p 0x3efb262d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step10037 : Forces 16 158 12 [1,6,0,0,4,11,8,0,9,10,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step10038 : Forces 16 158 12 [1,6,0,0,4,0,8,11,9,10,0,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10039 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,10,11,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(172,p 0x3ef9ec58d62863125cb41c992628f34518828c2),(173,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(172,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10040 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,10,0,11,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3e7b587cf5a872d264b41ca9462913c718838c2),(608,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(338,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step16292 : Forces 16 158 13 [1,6,0,0,4,0,8,0,9,10,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16293 : Forces 16 158 13 [1,6,12,0,4,0,8,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16294 : Forces 16 158 13 [1,6,0,12,4,0,8,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step16295 : Forces 16 158 13 [1,6,0,0,4,12,8,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step16296 : Forces 16 158 13 [1,6,0,0,4,0,8,12,9,10,0,0,11,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7df356a16b48b5a0992628f2c518828c2),(477,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step16297 : Forces 16 158 13 [1,6,0,0,4,0,8,0,9,10,12,0,11,3,2] [] Required := by
  refine priced 9999 [(286,p 0xf9ec58f62863125cb41ca92628f34618830c2),(285,p 0xf9ec58d62863125cb41c992628f34518828c2),(286,p 0xf9ec58d62863125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step16298 : Forces 16 158 13 [1,6,0,0,4,0,8,0,9,10,0,12,11,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10041 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16293⟩, step16294⟩, True.intro⟩, step16295⟩, True.intro⟩, step16296⟩, True.intro⟩, True.intro⟩, step16297⟩, step16298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4763 : Forces 16 158 11 [1,6,0,0,4,0,8,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10035⟩, step10036⟩, True.intro⟩, step10037⟩, True.intro⟩, step10038⟩, True.intro⟩, True.intro⟩, step10039⟩, step10040⟩, step10041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4764 : Forces 16 158 11 [1,6,0,0,4,0,8,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(43,p 0x7df3d8b3e62925cb41c992628f34518828c2),(129,p 0x7df3d8b3662925cb41c992628f34518828c2),(173,p 0x7df3d8b3662925ca41c990628f34518828c2),(43,p 0x7df3d8b3662925ca41c990628f2c518828c2),(129,p 0x7df3d8b325a925ca41c990628f2c518828c2),(733,p 0xd6b418c6)] ?_
  decide +kernel

theorem step4765 : Forces 16 158 11 [1,6,0,0,4,0,8,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 10005 [(50,p 0x7cf6b0fbe7a9264c41ca9462913c618830c2),(199,p 0x7cf6b0fb662925ca41c992628f34518828c2),(398,p 0x7cf6b0fb662925ca41c990628f34518828c2),(199,p 0x7cf6b0fb2629254a41c990628f34518828c2),(224,p 0x7cf6b0cae529254941c78e628b1c318818c2),(25,p 0x7cf6b0baa52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10042 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,0,0,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10043 : Forces 16 158 12 [1,6,11,0,4,0,8,0,9,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(909,p 0x1f7d92d492a520e44831468a41852082902),(455,p 0x195d7294926420e3c63142908),(909,p 0x65754a52442103463142108),(454,p 0x32b94a508420318c)] ?_
  decide +kernel

theorem step10044 : Forces 16 158 12 [1,6,0,11,4,0,8,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 3 5 12 15 15 ?_
  decide +kernel

theorem step10045 : Forces 16 158 12 [1,6,0,0,4,11,8,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 12 15 15 ?_
  decide +kernel

theorem step10046 : Forces 16 158 12 [1,6,0,0,4,0,8,11,9,0,0,0,10,3,2] [] Required := by
  refine priced 25 [(1,p 0x1f7db314916a40a51c992628f34518828c2),(1,p 0x1f7d92d4916a40a51c990628f2c518828c2),(1,p 0xfb2b96a48a52088e628b2c318818c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step16299 : Forces 16 158 13 [1,6,0,0,4,0,8,0,9,11,0,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21640 : Forces 16 158 15 [1,6,12,0,4,0,8,0,9,11,0,0,10,3,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e54931478c41862083102),(4,p 0xfbe6ad431692e520e4c831478c41852082902),(4,p 0xfb25ad42d692a4a0e44731458841842082102),(2,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step21641 : Forces 16 158 15 [1,6,12,14,4,0,8,0,9,11,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step21642 : Forces 16 158 15 [1,6,12,0,4,14,8,0,9,11,0,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step21643 : Forces 16 158 15 [1,6,12,0,4,0,8,14,9,11,0,0,10,3,2] [] Required := by
  refine priced 9999 [(123,p 0x3ef9eb50d5a45ad04c931478a41852082902),(124,p 0x3ef9ab50b5a45ad04c831478a41852082902),(494,p 0x3ef98b50b5a45ad04c831478a41852082902),(123,p 0x3ef98b50b5a45ad04c831468a41852082902),(741,p 0xdae5ad43c63142908)] ?_
  decide +kernel

theorem step21644 : Forces 16 158 15 [1,6,12,0,4,0,8,0,9,11,14,0,10,3,2] [] Required := by
  refine priced 9998 [(417,p 0x7cf62c731431892e520e4c931478c41852082902),(416,p 0x7cf62c6b1431892e520e4c831478c41852082902),(417,p 0x318c26420e3c63142908)] ?_
  decide +kernel

theorem step21645 : Forces 16 158 15 [1,6,12,0,4,0,8,0,9,11,0,14,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x3e6ad431692e520e4c831478c41852082902),(1,p 0x3e62d42d692a520e4c831468a41852082902),(1,p 0x192d6a264a0e3c73142908)] ?_
  decide +kernel

theorem step19607 : Forces 16 158 14 [1,6,12,0,4,0,8,0,9,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step21640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21641⟩, True.intro⟩, step21642⟩, True.intro⟩, step21643⟩, True.intro⟩, True.intro⟩, step21644⟩, step21645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16300 : Forces 16 158 13 [1,6,12,0,4,0,8,0,9,11,0,0,10,3,2] [] Required := by
  refine advance 12 14 ?_ step19607
  decide +kernel

theorem step16301 : Forces 16 158 13 [1,6,0,12,4,0,8,0,9,11,0,0,10,3,2] [] Required := by
  refine priced 10001 [(260,p 0xfbe7ad439692e5a0e549314418834618830c2),(259,p 0xfbe6ad431692e520e4c831439882c518828c2),(650,p 0xfb25ad42d692a4a0e3c731431882c418820c2),(389,p 0x16b588420318c),(130,p 0x8420318c)] ?_
  decide +kernel

theorem step16302 : Forces 16 158 13 [1,6,0,0,4,12,8,0,9,11,0,0,10,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step16303 : Forces 16 158 13 [1,6,0,0,4,0,8,12,9,11,0,0,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step16304 : Forces 16 158 13 [1,6,0,0,4,0,8,0,9,11,12,0,10,3,2] [] Required := by
  refine priced 9999 [(286,p 0xf9ec58f62863125cb41ca92628f34618830c2),(285,p 0xf9ec58d62863125cb41c992628f34518828c2),(286,p 0xf9ec58d62863125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step16305 : Forces 16 158 13 [1,6,0,0,4,0,8,0,9,11,0,12,10,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10047 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16300⟩, step16301⟩, True.intro⟩, step16302⟩, True.intro⟩, step16303⟩, True.intro⟩, True.intro⟩, step16304⟩, step16305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10048 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,0,11,0,10,3,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662925ca41c990628f34518828c2),(217,p 0x318c2e52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10049 : Forces 16 158 12 [1,6,0,0,4,0,8,0,9,0,0,11,10,3,2] [] Required := by
  refine priced 9998 [(128,p 0xfbe6a925cb41ca94628f3c618830c2),(128,p 0xfbe6a925cb41ca92628f34618830c2),(257,p 0xfb662925ca41c992628f34518828c2),(128,p 0xfb25a925ca41c890628d2c518828c2),(256,p 0xeb25a9254a41c890628d2c518828c2),(129,p 0xbae52924c841c78c628b1c318818c2),(128,p 0xbaa529221081a318a1c318818c2)] ?_
  decide +kernel

theorem step4766 : Forces 16 158 11 [1,6,0,0,4,0,8,0,9,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step10042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10043⟩, step10044⟩, True.intro⟩, step10045⟩, True.intro⟩, step10046⟩, True.intro⟩, step10047⟩, step10048⟩, step10049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1804 : Forces 16 158 10 [1,6,0,0,4,0,8,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4759⟩, step4760⟩, True.intro⟩, step4761⟩, True.intro⟩, step4762⟩, True.intro⟩, step4763⟩, step4764⟩, step4765⟩, step4766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4767 : Forces 16 158 11 [1,6,0,0,4,0,8,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10050 : Forces 16 158 12 [1,6,10,0,4,0,8,0,0,9,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10051 : Forces 16 158 12 [1,6,10,11,4,0,8,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10052 : Forces 16 158 12 [1,6,10,0,4,11,8,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 10004 [(135,p 0x3efbe7ad46572d0714830a41488e41872083902),(406,p 0x3efbe7ad46572d0714830941478c41862083102),(135,p 0x3efbe72d46572d0714830941478c41862083102),(135,p 0x3ec96b5954c841c2108),(540,p 0xfb25ad64c84202108)] ?_
  decide +kernel

theorem step10053 : Forces 16 158 12 [1,6,10,0,4,0,8,11,0,9,0,0,0,3,2] [] Required := by
  refine priced 9996 [(207,p 0x3efbe7ad464b4a05a4e54a31488e41862083102),(48,p 0x3efbe7ad464b4a05a4e54931478c41852082902),(587,p 0x3efbe62d45cb4a0524e4c831468a41852082902),(103,p 0x3efbe62d45ca4a0524e44831468a41852082902),(76,p 0x3efb25ad454a4a04a4e3c73142908),(90,p 0xfb25ad625291a318a)] ?_
  decide +kernel

theorem step16306 : Forces 16 158 13 [1,6,10,0,4,0,8,0,11,9,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16307 : Forces 16 158 13 [1,6,10,12,4,0,8,0,11,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step16308 : Forces 16 158 13 [1,6,10,0,4,12,8,0,11,9,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step16309 : Forces 16 158 13 [1,6,10,0,4,0,8,12,11,9,0,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step16310 : Forces 16 158 13 [1,6,10,0,4,0,8,0,11,9,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16311 : Forces 16 158 13 [1,6,10,0,4,0,8,0,11,9,0,12,0,3,2] [] Required := by
  refine priced 196 [(3,p 0x1f3dac3e7ad43d69325a0e54a31488e41872083902),(8,p 0x1f3dac3e72d431692e520e4c931478c41852082902),(4,p 0x1f3dac3a62d42d692a520e44831468a41852082902),(1,p 0x1f3dac3662d42d692a520e44831468a41852082902),(4,p 0x3e7b5864b5a8a92838f1cc5162106)] ?_
  decide +kernel

theorem step16312 : Forces 16 158 13 [1,6,10,0,4,0,8,0,11,9,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10054 : Forces 16 158 12 [1,6,10,0,4,0,8,0,11,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16307⟩, True.intro⟩, step16308⟩, True.intro⟩, step16309⟩, True.intro⟩, True.intro⟩, step16310⟩, step16311⟩, step16312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10055 : Forces 16 158 12 [1,6,10,0,4,0,8,0,0,9,11,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(416,p 0x3ef9ec58d628cae520e4c831478c41852082902),(417,p 0x39ad264210)] ?_
  decide +kernel

theorem step10056 : Forces 16 158 12 [1,6,10,0,4,0,8,0,0,9,0,11,0,3,2] [] Required := by
  refine priced 10002 [(90,p 0x3e7b587cf5a8cb25a0e54a31478e41862083102),(541,p 0x3e7b587ce5a8cae520e4c931478c41852082902),(270,p 0x3e7b586cc5a8baa520e44831468a41852082902),(180,p 0x3e7b5864b5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step10057 : Forces 16 158 12 [1,6,10,0,4,0,8,0,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4768 : Forces 16 158 11 [1,6,10,0,4,0,8,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10051⟩, True.intro⟩, step10052⟩, True.intro⟩, step10053⟩, step10054⟩, True.intro⟩, step10055⟩, step10056⟩, step10057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4769 : Forces 16 158 11 [1,6,0,10,4,0,8,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 9998 [(128,p 0x7df7cf5a8dae5a0e54a31439883c618830c2),(128,p 0x7df7cf5a8dae5a0e549314398834618830c2),(257,p 0x7df7cd5a8cae520e4c9314398834518828c2),(128,p 0x7df7cc5a8bae520e44831431882c518828c2),(256,p 0x7df74c5a8baa520e44831431882c518828c2),(129,p 0x3edae5ad455321071e318a1c318818c2),(128,p 0x3ec96b59521081a318a1c318818c2)] ?_
  decide +kernel

theorem step4770 : Forces 16 158 11 [1,6,0,0,4,10,8,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(301,p 0x7df7cf5a8db2520e290614829134618830c2),(150,p 0x7df7cd5a8cae520e290612828f34618830c2),(301,p 0x7df7cd5a8cae520e250610828f34518828c2),(526,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step4771 : Forces 16 158 11 [1,6,0,0,4,0,8,10,0,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(186,p 0x7df7cf5a8c96940b49ca9462913c618830c2),(144,p 0x7df7cf5a8c96940b49ca92628f34518828c2),(415,p 0x7df7cc5a8b96940a49c990628d2c518828c2),(186,p 0x7df74c5a8b94940a49c890628d2c518828c2),(72,p 0x7df64b5a8a94940949c88e628b24318818c2),(129,p 0x3ec96b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step10058 : Forces 16 158 12 [1,6,0,0,4,0,8,0,10,9,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16313 : Forces 16 158 13 [1,6,11,0,4,0,8,0,10,9,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16314 : Forces 16 158 13 [1,6,11,12,4,0,8,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16315 : Forces 16 158 13 [1,6,11,0,4,12,8,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 10004 [(54,p 0x1f7df3d6a18b4972d0714830941488e41872083902),(596,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(55,p 0x1f7d9316a16b495290714830941478c41862083102),(623,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step16316 : Forces 16 158 13 [1,6,11,0,4,0,8,12,10,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x1f7df3d6a18b48b5a05ace54931478c41862083102),(451,p 0xfbef98b50c5a45ad04c831468a41852082902),(270,p 0x7df64c5a85ad244831468a41852082902),(360,p 0x7d92d6b1a318a)] ?_
  decide +kernel

theorem step16317 : Forces 16 158 13 [1,6,11,0,4,0,8,0,10,9,12,0,0,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1f7cf62c7b1431892e5a0e54931478e41862083102),(233,p 0x1f7cf62c7b1431892e5a0e4c931478c41852082902),(465,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(349,p 0x1f318c26420e3c63142908)] ?_
  decide +kernel

theorem step16318 : Forces 16 158 13 [1,6,11,0,4,0,8,0,10,9,0,12,0,3,2] [] Required := by
  refine priced 196 [(3,p 0x1f3dac3e7ad43d69325a0e54a31488e41872083902),(8,p 0x1f3dac3e72d431692e520e4c931478c41852082902),(4,p 0x1f3dac3a62d42d692a520e44831468a41852082902),(1,p 0x1f3dac3662d42d692a520e44831468a41852082902),(4,p 0x3e7b5864b5a8a92838f1cc5162106)] ?_
  decide +kernel

theorem step16319 : Forces 16 158 13 [1,6,11,0,4,0,8,0,10,9,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step10059 : Forces 16 158 12 [1,6,11,0,4,0,8,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16314⟩, True.intro⟩, step16315⟩, True.intro⟩, step16316⟩, True.intro⟩, True.intro⟩, step16317⟩, step16318⟩, step16319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10060 : Forces 16 158 12 [1,6,0,11,4,0,8,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(118,p 0x3efbe7ad43969325a0e54a31441883c718838c2),(117,p 0x3efbe7ad431692e5a0e549314398834618830c2),(471,p 0x3efbe6ad431692e520e4c8314398834518828c2),(235,p 0x3efb262d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step10061 : Forces 16 158 12 [1,6,0,0,4,11,8,0,10,9,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step10062 : Forces 16 158 12 [1,6,0,0,4,0,8,11,10,9,0,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10063 : Forces 16 158 12 [1,6,0,0,4,0,8,0,10,9,11,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(172,p 0x3ef9ec58d62863125cb41c992628f34518828c2),(173,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(172,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10064 : Forces 16 158 12 [1,6,0,0,4,0,8,0,10,9,0,11,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3e7b587cf5a872d264b41ca9462913c718838c2),(608,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(338,p 0x1f3dac325ad454941c78e628b24318818c2)] ?_
  decide +kernel

theorem step16320 : Forces 16 158 13 [1,6,0,0,4,0,8,0,10,9,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16321 : Forces 16 158 13 [1,6,12,0,4,0,8,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16322 : Forces 16 158 13 [1,6,0,12,4,0,8,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 12 15 16 ?_
  decide +kernel

theorem step16323 : Forces 16 158 13 [1,6,0,0,4,12,8,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 12 15 16 ?_
  decide +kernel

theorem step16324 : Forces 16 158 13 [1,6,0,0,4,0,8,12,10,9,0,0,11,3,2] [] Required := by
  refine priced 9999 [(952,p 0x7df356a16b48b5a0992628f2c518828c2),(477,p 0x192d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step16325 : Forces 16 158 13 [1,6,0,0,4,0,8,0,10,9,12,0,11,3,2] [] Required := by
  refine priced 10004 [(345,p 0xf9ec58f62863125cb41ca92628f34618830c2),(115,p 0xf9ec58f62863125cb41c992628f34518828c2),(345,p 0xf9ec58d62863125ca41c990628f34518828c2),(229,p 0x63184c841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step16326 : Forces 16 158 13 [1,6,0,0,4,0,8,0,10,9,0,12,11,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10065 : Forces 16 158 12 [1,6,0,0,4,0,8,0,10,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16321⟩, step16322⟩, True.intro⟩, step16323⟩, True.intro⟩, step16324⟩, True.intro⟩, True.intro⟩, step16325⟩, step16326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4772 : Forces 16 158 11 [1,6,0,0,4,0,8,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10059⟩, step10060⟩, True.intro⟩, step10061⟩, True.intro⟩, step10062⟩, True.intro⟩, True.intro⟩, step10063⟩, step10064⟩, step10065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4773 : Forces 16 158 11 [1,6,0,0,4,0,8,0,0,9,10,0,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(416,p 0x7df3d8b1ac5195ca41c990628f34518828c2),(417,p 0x735a4c842018c6)] ?_
  decide +kernel

theorem step4774 : Forces 16 158 11 [1,6,0,0,4,0,8,0,0,9,0,10,0,3,2] [] Required := by
  refine priced 119 [(1,p 0x7cf6b0f9eb51b64b41ca9462913c718838c2),(1,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(7,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51554941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4775 : Forces 16 158 11 [1,6,0,0,4,0,8,0,0,9,0,0,10,3,2] [] Required := by
  refine priced 10001 [(426,p 0x3ef9eb5195ca41c992628f34518828c2),(212,p 0x3ef98b51754a41c890628f2c518828c2),(213,p 0x3ee98b51754a41c890628d2c518828c2),(213,p 0x36b96b5154c841c78e628b1c318818c2),(425,p 0x32b96b5154c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step1805 : Forces 16 158 10 [1,6,0,0,4,0,8,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4768⟩, step4769⟩, True.intro⟩, step4770⟩, True.intro⟩, step4771⟩, step4772⟩, True.intro⟩, step4773⟩, step4774⟩, step4775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1806 : Forces 16 158 10 [1,6,0,0,4,0,8,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xfbe7b166d95ca41c990628f34518828c2),(217,p 0x3e63185d54c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step1807 : Forces 16 158 10 [1,6,0,0,4,0,8,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 1000001 [(12658,p 0xf9ed61f7db64b41ca9462913c718838c2),(25317,p 0xf9ed61f65954a41c990628f2c518828c2),(56962,p 0xf9ed61f65954a41c990628d2c518828c2),(18987,p 0xf9cd6195d54c841c78e62891c318818c2),(12658,p 0xa52818c6)] ?_
  decide +kernel

theorem step1808 : Forces 16 158 10 [1,6,0,0,4,0,8,0,0,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(286,p 0x7df7d95cb41c992628f34518828c2),(571,p 0x7df65754a41c890628f2c518828c2),(572,p 0x6d75d54c841c78e628b1c318818c2),(285,p 0x5d54c842018c6),(286,p 0x2a4a52)] ?_
  decide +kernel

theorem step838 : Forces 16 158 9 [1,6,0,0,4,0,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(74,p 0x1f7df7d92d282ea9462913c618830c2),(74,p 0x1f7df7d92d282ea92628f34618830c2),(74,p 0x1f7df7d92d282aa92628f34618830c2),(148,p 0x1f7df7d92d282a992628f34618830c2),(519,p 0x1f7df6572d282a990628d2c518828c2),(74,p 0x1f7d95d529282678e628b24318818c2),(148,p 0x1f65755525282268c62891c318818c2),(74,p 0xa52818c6)] ?_
  decide +kernel

end Pure16L158
