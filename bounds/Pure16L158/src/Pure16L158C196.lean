import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4929 : Forces 16 158 11 [1,6,0,0,8,0,4,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10274 : Forces 16 158 12 [1,6,10,0,8,0,4,0,9,0,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step10275 : Forces 16 158 12 [1,6,10,11,8,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step10276 : Forces 16 158 12 [1,6,10,0,8,11,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 9995 [(506,p 0x3efbef9aa4972d0714830a41488e41872083902),(253,p 0x7df6572949264a0e2106162106),(507,p 0xfb2baa529244841c2108),(126,p 0xfb2b94a5084202108)] ?_
  decide +kernel

theorem step10277 : Forces 16 158 12 [1,6,10,0,8,0,4,11,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x3efbec98a48b520528e4c931468a41852082902),(278,p 0x3efb2b96a48a520528e44831468a41852082902),(278,p 0x7d95d529491a318a)] ?_
  decide +kernel

theorem step16467 : Forces 16 158 13 [1,6,10,0,8,0,4,0,9,11,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16468 : Forces 16 158 13 [1,6,10,12,8,0,4,0,9,11,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step16469 : Forces 16 158 13 [1,6,10,0,8,12,4,0,9,11,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step16470 : Forces 16 158 13 [1,6,10,0,8,0,4,12,9,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step16471 : Forces 16 158 13 [1,6,10,0,8,0,4,0,9,11,12,0,0,3,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7cf62c7b1435892e5a0e54931478e41862083102),(571,p 0x1f7cf62c631431892e520e4c831478a41852082902),(286,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16472 : Forces 16 158 13 [1,6,10,0,8,0,4,0,9,11,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16473 : Forces 16 158 13 [1,6,10,0,8,0,4,0,9,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10278 : Forces 16 158 12 [1,6,10,0,8,0,4,0,9,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16468⟩, True.intro⟩, step16469⟩, True.intro⟩, step16470⟩, True.intro⟩, True.intro⟩, step16471⟩, step16472⟩, step16473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10279 : Forces 16 158 12 [1,6,10,0,8,0,4,0,9,0,11,0,0,3,2] [] Required := by
  refine priced 10000 [(222,p 0x3ef9ec59f35492e5a0e54931478e41862083102),(667,p 0x3ef9ec59931492e520e4c831478a41852082902),(222,p 0xf98c617294922420e3c63142108)] ?_
  decide +kernel

theorem step10280 : Forces 16 158 12 [1,6,10,0,8,0,4,0,9,0,0,11,0,3,2] [] Required := by
  refine priced 10004 [(159,p 0x3e7b587df3d4932620e5ca31488e41872083902),(198,p 0x3e7b587d931492a520e4c831478c41852082902),(437,p 0x3e7b587d931492a520e4c831468a41852082902),(79,p 0x3e7b586592d492a4a0e44731458a41842082102),(238,p 0xf9ed6195ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10281 : Forces 16 158 12 [1,6,10,0,8,0,4,0,9,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4930 : Forces 16 158 11 [1,6,10,0,8,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10275⟩, True.intro⟩, step10276⟩, True.intro⟩, step10277⟩, True.intro⟩, step10278⟩, step10279⟩, step10280⟩, step10281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4931 : Forces 16 158 11 [1,6,0,10,8,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(49,p 0x7df7db31492e5a0e54931441883c718838c2),(62,p 0x7df7db31492e5a0e4c8314398834518828c2),(673,p 0x7df7db31492e520e4c8314398834518828c2),(48,p 0x7df7d92d492e520e4c8314398834518828c2),(63,p 0x7df6572d492e520e4c8314398834518828c2),(7,p 0x7df6572d492a520e44731431882c518828c2),(117,p 0x3efb2b96a495250722398a24418820c2),(7,p 0x3ecaeb96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step4932 : Forces 16 158 11 [1,6,0,0,8,10,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 5001 [(285,p 0x7df7df31492e5a0e290612828f34618830c2),(95,p 0x7df7d92d492a520e250612828f34518828c2),(24,p 0x7df6572949264a0e250610828b24318818c2),(178,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step4933 : Forces 16 158 11 [1,6,0,0,8,0,4,10,9,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(377,p 0x7df7db314916a40b51ca92628f34518828c2),(378,p 0x7df7d9314916a40a51c990628f2c518828c2),(377,p 0x3efb2b96a48a52088e628b24418820c2),(189,p 0x1f657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step10282 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,10,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16474 : Forces 16 158 13 [1,6,11,0,8,0,4,0,9,10,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16475 : Forces 16 158 13 [1,6,11,12,8,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16476 : Forces 16 158 13 [1,6,11,0,8,12,4,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10005 [(167,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(500,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(333,p 0xfb25ad644841c2108),(333,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step16477 : Forces 16 158 13 [1,6,11,0,8,0,4,12,9,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7df3d6a18b48b5a05ace54931478e41862083102),(400,p 0xfbef9ab50c5a45ad04c831478a41852082902),(133,p 0x7df64b5a85ad244731458a41842082102),(267,p 0x7df64b5a85ad244731458841842082102),(133,p 0x3ecae5ad43c63142108)] ?_
  decide +kernel

theorem step16478 : Forces 16 158 13 [1,6,11,0,8,0,4,0,9,10,12,0,0,3,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7cf62c7b1435892e5a0e54931478e41862083102),(571,p 0x1f7cf62c631431892e520e4c831478a41852082902),(286,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16479 : Forces 16 158 13 [1,6,11,0,8,0,4,0,9,10,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16480 : Forces 16 158 13 [1,6,11,0,8,0,4,0,9,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step10283 : Forces 16 158 12 [1,6,11,0,8,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16475⟩, True.intro⟩, step16476⟩, True.intro⟩, step16477⟩, True.intro⟩, True.intro⟩, step16478⟩, step16479⟩, step16480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10284 : Forces 16 158 12 [1,6,0,11,8,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step10285 : Forces 16 158 12 [1,6,0,0,8,11,4,0,9,10,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step10286 : Forces 16 158 12 [1,6,0,0,8,0,4,11,9,10,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad4316916b40b59ca92628f34618830c2),(4,p 0x1f7df356a18b48b5a0990628f34518828c2),(4,p 0xfbec96b50b5a488e628b24418820c2),(2,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step10287 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,10,11,0,0,3,2] [] Required := by
  refine priced 294 [(1,p 0x3ef9ec58f6287b1264c41cb9462933c718838c2),(4,p 0x3ef9ec58f6287b1264c41cb9462913c718838c2),(1,p 0x3ef9ec58f62863125cb41cb9462913c718838c2),(7,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(4,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(7,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10288 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,10,0,11,0,3,2] [] Required := by
  refine priced 9996 [(139,p 0x3e7b587cf5a87ad264c41ca9462913c718838c2),(76,p 0x3e7b587cf5a872d25cb41ca92628f34518828c2),(558,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(203,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(101,p 0x1f3dac325ad44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16481 : Forces 16 158 13 [1,6,0,0,8,0,4,0,9,10,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16482 : Forces 16 158 13 [1,6,12,0,8,0,4,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16483 : Forces 16 158 13 [1,6,0,12,8,0,4,0,9,10,0,0,11,3,2] [] Required := by
  refine priced 9999 [(833,p 0xfbe62d42d692e520e4c831439882c518828c2),(278,p 0xfbe62d42d692a4a0e44731439882c518828c2),(278,p 0xb5ac318c)] ?_
  decide +kernel

theorem step16484 : Forces 16 158 13 [1,6,0,0,8,12,4,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step16485 : Forces 16 158 13 [1,6,0,0,8,0,4,12,9,10,0,0,11,3,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step16486 : Forces 16 158 13 [1,6,0,0,8,0,4,0,9,10,12,0,11,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16487 : Forces 16 158 13 [1,6,0,0,8,0,4,0,9,10,0,12,11,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10289 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,10,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16482⟩, step16483⟩, True.intro⟩, step16484⟩, True.intro⟩, step16485⟩, True.intro⟩, True.intro⟩, step16486⟩, step16487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4934 : Forces 16 158 11 [1,6,0,0,8,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10283⟩, step10284⟩, True.intro⟩, step10285⟩, True.intro⟩, step10286⟩, True.intro⟩, True.intro⟩, step10287⟩, step10288⟩, step10289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4935 : Forces 16 158 11 [1,6,0,0,8,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 9994 [(120,p 0x7df3d8b3e7a9264b41cb9462913c718838c2),(362,p 0x7df3d8b3662925cb41c992628f34518828c2),(361,p 0x7df3d8b3662925ca41c990628f34518828c2),(964,p 0xd6b418c6)] ?_
  decide +kernel

theorem step4936 : Forces 16 158 11 [1,6,0,0,8,0,4,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(21,p 0x7cf6b0fbe7a9264c41cb9462913c718838c2),(30,p 0x7cf6b0fbe6a925cb41ca9462913c718838c2),(165,p 0x7cf6b0fb662925ca41ca92628f34518828c2),(431,p 0x7cf6b0fb662925ca41c990628f34518828c2),(165,p 0x7cf6b0fb262925ca41c990628f2c518828c2),(308,p 0x7cf6b0cae52924c941c78e628b24318818c2),(545,p 0xa52818c6)] ?_
  decide +kernel

theorem step10290 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,0,0,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step10291 : Forces 16 158 12 [1,6,11,0,8,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine priced 10001 [(698,p 0x1f7d92d492a520e4c831478a41852082902),(232,p 0x1f6572d492a4a0e44731458a41842082102),(465,p 0x7d95cb524992838f1cc5162106),(233,p 0x195d5294922420e3c63142108),(1395,p 0x2e5294)] ?_
  decide +kernel

theorem step10292 : Forces 16 158 12 [1,6,0,11,8,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1f7db31492e520e4c8314398834518828c2),(167,p 0x1f6572d492e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step10293 : Forces 16 158 12 [1,6,0,0,8,11,4,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10294 : Forces 16 158 12 [1,6,0,0,8,0,4,11,9,0,0,0,10,3,2] [] Required := by
  refine collision 6 8 12 15 15 ?_
  decide +kernel

theorem step16488 : Forces 16 158 13 [1,6,0,0,8,0,4,0,9,11,0,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step21646 : Forces 16 158 15 [1,6,12,0,8,0,4,0,9,11,0,0,10,3,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e54931478c41862083102),(4,p 0xfbe6ad431692e520e4c831478c41852082902),(4,p 0xfb25ad42d692a4a0e44731458841842082102),(2,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step21647 : Forces 16 158 15 [1,6,12,14,8,0,4,0,9,11,0,0,10,3,2] [] Required := by
  refine priced 33 [(2,p 0xfbe6ad42d692e520e4c73143988),(1,p 0xfba62d42d692a520e4473143988),(1,p 0xfb25ad42d692a4a0e4473143188),(2,p 0x16b588420318c)] ?_
  decide +kernel

theorem step21648 : Forces 16 158 15 [1,6,12,0,8,14,4,0,9,11,0,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step21649 : Forces 16 158 15 [1,6,12,0,8,0,4,14,9,11,0,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step25348 : Forces 16 158 17 [1,6,12,0,8,0,4,0,9,11,14,0,10,3,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step25349 : Forces 16 158 17 [1,6,12,16,8,0,4,0,9,11,14,0,10,3,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step25350 : Forces 16 158 17 [1,6,12,0,8,16,4,0,9,11,14,0,10,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step25351 : Forces 16 158 17 [1,6,12,0,8,0,4,16,9,11,14,0,10,3,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step25352 : Forces 16 158 17 [1,6,12,0,8,0,4,0,9,11,14,16,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e54931478c41862083102),(4,p 0x2e520e4c831478c41852082902),(4,p 0x2a4a0e44731458841842082102),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step23534 : Forces 16 158 16 [1,6,12,0,8,0,4,0,9,11,14,0,10,3,2] [] Required := by
  refine splitGap ?_ step25348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25349⟩, True.intro⟩, step25350⟩, True.intro⟩, step25351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21650 : Forces 16 158 15 [1,6,12,0,8,0,4,0,9,11,14,0,10,3,2] [] Required := by
  refine advance 12 15 ?_ step23534
  decide +kernel

theorem step21651 : Forces 16 158 15 [1,6,12,0,8,0,4,0,9,11,0,14,10,3,2] [] Required := by
  refine priced 33 [(2,p 0x3e6ad431692e520e4c831478c41852082902),(1,p 0x3e62d42d692a520e4c831468a41852082902),(1,p 0x192d6a264a0e3c73142908)] ?_
  decide +kernel

theorem step19644 : Forces 16 158 14 [1,6,12,0,8,0,4,0,9,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step21646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step21647⟩, True.intro⟩, step21648⟩, True.intro⟩, step21649⟩, True.intro⟩, True.intro⟩, step21650⟩, step21651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16489 : Forces 16 158 13 [1,6,12,0,8,0,4,0,9,11,0,0,10,3,2] [] Required := by
  refine advance 12 14 ?_ step19644
  decide +kernel

theorem step16490 : Forces 16 158 13 [1,6,0,12,8,0,4,0,9,11,0,0,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step16491 : Forces 16 158 13 [1,6,0,0,8,12,4,0,9,11,0,0,10,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step16492 : Forces 16 158 13 [1,6,0,0,8,0,4,12,9,11,0,0,10,3,2] [] Required := by
  refine priced 17 [(1,p 0xfbe72d4316916b40b59ca92628f34518828c2),(1,p 0x3ec96b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step16493 : Forces 16 158 13 [1,6,0,0,8,0,4,0,9,11,12,0,10,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16494 : Forces 16 158 13 [1,6,0,0,8,0,4,0,9,11,0,12,10,3,2] [] Required := by
  refine priced 10000 [(81,p 0x7cf5a862d25cb41ca92628f34618830c2),(725,p 0x7cd5a862d25ca41c990628f34518828c2),(162,p 0x325ad454941c78e628b24318818c2),(80,p 0x325ad454941c78e628b1c318818c2),(162,p 0x5ad64c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10295 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,11,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16489⟩, step16490⟩, True.intro⟩, step16491⟩, True.intro⟩, step16492⟩, True.intro⟩, True.intro⟩, step16493⟩, step16494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10296 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,0,11,0,10,3,2] [] Required := by
  refine priced 10006 [(37,p 0x1f3d8b3e7a925cb41ca9462913c718838c2),(274,p 0x1f3d8b3e62925cb41c992628f34518828c2),(92,p 0x1f3d8b3662925cb41c992628f34518828c2),(513,p 0x1f3d8b325a9254a41c990628f2c518828c2),(220,p 0x318c2e529244841c78c62891c318818c2),(512,p 0xa52818c6)] ?_
  decide +kernel

theorem step10297 : Forces 16 158 12 [1,6,0,0,8,0,4,0,9,0,0,11,10,3,2] [] Required := by
  refine priced 10000 [(727,p 0xfb662925ca41c990628f34518828c2),(364,p 0xcae5a9254941c88e628b24418820c2),(182,p 0xcae52924c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step4937 : Forces 16 158 11 [1,6,0,0,8,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step10290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10291⟩, step10292⟩, True.intro⟩, step10293⟩, True.intro⟩, step10294⟩, True.intro⟩, step10295⟩, step10296⟩, step10297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1884 : Forces 16 158 10 [1,6,0,0,8,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4930⟩, step4931⟩, True.intro⟩, step4932⟩, True.intro⟩, step4933⟩, True.intro⟩, step4934⟩, step4935⟩, step4936⟩, step4937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4938 : Forces 16 158 11 [1,6,0,0,8,0,4,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10298 : Forces 16 158 12 [1,6,10,0,8,0,4,0,0,9,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10299 : Forces 16 158 12 [1,6,10,11,8,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10300 : Forces 16 158 12 [1,6,10,0,8,11,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 10004 [(135,p 0x3efbe7ad46572d0714830a41488e41872083902),(406,p 0x3efbe7ad46572d0714830941478c41862083102),(135,p 0x3efbe72d46572d0714830941478c41862083102),(135,p 0x3ec96b5954c841c2108),(540,p 0xfb25ad64c84202108)] ?_
  decide +kernel

theorem step10301 : Forces 16 158 12 [1,6,10,0,8,0,4,11,0,9,0,0,0,3,2] [] Required := by
  refine priced 9996 [(207,p 0x3efbe7ad464b4a05a4e54a31488e41862083102),(48,p 0x3efbe7ad464b4a05a4e54931478c41852082902),(587,p 0x3efbe62d45cb4a0524e4c831468a41852082902),(103,p 0x3efbe62d45ca4a0524e44831468a41852082902),(76,p 0x3efb25ad454a4a04a4e3c73142908),(90,p 0xfb25ad625291a318a)] ?_
  decide +kernel

theorem step16495 : Forces 16 158 13 [1,6,10,0,8,0,4,0,11,9,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16496 : Forces 16 158 13 [1,6,10,12,8,0,4,0,11,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step16497 : Forces 16 158 13 [1,6,10,0,8,12,4,0,11,9,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step16498 : Forces 16 158 13 [1,6,10,0,8,0,4,12,11,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step16499 : Forces 16 158 13 [1,6,10,0,8,0,4,0,11,9,12,0,0,3,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7cf62c7b1435892e5a0e54931478e41862083102),(571,p 0x1f7cf62c631431892e520e4c831478a41852082902),(286,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16500 : Forces 16 158 13 [1,6,10,0,8,0,4,0,11,9,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16501 : Forces 16 158 13 [1,6,10,0,8,0,4,0,11,9,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10302 : Forces 16 158 12 [1,6,10,0,8,0,4,0,11,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16496⟩, True.intro⟩, step16497⟩, True.intro⟩, step16498⟩, True.intro⟩, True.intro⟩, step16499⟩, step16500⟩, step16501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10303 : Forces 16 158 12 [1,6,10,0,8,0,4,0,0,9,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10304 : Forces 16 158 12 [1,6,10,0,8,0,4,0,0,9,0,11,0,3,2] [] Required := by
  refine priced 9999 [(51,p 0x3e7b587cf5a8fb2620e54a31488e41872083902),(205,p 0x3e7b587cf5a8cae5a0e54931478e41852082902),(513,p 0x3e7b587cc5a8caa520e4c831478a41852082902),(103,p 0x3e7b587cc5a8caa520e4c831468a41852082902),(102,p 0xf9ed6192d6a2a99283911cc5162106),(103,p 0xf9ed6192d6a2a992838f1cc5162106)] ?_
  decide +kernel

theorem step10305 : Forces 16 158 12 [1,6,10,0,8,0,4,0,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4939 : Forces 16 158 11 [1,6,10,0,8,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10299⟩, True.intro⟩, step10300⟩, True.intro⟩, step10301⟩, step10302⟩, True.intro⟩, step10303⟩, step10304⟩, step10305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4940 : Forces 16 158 11 [1,6,0,10,8,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 204 [(1,p 0x7df7cf5a8cae5a0e54a31449883c718838c2),(16,p 0x7df7cd5a8cae520e4c8314398834518828c2),(3,p 0x7df64b5a8baa520e44831439882c518828c2),(2,p 0x3dad16b59344841c18c6)] ?_
  decide +kernel

theorem step4941 : Forces 16 158 11 [1,6,0,0,8,10,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 5002 [(29,p 0x7df7cf5a8cae5a0e29061482913c718838c2),(261,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(29,p 0x7df7cf5a8caa520e290612828f34618830c2),(116,p 0x3efb25ad45d5250710830b24418820c2),(29,p 0x7df2d6b2a890838b1c318818c2),(101,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step4942 : Forces 16 158 11 [1,6,0,0,8,0,4,10,0,9,0,0,0,3,2] [] Required := by
  refine priced 10002 [(186,p 0x7df7cf5a8c96940b49ca9462913c618830c2),(144,p 0x7df7cf5a8c96940b49ca92628f34518828c2),(415,p 0x7df7cc5a8b96940a49c990628d2c518828c2),(186,p 0x7df74c5a8b94940a49c890628d2c518828c2),(72,p 0x7df64b5a8a94940949c88e628b24318818c2),(129,p 0x3ec96b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step10306 : Forces 16 158 12 [1,6,0,0,8,0,4,0,10,9,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16502 : Forces 16 158 13 [1,6,11,0,8,0,4,0,10,9,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16503 : Forces 16 158 13 [1,6,11,12,8,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16504 : Forces 16 158 13 [1,6,11,0,8,12,4,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 10005 [(167,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(500,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(333,p 0xfb25ad644841c2108),(333,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step16505 : Forces 16 158 13 [1,6,11,0,8,0,4,12,10,9,0,0,0,3,2] [] Required := by
  refine priced 10004 [(267,p 0x1f7df3d6a18b48b5a05ace54931478e41862083102),(400,p 0xfbef9ab50c5a45ad04c831478a41852082902),(133,p 0x7df64b5a85ad244731458a41842082102),(267,p 0x7df64b5a85ad244731458841842082102),(133,p 0x3ecae5ad43c63142108)] ?_
  decide +kernel

theorem step16506 : Forces 16 158 13 [1,6,11,0,8,0,4,0,10,9,12,0,0,3,2] [] Required := by
  refine priced 10001 [(286,p 0x1f7cf62c7b1435892e5a0e54931478e41862083102),(571,p 0x1f7cf62c631431892e520e4c831478a41852082902),(286,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16507 : Forces 16 158 13 [1,6,11,0,8,0,4,0,10,9,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16508 : Forces 16 158 13 [1,6,11,0,8,0,4,0,10,9,0,0,12,3,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step10307 : Forces 16 158 12 [1,6,11,0,8,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16503⟩, True.intro⟩, step16504⟩, True.intro⟩, step16505⟩, True.intro⟩, True.intro⟩, step16506⟩, step16507⟩, step16508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10308 : Forces 16 158 12 [1,6,0,11,8,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step10309 : Forces 16 158 12 [1,6,0,0,8,11,4,0,10,9,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step10310 : Forces 16 158 12 [1,6,0,0,8,0,4,11,10,9,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad4316916b40b59ca92628f34618830c2),(4,p 0x1f7df356a18b48b5a0990628f34518828c2),(4,p 0xfbec96b50b5a488e628b24418820c2),(2,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step10311 : Forces 16 158 12 [1,6,0,0,8,0,4,0,10,9,11,0,0,3,2] [] Required := by
  refine priced 294 [(1,p 0x3ef9ec58f6287b1264c41cb9462933c718838c2),(4,p 0x3ef9ec58f6287b1264c41cb9462913c718838c2),(1,p 0x3ef9ec58f62863125cb41cb9462913c718838c2),(7,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(4,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(7,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10312 : Forces 16 158 12 [1,6,0,0,8,0,4,0,10,9,0,11,0,3,2] [] Required := by
  refine priced 9996 [(139,p 0x3e7b587cf5a87ad264c41ca9462913c718838c2),(76,p 0x3e7b587cf5a872d25cb41ca92628f34518828c2),(558,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(203,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(101,p 0x1f3dac325ad44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16509 : Forces 16 158 13 [1,6,0,0,8,0,4,0,10,9,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16510 : Forces 16 158 13 [1,6,12,0,8,0,4,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16511 : Forces 16 158 13 [1,6,0,12,8,0,4,0,10,9,0,0,11,3,2] [] Required := by
  refine priced 10005 [(51,p 0xfbe7ad431692e5a0e54a31441883c718838c2),(757,p 0xfbe6ad431692e520e4c8314398834518828c2),(152,p 0xfb25ad42d692e520e44831439882c518828c2),(50,p 0x7d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step16512 : Forces 16 158 13 [1,6,0,0,8,12,4,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step16513 : Forces 16 158 13 [1,6,0,0,8,0,4,12,10,9,0,0,11,3,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step16514 : Forces 16 158 13 [1,6,0,0,8,0,4,0,10,9,12,0,11,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16515 : Forces 16 158 13 [1,6,0,0,8,0,4,0,10,9,0,12,11,3,2] [] Required := by
  refine priced 10000 [(750,p 0x7cd5a862d25ca41c990628f34518828c2),(167,p 0x64b5a85ad254941c88e628b24418820c2),(83,p 0x325ad44c941c78e628b24318818c2),(250,p 0x325ad44c941c78e628b1c318818c2),(83,p 0x5ad644841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10313 : Forces 16 158 12 [1,6,0,0,8,0,4,0,10,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16510⟩, step16511⟩, True.intro⟩, step16512⟩, True.intro⟩, step16513⟩, True.intro⟩, True.intro⟩, step16514⟩, step16515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4943 : Forces 16 158 11 [1,6,0,0,8,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10307⟩, step10308⟩, True.intro⟩, step10309⟩, True.intro⟩, step10310⟩, True.intro⟩, True.intro⟩, step10311⟩, step10312⟩, step10313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4944 : Forces 16 158 11 [1,6,0,0,8,0,4,0,0,9,10,0,0,3,2] [] Required := by
  refine priced 10000 [(260,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(32,p 0x7df3d8b1ec5195cb41c990628f34518828c2),(98,p 0x7df3d8b1ac5195cb41c990628f34518828c2),(324,p 0x7df3d8b1ac5195ca41c990628f34518828c2),(33,p 0x7df3d8b1ac5195ca41c990628f2c518828c2),(97,p 0x7df3d8b18c5175ca41c990628f2c518828c2),(325,p 0x3e631855121070e63091c318818c2),(97,p 0x1ad6894a418c6)] ?_
  decide +kernel

theorem step4945 : Forces 16 158 11 [1,6,0,0,8,0,4,0,0,9,0,10,0,3,2] [] Required := by
  refine priced 588 [(26,p 0x7cf6b0f9eb5195ca41ca92628f3c518828c2),(1,p 0x7cf6b0f9eb5195ca41c990628f2c518828c2),(17,p 0x7cf6b0f98b51954a41c990628f2c518828c2),(1,p 0x7cf6b0f98b51954a41c990628d2c518828c2),(12,p 0x7cf6b0c98b51754a41c88e628b2c418820c2),(5,p 0x7cf6b0c96b5154c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step10314 : Forces 16 158 12 [1,6,0,0,8,0,4,0,0,9,0,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10315 : Forces 16 158 12 [1,6,11,0,8,0,4,0,0,9,0,0,10,3,2] [] Required := by
  refine priced 9998 [(748,p 0x1f7cc5a8baa520e44831478a41852082902),(68,p 0x1f7cc5a8baa520e44731458a41842082102),(68,p 0x7d92d6a2ea92838f1cc5162106),(204,p 0x7d92d6a2a990838f1cc5162106),(1293,p 0x6572d6a2a89083873182108)] ?_
  decide +kernel

theorem step10316 : Forces 16 158 12 [1,6,0,11,8,0,4,0,0,9,0,0,10,3,2] [] Required := by
  refine priced 10001 [(21,p 0x1f7cf5a8cae5a0e54a314498844718838c2),(20,p 0x1f7cd5a8cae5a0e54931441883c718838c2),(766,p 0x1f7cd5a8cae520e4c8314398834518828c2),(21,p 0x1f7cd5a8bae520e4c8314398834518828c2),(166,p 0x1f64b5a8bae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step10317 : Forces 16 158 12 [1,6,0,0,8,11,4,0,0,9,0,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10318 : Forces 16 158 12 [1,6,0,0,8,0,4,11,0,9,0,0,10,3,2] [] Required := by
  refine collision 6 8 12 15 15 ?_
  decide +kernel

theorem step16516 : Forces 16 158 13 [1,6,0,0,8,0,4,0,11,9,0,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16517 : Forces 16 158 13 [1,6,12,0,8,0,4,0,11,9,0,0,10,3,2] [] Required := by
  refine priced 10004 [(435,p 0xfbe6ad431692a520e4c831478a41852082902),(435,p 0xfbe62d42d692a520e44831478a41852082902),(869,p 0x195cb5a889083873182108),(435,p 0x64b5ac89083873182108)] ?_
  decide +kernel

theorem step16518 : Forces 16 158 13 [1,6,0,12,8,0,4,0,11,9,0,0,10,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step16519 : Forces 16 158 13 [1,6,0,0,8,12,4,0,11,9,0,0,10,3,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step16520 : Forces 16 158 13 [1,6,0,0,8,0,4,12,11,9,0,0,10,3,2] [] Required := by
  refine priced 17 [(1,p 0xfbe72d4316916b40b59ca92628f34518828c2),(1,p 0x3ec96b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step16521 : Forces 16 158 13 [1,6,0,0,8,0,4,0,11,9,12,0,10,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16522 : Forces 16 158 13 [1,6,0,0,8,0,4,0,11,9,0,12,10,3,2] [] Required := by
  refine priced 10000 [(750,p 0x7cd5a862d25ca41c990628f34518828c2),(167,p 0x64b5a85ad254941c88e628b24418820c2),(83,p 0x325ad44c941c78e628b24318818c2),(250,p 0x325ad44c941c78e628b1c318818c2),(83,p 0x5ad644841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10319 : Forces 16 158 12 [1,6,0,0,8,0,4,0,11,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16517⟩, step16518⟩, True.intro⟩, step16519⟩, True.intro⟩, step16520⟩, True.intro⟩, True.intro⟩, step16521⟩, step16522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10320 : Forces 16 158 12 [1,6,0,0,8,0,4,0,0,9,11,0,10,3,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1cc5195cb41c990628f34518828c2),(1,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(2,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10321 : Forces 16 158 12 [1,6,0,0,8,0,4,0,0,9,0,11,10,3,2] [] Required := by
  refine priced 10001 [(77,p 0xf9eb51f5cb41ca9462913c718838c2),(77,p 0xf9eb5195ca41c990628f34518828c2),(308,p 0xf9ab5195ca41c990628f34518828c2),(76,p 0xf9ab51954a41c990628f2c518828c2),(154,p 0xf98b51754a41c890628d2c418820c2),(462,p 0xc96b51754941c88e628b24418820c2),(154,p 0xc96b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4946 : Forces 16 158 11 [1,6,0,0,8,0,4,0,0,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step10314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10315⟩, step10316⟩, True.intro⟩, step10317⟩, True.intro⟩, step10318⟩, step10319⟩, True.intro⟩, step10320⟩, step10321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1885 : Forces 16 158 10 [1,6,0,0,8,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4939⟩, step4940⟩, True.intro⟩, step4941⟩, True.intro⟩, step4942⟩, step4943⟩, True.intro⟩, step4944⟩, step4945⟩, step4946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1886 : Forces 16 158 10 [1,6,0,0,8,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(56,p 0xfbe7b167d95cb41ca9262913c718838c2),(111,p 0xfbe7b167d95cb41c992628f34518828c2),(222,p 0xfbe7b166d95cb41c990628f34518828c2),(55,p 0xfbe7b166d95ca41c990628f34518828c2),(223,p 0xfbe7b166d95ca41c990628f2c518828c2),(222,p 0xfbe7b1665754a41c990628f2c518828c2),(333,p 0x3e63185d544841c78c62891c318818c2),(278,p 0x94a418c6)] ?_
  decide +kernel

theorem step1887 : Forces 16 158 10 [1,6,0,0,8,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 1000001 [(12658,p 0xf9ed61f7db64b41ca9462913c718838c2),(25317,p 0xf9ed61f65954a41c990628f2c518828c2),(56962,p 0xf9ed61f65954a41c990628d2c518828c2),(18987,p 0xf9cd6195d54c841c78e62891c318818c2),(12658,p 0xa52818c6)] ?_
  decide +kernel

theorem step1888 : Forces 16 158 10 [1,6,0,0,8,0,4,0,0,0,0,0,9,3,2] [] Required := by
  refine priced 9999 [(127,p 0x7df7d95cb41ca92628f34518828c2),(189,p 0x7df7595ca41c990628f2c518828c2),(633,p 0x7df65754a41c990628f2c518828c2),(317,p 0x6575d544841c78c62891c318818c2),(63,p 0x195d555121070e63091c318818c2),(190,p 0x175494a418c6),(443,p 0x2a4a52)] ?_
  decide +kernel

theorem step859 : Forces 16 158 9 [1,6,0,0,0,8,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x1f7df7d95cb41c520c4cf3c618830c2),(171,p 0x1f7df65754941c4a0c3cd24418820c2),(342,p 0x1f7d95d754941c420c3cb24418820c2),(85,p 0x3ecaeaa642102c91c318818c2)] ?_
  decide +kernel

theorem step860 : Forces 16 158 9 [1,6,0,0,0,0,4,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(163,p 0x1f7df7d931281693954d13c618830c2),(93,p 0x1f7df6d92d2816939544f2c518828c2),(139,p 0x1f7df6d72d2814939344f2c518828c2),(163,p 0x1f7df6572d2814939344f2c518828c2),(140,p 0x1f7df6572d2814939344d2c518828c2),(69,p 0x1f7dd6572d2814939344d2c518828c2),(140,p 0x1f7d9657292814939144b24418820c2),(163,p 0x1f7d965529281293913cb24418820c2),(209,p 0x3ecaeb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step1889 : Forces 16 158 10 [1,6,0,0,0,0,4,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df7cc524b9683954cf34618830c2),(4,p 0x1f7df6cc524b94839344f34518828c2),(4,p 0x1f7d95cb524a9283913cb24418820c2),(2,p 0x1f657294a10840d2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
