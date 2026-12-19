import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1899 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32b9683954cf34618830c2),(4,p 0x1f7df356a32b94839344f34518828c2),(4,p 0x1f7d92d6a2ea9283913cb24418820c2),(2,p 0x1f64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step4983 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41caa678c41862083102),(4,p 0xfbef9ab5195ca41c9a278c41852082902),(4,p 0xfbec96b51754941c89e58841842082102),(2,p 0xfb25ad64c84206962108)] ?_
  decide +kernel

theorem step4984 : Forces 16 158 11 [1,6,9,10,0,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(238,p 0x7df7cf5a8cae5a0e55120a40e51872883942),(48,p 0x7df6cc5a8baa4a0e44f1ca40a51852882942),(1079,p 0x1f7d9316a2ea9283913c52902946),(16,p 0xfb2b96b5154c841c7962948),(79,p 0xfb2b96b51521081e294a),(16,p 0xf6b4b96b51521081e294a)] ?_
  decide +kernel

theorem step10402 : Forces 16 158 12 [1,6,9,0,10,0,4,0,0,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10403 : Forces 16 158 12 [1,6,9,11,10,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10404 : Forces 16 158 12 [1,6,9,0,10,11,4,0,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10405 : Forces 16 158 12 [1,6,9,0,10,0,4,11,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step10406 : Forces 16 158 12 [1,6,9,0,10,0,4,0,11,8,0,0,0,3,2] [] Required := by
  refine priced 9998 [(79,p 0x3efbe7ad43d6932620e54a31488e41872083902),(119,p 0x3efbe7ad435692e5a0e54931478e41862083102),(159,p 0x3efbe7ad431692e5a0e54931478e41862083102),(40,p 0x3efbe7ad431692e5a0e4c831478c41852082902),(674,p 0x3efb262d42d692a4a0e44731458a41842082102),(278,p 0x7d95cb5a889083873182108)] ?_
  decide +kernel

theorem step10407 : Forces 16 158 12 [1,6,9,0,10,0,4,0,0,8,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10408 : Forces 16 158 12 [1,6,9,0,10,0,4,0,0,8,0,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x3e7b587cf5a8cae5a0e54931478e41862083102),(1,p 0x3e7b587cd5a8caa520e4c831478a41852082902),(2,p 0x3e7b5864c5a8baa4a0e44731458841842082102)] ?_
  decide +kernel

theorem step10409 : Forces 16 158 12 [1,6,9,0,10,0,4,0,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step4985 : Forces 16 158 11 [1,6,9,0,10,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10403⟩, True.intro⟩, step10404⟩, True.intro⟩, step10405⟩, step10406⟩, True.intro⟩, step10407⟩, step10408⟩, step10409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4986 : Forces 16 158 11 [1,6,9,0,0,10,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(42,p 0x7df7cf5a8eae5a0e2d062a88e41872083902),(41,p 0x7df7cf5a8cae5a0e29062688e41872083902),(73,p 0x7df7cf5a8cae5a0e29062678e41862083102),(251,p 0x7df7cf5a8cae5a0e29062278e41862083102),(73,p 0x7df7cf5a8cae5a0e29062278c41862083102),(573,p 0x7df64c5a8baa4a0e21061e58841842082102),(52,p 0x3ecae5ad455121071e2108),(136,p 0xfb25ad655121071e2108),(52,p 0xfb25ad65512107162108)] ?_
  decide +kernel

theorem step4987 : Forces 16 158 11 [1,6,9,0,0,0,4,10,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(275,p 0x7df7cf5a8c96940b49caa688e41862083102),(110,p 0x7df7cf5a8c96940b49caa278c41852082902),(83,p 0x7df7cf5a8c96940a49caa278c41852082902),(110,p 0x7df7ce5a8c96940a49caa278c41852082902),(385,p 0x7df64c5a8b94940a49c89e58a41842082102),(55,p 0x3ec96b5894a47962108),(179,p 0x3ec96b5894a46962108),(55,p 0xfb25ad625291a294a)] ?_
  decide +kernel

theorem step4988 : Forces 16 158 11 [1,6,9,0,0,0,4,0,10,8,0,0,0,3,2] [] Required := by
  refine priced 1000004 [(8889,p 0x7df7cf5a87ad264c41cbaa88e41872083902),(26667,p 0x7df7cf5a87ad25cb41caa678e41872083902),(57777,p 0x7df64c5a85ad254a41c89e58a41842082102),(8889,p 0x7df64b5a85ad254941c79e58a41842082102),(22222,p 0x3ecae5ad444841c7962108)] ?_
  decide +kernel

theorem step4989 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,8,10,0,0,3,2] [] Required := by
  refine priced 9997 [(132,p 0x7df3d8b1ec5195cb41caa678e41862083102),(131,p 0x7df3d8b1ec5195cb41caa278e41862083102),(132,p 0x7df3d8b1ec5195cb41caa278c41862083102),(131,p 0x7df3d8b1cc5195cb41c9a278c41852082902),(132,p 0x7df3d8b1cc5195cb41c9a278a41852082902),(131,p 0x7df3d8b18c5195cb41c9a278a41852082902),(132,p 0x3e631855121071e5922106),(263,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step4990 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,8,0,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x7cf6b0f9eb5195cb41caa678e41862083102),(1,p 0x7cf6b0f9ab51954a41c9a278a41852082902),(2,p 0x7cf6b0c98b51754941c89e58841842082102)] ?_
  decide +kernel

theorem step4991 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1900 : Forces 16 158 10 [1,6,9,0,0,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step4984⟩, step4985⟩, step4986⟩, True.intro⟩, step4987⟩, step4988⟩, True.intro⟩, step4989⟩, step4990⟩, step4991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1901 : Forces 16 158 10 [1,6,0,9,0,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 84 [(2,p 0xfbef9eb5195cb41caa241483c618830c2),(2,p 0xfbef9eb5195cb41caa239483c518828c2),(1,p 0xfbef98b5175ca41c99e39482c518828c2),(1,p 0xfbee98b51754a41c89e39482c518828c2),(3,p 0xfbec96b51754941c89e294824418820c2)] ?_
  decide +kernel

theorem step4992 : Forces 16 158 11 [1,6,0,0,9,0,4,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10410 : Forces 16 158 12 [1,6,10,0,9,0,4,0,0,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step10411 : Forces 16 158 12 [1,6,10,11,9,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step10412 : Forces 16 158 12 [1,6,10,0,9,11,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10004 [(135,p 0x3efbe7ad46572d0714830a41488e41872083902),(406,p 0x3efbe7ad46572d0714830941478c41862083102),(135,p 0x3efbe72d46572d0714830941478c41862083102),(135,p 0x3ec96b5954c841c2108),(540,p 0xfb25ad64c84202108)] ?_
  decide +kernel

theorem step10413 : Forces 16 158 12 [1,6,10,0,9,0,4,11,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(139,p 0x3efbe7ad464b4a05a4e54931488e41862083102),(278,p 0x3efbe7ad464b4a05a4e54931478c41852082902),(347,p 0x3efbe62d45ca4a0524e4c831468a41852082902),(139,p 0x3efb262d45ca4a0524e44831458a41852082902),(69,p 0x3efb262d454a4a0524e44831458a41842082102),(209,p 0x1f6572d6a1494873182108)] ?_
  decide +kernel

theorem step16567 : Forces 16 158 13 [1,6,10,0,9,0,4,0,11,8,0,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step16568 : Forces 16 158 13 [1,6,10,12,9,0,4,0,11,8,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step16569 : Forces 16 158 13 [1,6,10,0,9,12,4,0,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step16570 : Forces 16 158 13 [1,6,10,0,9,0,4,12,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step16571 : Forces 16 158 13 [1,6,10,0,9,0,4,0,11,8,12,0,0,3,2] [] Required := by
  refine priced 4999 [(11,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(67,p 0x1f7cf62c7b143d892e5a0e54931478e41872083902),(11,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(334,p 0x1f7cf62c631431892e520e4c831478a41852082902),(223,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16572 : Forces 16 158 13 [1,6,10,0,9,0,4,0,11,8,0,12,0,3,2] [] Required := by
  refine priced 9993 [(265,p 0x1f3dac3e7ad43d6932620e54a31488e41872083902),(177,p 0x1f3dac3e6ad431692a520e4c831478a41852082902),(531,p 0x1f3dac3262d42d692a4a0e44731458a41842082102),(177,p 0x3e7b5864b5a8992838f1cc5162106)] ?_
  decide +kernel

theorem step16573 : Forces 16 158 13 [1,6,10,0,9,0,4,0,11,8,0,0,12,3,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step10414 : Forces 16 158 12 [1,6,10,0,9,0,4,0,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16568⟩, True.intro⟩, step16569⟩, True.intro⟩, step16570⟩, True.intro⟩, True.intro⟩, step16571⟩, step16572⟩, step16573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10415 : Forces 16 158 12 [1,6,10,0,9,0,4,0,0,8,11,0,0,3,2] [] Required := by
  refine priced 10003 [(206,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(52,p 0x3ef9ec58f628cae5a0e4c831478c41852082902),(257,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(258,p 0x3ef9ec58d628cae520e4c831478c41852082902),(52,p 0x3ef9ec58d628cae520e4c831468a41852082902),(412,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step10416 : Forces 16 158 12 [1,6,10,0,9,0,4,0,0,8,0,11,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x3e7b587cf5a8cae5a0e54931478e41862083102),(1,p 0x3e7b587cd5a8caa520e4c831478a41852082902),(2,p 0x3e7b5864c5a8baa4a0e44731458841842082102)] ?_
  decide +kernel

theorem step10417 : Forces 16 158 12 [1,6,10,0,9,0,4,0,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step4993 : Forces 16 158 11 [1,6,10,0,9,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10411⟩, True.intro⟩, step10412⟩, True.intro⟩, step10413⟩, step10414⟩, True.intro⟩, step10415⟩, step10416⟩, step10417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4994 : Forces 16 158 11 [1,6,0,10,9,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 204 [(1,p 0x7df7cf5a8cae5a0e54a31449883c718838c2),(16,p 0x7df7cd5a8cae520e4c8314398834518828c2),(3,p 0x7df64b5a8baa520e44831439882c518828c2),(2,p 0x3dad16b59344841c18c6)] ?_
  decide +kernel

theorem step4995 : Forces 16 158 11 [1,6,0,0,9,10,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 5002 [(29,p 0x7df7cf5a8cae5a0e29061482913c718838c2),(261,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(29,p 0x7df7cf5a8caa520e290612828f34618830c2),(116,p 0x3efb25ad45d5250710830b24418820c2),(29,p 0x7df2d6b2a890838b1c318818c2),(101,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step4996 : Forces 16 158 11 [1,6,0,0,9,0,4,10,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(186,p 0x7df7cf5a8c96940b49ca9462913c618830c2),(144,p 0x7df7cf5a8c96940b49ca92628f34518828c2),(415,p 0x7df7cc5a8b96940a49c990628d2c518828c2),(186,p 0x7df74c5a8b94940a49c890628d2c518828c2),(72,p 0x7df64b5a8a94940949c88e628b24318818c2),(129,p 0x3ec96b5894a4318c1c318818c2)] ?_
  decide +kernel

theorem step10418 : Forces 16 158 12 [1,6,0,0,9,0,4,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step10419 : Forces 16 158 12 [1,6,11,0,9,0,4,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step10420 : Forces 16 158 12 [1,6,0,11,9,0,4,0,10,8,0,0,0,3,2] [] Required := by
  refine priced 10004 [(67,p 0x3efbe6ad431692e5a0e54931441883c718838c2),(48,p 0x3efbe6ad431692e5a0e4c8314398834518828c2),(697,p 0x3efbe6ad431692e520e4c8314398834518828c2),(48,p 0x3efb25ad42d692e520e4c831439882c518828c2),(28,p 0x3efb25ad42d692e520e44731439882c518828c2),(115,p 0x1f7d92d6a16b495250722398a24418820c2),(29,p 0x1f7592d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step10421 : Forces 16 158 12 [1,6,0,0,9,11,4,0,10,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(46,p 0x3efbe7ad43d692e5a0e29061482933c718838c2),(502,p 0x3efbe7ad431692e5a0e290612828f34618830c2),(183,p 0x3efbe62d431692a520e290612828f34518828c2),(91,p 0x7df5cb5a8992838b24318818c2),(365,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10422 : Forces 16 158 12 [1,6,0,0,9,0,4,11,10,8,0,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad4316916b40b59ca92628f34618830c2),(4,p 0x1f7df356a18b48b5a0990628f34518828c2),(4,p 0xfbec96b50b5a488e628b24418820c2),(2,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step10423 : Forces 16 158 12 [1,6,0,0,9,0,4,0,10,8,11,0,0,3,2] [] Required := by
  refine priced 294 [(1,p 0x3ef9ec58f6287b1264c41cb9462933c718838c2),(4,p 0x3ef9ec58f6287b1264c41cb9462913c718838c2),(1,p 0x3ef9ec58f62863125cb41cb9462913c718838c2),(7,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(4,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(7,p 0x3ef9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step10424 : Forces 16 158 12 [1,6,0,0,9,0,4,0,10,8,0,11,0,3,2] [] Required := by
  refine priced 9996 [(139,p 0x3e7b587cf5a87ad264c41ca9462913c718838c2),(76,p 0x3e7b587cf5a872d25cb41ca92628f34518828c2),(558,p 0x3e7b587cc5a862d254a41c990628f2c518828c2),(203,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(101,p 0x1f3dac325ad44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step16574 : Forces 16 158 13 [1,6,0,0,9,0,4,0,10,8,0,0,11,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16575 : Forces 16 158 13 [1,6,12,0,9,0,4,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step16576 : Forces 16 158 13 [1,6,0,12,9,0,4,0,10,8,0,0,11,3,2] [] Required := by
  refine priced 10005 [(51,p 0xfbe7ad431692e5a0e54a31441883c718838c2),(757,p 0xfbe6ad431692e520e4c8314398834518828c2),(152,p 0xfb25ad42d692e520e44831439882c518828c2),(50,p 0x7d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step16577 : Forces 16 158 13 [1,6,0,0,9,12,4,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 5 7 12 15 16 ?_
  decide +kernel

theorem step16578 : Forces 16 158 13 [1,6,0,0,9,0,4,12,10,8,0,0,11,3,2] [] Required := by
  refine collision 6 8 12 15 16 ?_
  decide +kernel

theorem step16579 : Forces 16 158 13 [1,6,0,0,9,0,4,0,10,8,12,0,11,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16580 : Forces 16 158 13 [1,6,0,0,9,0,4,0,10,8,0,12,11,3,2] [] Required := by
  refine priced 10000 [(750,p 0x7cd5a862d25ca41c990628f34518828c2),(167,p 0x64b5a85ad254941c88e628b24418820c2),(83,p 0x325ad44c941c78e628b24318818c2),(250,p 0x325ad44c941c78e628b1c318818c2),(83,p 0x5ad644841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10425 : Forces 16 158 12 [1,6,0,0,9,0,4,0,10,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step16574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16575⟩, step16576⟩, True.intro⟩, step16577⟩, True.intro⟩, step16578⟩, True.intro⟩, True.intro⟩, step16579⟩, step16580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4997 : Forces 16 158 11 [1,6,0,0,9,0,4,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10419⟩, step10420⟩, True.intro⟩, step10421⟩, True.intro⟩, step10422⟩, True.intro⟩, True.intro⟩, step10423⟩, step10424⟩, step10425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4998 : Forces 16 158 11 [1,6,0,0,9,0,4,0,0,8,10,0,0,3,2] [] Required := by
  refine priced 10000 [(260,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(32,p 0x7df3d8b1ec5195cb41c990628f34518828c2),(98,p 0x7df3d8b1ac5195cb41c990628f34518828c2),(324,p 0x7df3d8b1ac5195ca41c990628f34518828c2),(33,p 0x7df3d8b1ac5195ca41c990628f2c518828c2),(97,p 0x7df3d8b18c5175ca41c990628f2c518828c2),(325,p 0x3e631855121070e63091c318818c2),(97,p 0x1ad6894a418c6)] ?_
  decide +kernel

theorem step4999 : Forces 16 158 11 [1,6,0,0,9,0,4,0,0,8,0,10,0,3,2] [] Required := by
  refine priced 588 [(26,p 0x7cf6b0f9eb5195ca41ca92628f3c518828c2),(1,p 0x7cf6b0f9eb5195ca41c990628f2c518828c2),(17,p 0x7cf6b0f98b51954a41c990628f2c518828c2),(1,p 0x7cf6b0f98b51954a41c990628d2c518828c2),(12,p 0x7cf6b0c98b51754a41c88e628b2c418820c2),(5,p 0x7cf6b0c96b5154c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step10426 : Forces 16 158 12 [1,6,0,0,9,0,4,0,0,8,0,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10427 : Forces 16 158 12 [1,6,11,0,9,0,4,0,0,8,0,0,10,3,2] [] Required := by
  refine priced 9998 [(748,p 0x1f7cc5a8baa520e44831478a41852082902),(68,p 0x1f7cc5a8baa520e44731458a41842082102),(68,p 0x7d92d6a2ea92838f1cc5162106),(204,p 0x7d92d6a2a990838f1cc5162106),(1293,p 0x6572d6a2a89083873182108)] ?_
  decide +kernel

theorem step10428 : Forces 16 158 12 [1,6,0,11,9,0,4,0,0,8,0,0,10,3,2] [] Required := by
  refine priced 10001 [(21,p 0x1f7cf5a8cae5a0e54a314498844718838c2),(20,p 0x1f7cd5a8cae5a0e54931441883c718838c2),(766,p 0x1f7cd5a8cae520e4c8314398834518828c2),(21,p 0x1f7cd5a8bae520e4c8314398834518828c2),(166,p 0x1f64b5a8bae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step10429 : Forces 16 158 12 [1,6,0,0,9,11,4,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10430 : Forces 16 158 12 [1,6,0,0,9,0,4,11,0,8,0,0,10,3,2] [] Required := by
  refine collision 6 8 12 15 15 ?_
  decide +kernel

theorem step16581 : Forces 16 158 13 [1,6,0,0,9,0,4,0,11,8,0,0,10,3,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step16582 : Forces 16 158 13 [1,6,12,0,9,0,4,0,11,8,0,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step16583 : Forces 16 158 13 [1,6,0,12,9,0,4,0,11,8,0,0,10,3,2] [] Required := by
  refine priced 10006 [(78,p 0xfbe7ad431692e5a0e54a31441883c718838c2),(77,p 0xfbe6ad431692e5a0e4c8314398834518828c2),(620,p 0xfbe6ad431692e520e4c8314398834518828c2),(78,p 0xfb662d42d692e520e4c831439882c518828c2),(77,p 0xfb25ad42d692a520e44731431882c518828c2),(78,p 0x7d92d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step16584 : Forces 16 158 13 [1,6,0,0,9,12,4,0,11,8,0,0,10,3,2] [] Required := by
  refine priced 10001 [(323,p 0xfbe7ad435692e5a0e29061282913c618830c2),(322,p 0xfbe72d42d692a520e250610828f2c518828c2),(645,p 0x1b5cb5a8990838b1c318818c2),(323,p 0x1b5cb5a8890838b1c318818c2)] ?_
  decide +kernel

theorem step16585 : Forces 16 158 13 [1,6,0,0,9,0,4,12,11,8,0,0,10,3,2] [] Required := by
  refine priced 17 [(1,p 0xfbe72d4316916b40b59ca92628f34518828c2),(1,p 0x3ec96b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step16586 : Forces 16 158 13 [1,6,0,0,9,0,4,0,11,8,12,0,10,3,2] [] Required := by
  refine priced 9998 [(167,p 0xf9ec58f6287b125cb41ca9462913c718838c2),(166,p 0xf9ec58f62863125cb41ca92628f3c518828c2),(167,p 0xf9ec58d62863125cb41c990628f34518828c2),(167,p 0xf9ec58c62863125cb41c990628f2c518828c2),(166,p 0xf9ec58c62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step16587 : Forces 16 158 13 [1,6,0,0,9,0,4,0,11,8,0,12,10,3,2] [] Required := by
  refine priced 10000 [(750,p 0x7cd5a862d25ca41c990628f34518828c2),(167,p 0x64b5a85ad254941c88e628b24418820c2),(83,p 0x325ad44c941c78e628b24318818c2),(250,p 0x325ad44c941c78e628b1c318818c2),(83,p 0x5ad644841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10431 : Forces 16 158 12 [1,6,0,0,9,0,4,0,11,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16582⟩, step16583⟩, True.intro⟩, step16584⟩, True.intro⟩, step16585⟩, True.intro⟩, True.intro⟩, step16586⟩, step16587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10432 : Forces 16 158 12 [1,6,0,0,9,0,4,0,0,8,11,0,10,3,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1cc5195cb41c990628f34518828c2),(1,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(2,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10433 : Forces 16 158 12 [1,6,0,0,9,0,4,0,0,8,0,11,10,3,2] [] Required := by
  refine priced 10001 [(77,p 0xf9eb51f5cb41ca9462913c718838c2),(77,p 0xf9eb5195ca41c990628f34518828c2),(308,p 0xf9ab5195ca41c990628f34518828c2),(76,p 0xf9ab51954a41c990628f2c518828c2),(154,p 0xf98b51754a41c890628d2c418820c2),(462,p 0xc96b51754941c88e628b24418820c2),(154,p 0xc96b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step5000 : Forces 16 158 11 [1,6,0,0,9,0,4,0,0,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step10426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10427⟩, step10428⟩, True.intro⟩, step10429⟩, True.intro⟩, step10430⟩, step10431⟩, True.intro⟩, step10432⟩, step10433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1902 : Forces 16 158 10 [1,6,0,0,9,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step4992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4993⟩, step4994⟩, True.intro⟩, step4995⟩, True.intro⟩, step4996⟩, step4997⟩, True.intro⟩, step4998⟩, step4999⟩, step5000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1903 : Forces 16 158 10 [1,6,0,0,0,9,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10006 [(27,p 0xfbef9eb51f64c41c5a0c5513c718838c2),(336,p 0xfbef9eb5195cb41c520c4cf3c618830c2),(63,p 0xfbef9eb5195cb41c520c44f3c618830c2),(133,p 0xfbef9eb51954a41c520c44f34518828c2),(53,p 0xfbef98b51754a41c4a0c44f2c418820c2),(26,p 0xfbed98b51754941c420c3cb24418820c2),(364,p 0xfbec96b51754941c420c3cb24418820c2),(124,p 0x7d95cb5a8aa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step1904 : Forces 16 158 10 [1,6,0,0,0,0,4,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 100 [(1,p 0xfbef9eb5192d281693954d13c718838c2),(3,p 0xfbef9eb5192d281693954d13c518828c2),(1,p 0xfbef9eb5192d281693954513c518828c2),(4,p 0xfbed98b51729281493913cb2c418820c2),(1,p 0xfbec96b51729281293913cb24418820c2),(2,p 0x7d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step1905 : Forces 16 158 10 [1,6,0,0,0,0,4,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(270,p 0xfbef9eb50f5a4b9683955513c718838c2),(195,p 0xfbef9eb50c5a4b96839544f34518828c2),(285,p 0xfbec98b50b5a4a9483913cb2c418820c2),(45,p 0xfbec96b50b5a4a9483913cb2c418820c2),(75,p 0xfbec96b50b5a4a92838f3cb2c418820c2),(149,p 0xfbec96b50b5a4a92838f3cb24418820c2),(90,p 0x7d95cb5a8890838f2c91c318818c2),(15,p 0xd6b4294a)] ?_
  decide +kernel

theorem step1906 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(11,p 0xfbe7b163d8a3ac9683974d13c718838c2),(12,p 0xfbe7b163d8a32b9683954d13c718838c2),(69,p 0xfbe7b163d8a32b9683954cf3c618830c2),(310,p 0xfbe7b163d8a32b9683954cf34618830c2),(69,p 0xfbe7b163d8a32b96839344f34618830c2),(275,p 0xfbe7b16398a32b96839344f2c518828c2),(23,p 0xfbe6b16318a2eb9483913cd2c518828c2),(379,p 0x1f318c2a890838f2c924318818c2)] ?_
  decide +kernel

theorem step1907 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xf9ed61f3d6a3ec9883955513c718838c2),(185,p 0xf9ed61f3d6a32b94839544f34518828c2),(186,p 0xf9ed61f316a32a94839344f2c518828c2),(185,p 0xf9ed619316a2ea9483913cb2c418820c2),(370,p 0xf9ed619316a2a99283913cb24418820c2)] ?_
  decide +kernel

theorem step5001 : Forces 16 158 11 [1,6,0,0,0,0,4,0,0,8,0,0,9,3,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32b9683954cf34618830c2),(4,p 0x7df356a32b94839344f34518828c2),(4,p 0x7d92d6a2ea9283913cb24418820c2),(2,p 0x64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step5002 : Forces 16 158 11 [1,6,10,0,0,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64c84206962108)] ?_
  decide +kernel

theorem step5003 : Forces 16 158 11 [1,6,0,10,0,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 10001 [(32,p 0x3ef9eb51f5cb41caa641483c718838c2),(64,p 0x3ef9eb5195cb41caa641483c718838c2),(386,p 0x3ef9eb5195cb41caa2394834518828c2),(169,p 0x3ee98b51754a41c89e39482c418820c2),(433,p 0x3ec96b51754941c89e31482c418820c2),(121,p 0x32b96b51544841c796294824318818c2)] ?_
  decide +kernel

theorem step10434 : Forces 16 158 12 [1,6,0,0,10,0,4,0,0,8,0,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step10435 : Forces 16 158 12 [1,6,11,0,10,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 9998 [(748,p 0x1f7cc5a8baa520e44831478a41852082902),(68,p 0x1f7cc5a8baa520e44731458a41842082102),(68,p 0x7d92d6a2ea92838f1cc5162106),(204,p 0x7d92d6a2a990838f1cc5162106),(1293,p 0x6572d6a2a89083873182108)] ?_
  decide +kernel

theorem step10436 : Forces 16 158 12 [1,6,0,11,10,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 9998 [(60,p 0x1f7cf5a8cae5a0e54931441883c718838c2),(15,p 0x1f7cf5a8cae5a0e549314418834518828c2),(602,p 0x1f7cd5a8cae520e4c8314398834518828c2),(300,p 0x1f74c5a8baa520e4c831439882c518828c2),(226,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step10437 : Forces 16 158 12 [1,6,0,0,10,11,4,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 10001 [(36,p 0x1f7cf5a8cae5a0e29061282913c718838c2),(535,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(36,p 0x1f7cf5a8cae520e290612828f34618830c2),(286,p 0xfb25ad45d5250710830b24418820c2),(143,p 0x7d72d6a2a890838b24318818c2),(107,p 0x64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step10438 : Forces 16 158 12 [1,6,0,0,10,0,4,11,0,8,0,0,9,3,2] [] Required := by
  refine priced 9999 [(408,p 0x1f7cf5a8c96940b49ca9262913c518828c2),(102,p 0x1f7cf5a8c96940b49c990628f2c518828c2),(153,p 0x1f74c5a8b94940a49c890628f2c518828c2),(357,p 0x1f64b5a8b94940949c88e628b24418820c2),(358,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step19659 : Forces 16 158 14 [1,6,0,0,10,0,4,0,11,8,0,0,9,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step19660 : Forces 16 158 14 [1,6,13,0,10,0,4,0,11,8,0,0,9,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step19661 : Forces 16 158 14 [1,6,0,13,10,0,4,0,11,8,0,0,9,3,2] [] Required := by
  refine priced 10000 [(103,p 0xfbe7ad43d692e5a0e5ca31449883c718838c2),(412,p 0xfbe62d42d692e520e4c831439882c518828c2),(516,p 0xfbe62d42d692a520e4c731439882c518828c2),(103,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step19662 : Forces 16 158 14 [1,6,0,0,10,13,4,0,11,8,0,0,9,3,2] [] Required := by
  refine priced 9999 [(408,p 0xfbe7ad43d692e5a0e29061482933c718838c2),(816,p 0x1f5cb5a8992838b24318818c2),(205,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step19663 : Forces 16 158 14 [1,6,0,0,10,0,4,13,11,8,0,0,9,3,2] [] Required := by
  refine priced 10004 [(267,p 0xfbe7ad4316916b40b59ca92628f3c618830c2),(400,p 0x7df356a18b48b5a0990628f2c518828c2),(133,p 0x3ec96b50b5a488e628b2c418820c2),(267,p 0x3ec96b50b5a488e628b24418820c2),(133,p 0x195cb5a878c62891c318818c2)] ?_
  decide +kernel

theorem step19664 : Forces 16 158 14 [1,6,0,0,10,0,4,0,11,8,13,0,9,3,2] [] Required := by
  refine priced 9999 [(357,p 0xf9ec58f6286b125cb41ca92628f34518828c2),(179,p 0xf9ec58f62863125cb41c990628f34518828c2),(178,p 0xf9ec58d62863125cb41c990628f2c518828c2),(715,p 0x18c61121070e630b1c318818c2),(892,p 0x18c61218c6)] ?_
  decide +kernel

theorem step19665 : Forces 16 158 14 [1,6,0,0,10,0,4,0,11,8,0,13,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x7cd5a862d254a41c990628f2c518828c2),(1,p 0x325ad44c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step16588 : Forces 16 158 13 [1,6,0,0,10,0,4,0,11,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step19659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19660⟩, step19661⟩, True.intro⟩, step19662⟩, True.intro⟩, step19663⟩, True.intro⟩, True.intro⟩, step19664⟩, step19665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10439 : Forces 16 158 12 [1,6,0,0,10,0,4,0,11,8,0,0,9,3,2] [] Required := by
  refine advance 12 14 ?_ step16588
  decide +kernel

theorem step10440 : Forces 16 158 12 [1,6,0,0,10,0,4,0,0,8,11,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1cc5195cb41c990628f34518828c2),(1,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(2,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10441 : Forces 16 158 12 [1,6,0,0,10,0,4,0,0,8,0,11,9,3,2] [] Required := by
  refine priced 10001 [(77,p 0xf9eb51f5cb41ca9462913c718838c2),(77,p 0xf9eb5195ca41c990628f34518828c2),(308,p 0xf9ab5195ca41c990628f34518828c2),(76,p 0xf9ab51954a41c990628f2c518828c2),(154,p 0xf98b51754a41c890628d2c418820c2),(462,p 0xc96b51754941c88e628b24418820c2),(154,p 0xc96b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step5004 : Forces 16 158 11 [1,6,0,0,10,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step10434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10435⟩, step10436⟩, True.intro⟩, step10437⟩, True.intro⟩, step10438⟩, step10439⟩, True.intro⟩, step10440⟩, step10441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5005 : Forces 16 158 11 [1,6,0,0,0,10,4,0,0,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 12 15 14 ?_
  decide +kernel

theorem step5006 : Forces 16 158 11 [1,6,0,0,0,0,4,10,0,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 12 15 14 ?_
  decide +kernel

theorem step10442 : Forces 16 158 12 [1,6,0,0,0,0,4,0,10,8,0,0,9,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10443 : Forces 16 158 12 [1,6,11,0,0,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step10444 : Forces 16 158 12 [1,6,0,11,0,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 10004 [(128,p 0x1f7cf5a87ad25cb41caa641483c718838c2),(291,p 0x1f7cf5a862d25cb41caa2394834518828c2),(200,p 0x1f7cc5a85ad254a41c99e39482c518828c2),(274,p 0x1f64b5a85ad254a41c89e31482c418820c2),(200,p 0x1f64b5a85ad254941c89e294824418820c2),(255,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step19666 : Forces 16 158 14 [1,6,0,0,11,0,4,0,10,8,0,0,9,3,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step19667 : Forces 16 158 14 [1,6,13,0,11,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step19668 : Forces 16 158 14 [1,6,0,13,11,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 9998 [(211,p 0xfbe7ad43d692e5a0e54a31441883c718838c2),(259,p 0xfbe7ad431692e5a0e4c831439882c518828c2),(221,p 0xfb662d42d692a520e44731439882c518828c2),(326,p 0xfb25ad42d692a520e44731431882c418820c2),(77,p 0xcae5ad444841c398c1c318818c2)] ?_
  decide +kernel

theorem step19669 : Forces 16 158 14 [1,6,0,0,11,13,4,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 9998 [(143,p 0xfbe7ad43d692e5a0e29061482913c718838c2),(428,p 0xfbe7ad431692e5a0e290612828f34618830c2),(286,p 0x7d92d6a16b495250710830b24418820c2),(143,p 0x1f5cb5a8990838b24318818c2),(143,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step19670 : Forces 16 158 14 [1,6,0,0,11,0,4,13,10,8,0,0,9,3,2] [] Required := by
  refine priced 10003 [(14,p 0xfbe7ad43d6916b40b59ca9462913c718838c2),(158,p 0xfbe7ad43d6916b40b59ca92628f3c718838c2),(35,p 0xfbe7ad4356916b40b59ca92628f3c518828c2),(443,p 0x7df356a16b48b5a0990628f2c518828c2),(20,p 0x3ee9ab50b5a4890628f2c518828c2),(371,p 0x3ec96b50b5a488e628b24418820c2),(36,p 0x3ec96b50b5a478e628b24318818c2),(57,p 0x1b5cb5a878e628b1c318818c2),(110,p 0x172d6a0e63091c318818c2)] ?_
  decide +kernel

theorem step19671 : Forces 16 158 14 [1,6,0,0,11,0,4,0,10,8,13,0,9,3,2] [] Required := by
  refine priced 9999 [(357,p 0xf9ec58f6286b125cb41ca92628f34518828c2),(179,p 0xf9ec58f62863125cb41c990628f34518828c2),(178,p 0xf9ec58d62863125cb41c990628f2c518828c2),(715,p 0x18c61121070e630b1c318818c2),(892,p 0x18c61218c6)] ?_
  decide +kernel

theorem step19672 : Forces 16 158 14 [1,6,0,0,11,0,4,0,10,8,0,13,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x7cd5a862d254a41c990628f2c518828c2),(1,p 0x325ad44c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step16589 : Forces 16 158 13 [1,6,0,0,11,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step19666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19667⟩, step19668⟩, True.intro⟩, step19669⟩, True.intro⟩, step19670⟩, True.intro⟩, True.intro⟩, step19671⟩, step19672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10445 : Forces 16 158 12 [1,6,0,0,11,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine advance 12 14 ?_ step16589
  decide +kernel

theorem step10446 : Forces 16 158 12 [1,6,0,0,0,11,4,0,10,8,0,0,9,3,2] [] Required := by
  refine priced 9997 [(357,p 0x1f7cf5a87ad264b41c5a0c4d13c718838c2),(714,p 0x1f64b5a85ad254941c420c3cb24418820c2),(358,p 0x64b5ac59218c6)] ?_
  decide +kernel

theorem step10447 : Forces 16 158 12 [1,6,0,0,0,0,4,11,10,8,0,0,9,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d22d6816b3954cf34618830c2),(4,p 0xfbe6ad4316916b41344f34518828c2),(4,p 0x7d92d6a16b4913cb24418820c2),(2,p 0xc96b58d2c91c318818c2)] ?_
  decide +kernel

theorem step10448 : Forces 16 158 12 [1,6,0,0,0,0,4,0,10,8,11,0,9,3,2] [] Required := by
  refine priced 9999 [(147,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(637,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(49,p 0xc630990838f2c91c318818c2),(442,p 0x318c10840f2c91c318818c2),(49,p 0x10840d2c91c318818c2),(441,p 0x1a59218c6)] ?_
  decide +kernel

theorem step10449 : Forces 16 158 12 [1,6,0,0,0,0,4,0,10,8,0,11,9,3,2] [] Required := by
  refine priced 10003 [(14,p 0xf9eb50f5a4b9683955513c718838c2),(158,p 0xf9eb50f5a4b9683954cf3c718838c2),(35,p 0xf9eb50d5a4b9683954cf3c518828c2),(443,p 0xf9ab50b5a4b94839344f2c518828c2),(20,p 0xe9ab50b5a4a94839144f2c518828c2),(371,p 0xc96b50b5a4a9283913cb24418820c2),(36,p 0xc96b50b5a4990838f3cb24318818c2),(21,p 0x5cb5a8990838f3cb1c318818c2),(36,p 0x5cb5a8890838f3cb1c318818c2),(110,p 0x5cb5a8890838f2c91c318818c2)] ?_
  decide +kernel

theorem step5007 : Forces 16 158 11 [1,6,0,0,0,0,4,0,10,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step10442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10443⟩, step10444⟩, step10445⟩, step10446⟩, True.intro⟩, step10447⟩, True.intro⟩, True.intro⟩, step10448⟩, step10449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5008 : Forces 16 158 11 [1,6,0,0,0,0,4,0,0,8,10,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x3e7b163d8a32b96839544f34518828c2),(1,p 0x3e7b163d8a2eb94839344f34518828c2),(1,p 0xa90840f2c91c318818c2),(2,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step5009 : Forces 16 158 11 [1,6,0,0,0,0,4,0,0,8,0,10,9,3,2] [] Required := by
  refine priced 10003 [(14,p 0x1f3d6a3eb9683955513c718838c2),(158,p 0x1f3d6a3eb9683954cf3c718838c2),(35,p 0x1f3d6a36b9683954cf3c518828c2),(443,p 0x1f356a2eb94839344f2c518828c2),(20,p 0x1d356a2ea94839144f2c518828c2),(371,p 0x192d6a2ea9283913cb24418820c2),(36,p 0x192d6a2e990838f3cb24318818c2),(21,p 0x172d6a2a990838f3cb1c318818c2),(36,p 0x172d6a2a890838f3cb1c318818c2),(110,p 0x172d6a26890838f2c91c318818c2)] ?_
  decide +kernel

theorem step1908 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,8,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step5001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5002⟩, step5003⟩, step5004⟩, step5005⟩, True.intro⟩, step5006⟩, step5007⟩, True.intro⟩, step5008⟩, step5009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step862 : Forces 16 158 9 [1,6,0,0,0,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1900⟩, step1901⟩, step1902⟩, step1903⟩, True.intro⟩, step1904⟩, step1905⟩, True.intro⟩, step1906⟩, step1907⟩, step1908⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
