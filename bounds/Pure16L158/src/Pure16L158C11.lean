import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step991 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32b9683954cf34618830c2),(4,p 0x1f7df356a32b94839344f34518828c2),(4,p 0x1f7d92d6a2ea9283913cb24418820c2),(2,p 0x1f64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step2220 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,7,0,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41caa678c41862083102),(4,p 0xfbef9ab5195ca41c9a278c41852082902),(4,p 0xfbec96b51754941c89e58841842082102),(2,p 0xfb25ad64c84206962108)] ?_
  decide +kernel

theorem step2221 : Forces 16 158 11 [1,3,9,10,0,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(78,p 0x7df7cf5a8cae5a0e5531ca40e51872883942),(310,p 0x7df7cf5a8cae5a0e5531ca40e51862883142),(77,p 0x7df7ce5a8caa520e4d11ca40e51852882942),(543,p 0x1f7db316a2ea9483913c52902946),(232,p 0x3ecae5ad455121071e294a)] ?_
  decide +kernel

theorem step5571 : Forces 16 158 12 [1,3,9,0,10,0,5,0,0,7,0,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step5572 : Forces 16 158 12 [1,3,9,11,10,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step5573 : Forces 16 158 12 [1,3,9,0,10,11,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10005 [(167,p 0x3efbe7ad46572d0714830a41488e41872083902),(500,p 0x3efbe7ad46572d0714830941478c41862083102),(333,p 0x3ec96b59544841c2108),(333,p 0xfb25ad64c84202108),(667,p 0x6318)] ?_
  decide +kernel

theorem step5574 : Forces 16 158 12 [1,3,9,0,10,0,5,11,0,7,0,0,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(395,p 0x3efb662d45ca4a0524e44831458a41852082902),(263,p 0x3ec96b5894a4318c),(132,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step5575 : Forces 16 158 12 [1,3,9,0,10,0,5,0,11,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(190,p 0x3efbe7ad43d69325a0e54a31478e41872083902),(191,p 0x3efbe7ad431692e5a0e54931478c41862083102),(95,p 0x3efb262d42d692a520e44731458a41852082902),(572,p 0x3efb262d42d692a4a0e44731458a41842082102),(285,p 0x7d95cb5a889083873182108)] ?_
  decide +kernel

theorem step5576 : Forces 16 158 12 [1,3,9,0,10,0,5,0,0,7,11,0,0,6,2] [] Required := by
  refine priced 9999 [(136,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(228,p 0x3ef9ec58f628cae5a0e54831478e41862083102),(136,p 0x3ef9ec58f628cae5a0e54831478c41862083102),(227,p 0x3ef9ec58d628cae5a0e4c831468a41852082902),(91,p 0x3ef9ac58c628baa520e44731458a41852082902),(364,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step5577 : Forces 16 158 12 [1,3,9,0,10,0,5,0,0,7,0,11,0,6,2] [] Required := by
  refine priced 9998 [(161,p 0x3e7b587cf5a8db25a0e54a31488e41872083902),(484,p 0x3e7b587cd5a8caa520e4c831478a41852082902),(484,p 0x3e7b5864c5a8baa4a0e44731458841842082102),(161,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step5578 : Forces 16 158 12 [1,3,9,0,10,0,5,0,0,7,0,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x1f6cc5a8baa4a0e44731458a41852082902),(1,p 0x195cb5a8aa2420e3c63142108),(1,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step2222 : Forces 16 158 11 [1,3,9,0,10,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step5571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5572⟩, True.intro⟩, step5573⟩, True.intro⟩, step5574⟩, step5575⟩, True.intro⟩, step5576⟩, step5577⟩, step5578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2223 : Forces 16 158 11 [1,3,9,0,0,10,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5932108162108)] ?_
  decide +kernel

theorem step2224 : Forces 16 158 11 [1,3,9,0,0,0,5,10,0,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(72,p 0x7df7cf5a8c98940b49caa688e41872083902),(288,p 0x7df7cf5a8c96940b49caa278c41852082902),(287,p 0x7df6cc5a8b94940a49c8a258a41852082902),(72,p 0x7df64c5a8b94940a49c8a258a41852082902),(288,p 0x7df64c5a8b94940a49c8a258a41842082102),(72,p 0x7df64c5a8a94940949c89e58841842082102),(432,p 0xeb2b96b5094a47962108),(216,p 0x36c96b5894a47962108)] ?_
  decide +kernel

theorem step2225 : Forces 16 158 11 [1,3,9,0,0,0,5,0,10,7,0,0,0,6,2] [] Required := by
  refine priced 10004 [(119,p 0x7df7cf5a87ad264c41cbaa88e41872083902),(60,p 0x7df7cf5a87ad264b41caa678e41872083902),(90,p 0x7df7cf5a86ad25cb41caa678e41872083902),(59,p 0x7df6cc5a862d254a41c89e58a41852082902),(329,p 0x7df64c5a85ad254a41c89e58a41842082102),(627,p 0x7dd64b5a85ad254941c79e58841842082102),(626,p 0x6d92d6b1a294a)] ?_
  decide +kernel

theorem step2226 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,7,10,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x7df3d8b1ec5195cb41caa278e41862083102),(1,p 0x7df3d8b1ac5195cb41c9a278a41852082902),(1,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step2227 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(111,p 0x7cf6b0f9eb51b64b41caaa88e41872083902),(111,p 0x7cf6b0f9eb51b64b41caa678e41872083902),(334,p 0x7cf6b0f9ab51954a41c9a278a41852082902),(222,p 0x7cf6b0d98b51754a41c89e58a41842082102),(222,p 0x7cf6b0c98b51754941c89e58841842082102),(111,p 0x7cf6b0c98b5154c941c89e58841842082102),(222,p 0x35ad16b59321081a294a)] ?_
  decide +kernel

theorem step2228 : Forces 16 158 11 [1,3,9,0,0,0,5,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64c84206962108)] ?_
  decide +kernel

theorem step992 : Forces 16 158 10 [1,3,9,0,0,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step2220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step2221⟩, step2222⟩, step2223⟩, True.intro⟩, step2224⟩, step2225⟩, True.intro⟩, step2226⟩, step2227⟩, step2228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step993 : Forces 16 158 10 [1,3,0,9,0,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(100,p 0xfbef9eb51f64b41cba641483c718838c2),(199,p 0xfbef9eb5195cb41caa241483c618830c2),(66,p 0xfbef9eb5195cb41caa239482c518828c2),(27,p 0xfbef9ab5195cb41caa239482c518828c2),(120,p 0xfbed98b51754a41c89e39482c518828c2),(511,p 0xfbed98b51754a41c89e31482c418820c2),(140,p 0x3ecae5ad455121071e294a1c318818c2)] ?_
  decide +kernel

theorem step2229 : Forces 16 158 11 [1,3,0,0,9,0,5,0,0,7,0,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41ca92628f34618830c2),(4,p 0xfbef9ab5195ca41c990628f34518828c2),(4,p 0xfbec96b51754941c88e628b24418820c2),(2,p 0x3ec96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step5579 : Forces 16 158 12 [1,3,10,0,9,0,5,0,0,7,0,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step5580 : Forces 16 158 12 [1,3,10,11,9,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step5581 : Forces 16 158 12 [1,3,10,0,9,11,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10005 [(167,p 0x3efbe7ad46572d0714830a41488e41872083902),(500,p 0x3efbe7ad46572d0714830941478c41862083102),(333,p 0x3ec96b59544841c2108),(333,p 0xfb25ad64c84202108),(667,p 0x6318)] ?_
  decide +kernel

theorem step5582 : Forces 16 158 12 [1,3,10,0,9,0,5,11,0,7,0,0,0,6,2] [] Required := by
  refine priced 9998 [(526,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(395,p 0x3efb662d45ca4a0524e44831458a41852082902),(263,p 0x3ec96b5894a4318c),(132,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step5583 : Forces 16 158 12 [1,3,10,0,9,0,5,0,11,7,0,0,0,6,2] [] Required := by
  refine priced 10005 [(323,p 0x3efbe7ad43d69325a0e54a31478e41872083902),(322,p 0x3efb662d42d692a520e44731458a41852082902),(323,p 0x3efb262d42d692a520e44731458a41842082102),(322,p 0x1f6572d6a22420e3c63142108)] ?_
  decide +kernel

theorem step5584 : Forces 16 158 12 [1,3,10,0,9,0,5,0,0,7,11,0,0,6,2] [] Required := by
  refine priced 9999 [(136,p 0x3ef9ec58f628cae5a0e54931478e41862083102),(228,p 0x3ef9ec58f628cae5a0e54831478e41862083102),(136,p 0x3ef9ec58f628cae5a0e54831478c41862083102),(227,p 0x3ef9ec58d628cae5a0e4c831468a41852082902),(91,p 0x3ef9ac58c628baa520e44731458a41852082902),(364,p 0x1f318c2a89083873182108)] ?_
  decide +kernel

theorem step5585 : Forces 16 158 12 [1,3,10,0,9,0,5,0,0,7,0,11,0,6,2] [] Required := by
  refine priced 9998 [(161,p 0x3e7b587cf5a8db25a0e54a31488e41872083902),(484,p 0x3e7b587cd5a8caa520e4c831478a41852082902),(484,p 0x3e7b5864c5a8baa4a0e44731458841842082102),(161,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step5586 : Forces 16 158 12 [1,3,10,0,9,0,5,0,0,7,0,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x1f6cc5a8baa4a0e44731458a41852082902),(1,p 0x195cb5a8aa2420e3c63142108),(1,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step2230 : Forces 16 158 11 [1,3,10,0,9,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step5579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5580⟩, True.intro⟩, step5581⟩, True.intro⟩, step5582⟩, step5583⟩, True.intro⟩, step5584⟩, step5585⟩, step5586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2231 : Forces 16 158 11 [1,3,0,10,9,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(52,p 0x7df7cd5a8cae5a0e54a314498844718838c2),(777,p 0x7df7cd5a8cae520e4c8314398834518828c2),(26,p 0x7df64b5a8bae520e44831439882c518828c2),(26,p 0x7df64b5a8baa520e44731431882c518828c2),(103,p 0x3efb25ad45d5250722398a24418820c2),(26,p 0x3edb25ad45d5250722398a24418820c2),(26,p 0x3ecae5ad45d5250722398a24418820c2)] ?_
  decide +kernel

theorem step2232 : Forces 16 158 11 [1,3,0,0,9,10,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(84,p 0x7df7cf5a8cae5a0e29061482913c718838c2),(507,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(84,p 0x7df7cf5a8cae520e290612828f34618830c2),(84,p 0x3efb25ad45d5250710830b24418820c2),(169,p 0x7df2d6b2a990838b1c318818c2),(127,p 0x1f64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step2233 : Forces 16 158 11 [1,3,0,0,9,0,5,10,0,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(102,p 0x7df7cf5a8c96940b49ca9462913c618830c2),(237,p 0x7df7cf5a8c96940b49ca92628f34518828c2),(203,p 0x7df7cd5a8b96940a49c990628f2c518828c2),(102,p 0x7df74c5a8b96940a49c990628d2c518828c2),(203,p 0x7df74c5a8b94940a49c990628d2c518828c2),(136,p 0x7df6cc5a8b94940a49c890628b2c518828c2),(170,p 0x3ec96b5894a4398c1c318818c2)] ?_
  decide +kernel

theorem step2234 : Forces 16 158 11 [1,3,0,0,9,0,5,0,10,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(304,p 0x7df7cf5a87ad264b41ca9462913c718838c2),(44,p 0x7df7cf5a87ad264b41ca94628f3c718838c2),(87,p 0x7df7cd5a862d25ca41c990628f2c518828c2),(130,p 0x7df6cc5a85ad254a41c88e628b2c518828c2),(348,p 0x7df64c5a85ad254a41c88e628b2c418820c2),(130,p 0xfb2b96b51121070e63091c318818c2)] ?_
  decide +kernel

theorem step2235 : Forces 16 158 11 [1,3,0,0,9,0,5,0,0,7,10,0,0,6,2] [] Required := by
  refine priced 50 [(2,p 0x7df3d8b1ec5195cb41ca92628f34618830c2),(1,p 0x7df3d8b1ac5195cb41c990628f34518828c2),(1,p 0x7df3d8b1ac5195ca41c990628f2c518828c2),(1,p 0x3e631855121070e630b1c318818c2),(1,p 0xf98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step2236 : Forces 16 158 11 [1,3,0,0,9,0,5,0,0,7,0,10,0,6,2] [] Required := by
  refine priced 9998 [(10,p 0x7cf6b0f9eb51f64b41ca9462913c718838c2),(53,p 0x7cf6b0f9eb51b5cb41ca9462913c718838c2),(177,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(52,p 0x7cf6b0f9eb5195ca41ca92628f34618830c2),(313,p 0x7cf6b0f9ab51954a41c990628f2c518828c2),(21,p 0x7cf6b0d98b51754a41c890628f2c518828c2),(522,p 0x7cf6b0c98b51754941c88e628b24418820c2)] ?_
  decide +kernel

theorem step5587 : Forces 16 158 12 [1,3,0,0,9,0,5,0,0,7,0,0,10,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step5588 : Forces 16 158 12 [1,3,11,0,9,0,5,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1f6cc5a8baa4a0e44731458a41852082902),(1,p 0x195cb5a8aa2420e3c63142108),(1,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step5589 : Forces 16 158 12 [1,3,0,11,9,0,5,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 9995 [(55,p 0x1f7cf5a8cae5a0e54a31441883c718838c2),(718,p 0x1f7cd5a8cae520e4c8314398834518828c2),(111,p 0x1f6cc5a8bae520e4c831439882c518828c2),(55,p 0x1f64c5a8bae520e44831439882c518828c2),(55,p 0x1f64b5a8baa520e44731431882c518828c2)] ?_
  decide +kernel

theorem step5590 : Forces 16 158 12 [1,3,0,0,9,11,5,0,0,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step5591 : Forces 16 158 12 [1,3,0,0,9,0,5,11,0,7,0,0,10,6,2] [] Required := by
  refine collision 6 8 12 14 16 ?_
  decide +kernel

theorem step5592 : Forces 16 158 12 [1,3,0,0,9,0,5,0,11,7,0,0,10,6,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step5593 : Forces 16 158 12 [1,3,0,0,9,0,5,0,0,7,11,0,10,6,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step5594 : Forces 16 158 12 [1,3,0,0,9,0,5,0,0,7,0,11,10,6,2] [] Required := by
  refine priced 9999 [(513,p 0xf9eb5195ca41c990628f2c518828c2),(384,p 0xd98b51754a41c890628f2c518828c2),(385,p 0xb96b5154c941c78e628b1c318818c2),(256,p 0x5ad654842078c62891c318818c2)] ?_
  decide +kernel

theorem step2237 : Forces 16 158 11 [1,3,0,0,9,0,5,0,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step5587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5588⟩, step5589⟩, True.intro⟩, step5590⟩, True.intro⟩, step5591⟩, step5592⟩, True.intro⟩, step5593⟩, step5594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step994 : Forces 16 158 10 [1,3,0,0,9,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step2229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2230⟩, step2231⟩, True.intro⟩, step2232⟩, True.intro⟩, step2233⟩, step2234⟩, True.intro⟩, step2235⟩, step2236⟩, step2237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step995 : Forces 16 158 10 [1,3,0,0,0,9,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xfbef9eb51b64b41c520c5513c718838c2),(667,p 0xfbed98b51754941c420c3cd24418820c2),(333,p 0x7d95cb5a8aa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step996 : Forces 16 158 10 [1,3,0,0,0,0,5,9,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(163,p 0xfbef9eb51931281693954d13c618830c2),(93,p 0xfbef9ab5192d2816939544f2c518828c2),(139,p 0xfbef9ab5172d2814939344f2c518828c2),(163,p 0xfbef98b5172d2814939344f2c518828c2),(140,p 0xfbef98b5172d2814939344d2c518828c2),(69,p 0xfbee98b5172d2814939344d2c518828c2),(140,p 0xfbec98b517292814939144b24418820c2),(163,p 0xfbec98b51529281293913cb24418820c2),(209,p 0x1f6572d6a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step997 : Forces 16 158 10 [1,3,0,0,0,0,5,0,9,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(37,p 0xfbef9eb50f5a4c9683975513c718838c2),(263,p 0xfbef9eb50f5a4c9683955513c718838c2),(149,p 0xfbef9ab50c5a4b96839544f2c518828c2),(75,p 0xfbed98b50b5a4a9483913cd2c518828c2),(525,p 0xfbec96b50b5a4a92838f3cb24418820c2),(112,p 0x7d95cb5a8890838f2c91c318818c2)] ?_
  decide +kernel

theorem step998 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,7,9,0,0,6,2] [] Required := by
  refine priced 10000 [(104,p 0xfbe7b163d8a3ec9683974d13c718838c2),(261,p 0xfbe7b163d8a32b9683954cf34618830c2),(260,p 0xfbe7b163d8a32b96839544f34518828c2),(156,p 0xfbe6b16318a2eb9483913cd2c518828c2),(209,p 0x1f318c26890838f2c924318818c2),(156,p 0x7cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step999 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,7,0,9,0,6,2] [] Required := by
  refine priced 1000000 [(2924,p 0xf9ed61f3d6a3ec9883975513c718838c2),(2924,p 0xf9ed61f3d6a3ec9883955513c718838c2),(8772,p 0xf9ed61f3d6a36c9683955513c718838c2),(40936,p 0xf9ed61f356a32a94839344f2c518828c2),(5848,p 0xf9ed61f316a32a94839344f2c518828c2),(8771,p 0xf9ed61f316a32a94839344d2c518828c2),(29240,p 0xf9ed619316a2ea9283913cb24418820c2),(11696,p 0xf9ed619316a2aa9283913cb24418820c2),(11696,p 0x35ad16b59321081e294a1c318818c2)] ?_
  decide +kernel

theorem step2238 : Forces 16 158 11 [1,3,0,0,0,0,5,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32b9683954cf34618830c2),(4,p 0x7df356a32b94839344f34518828c2),(4,p 0x7d92d6a2ea9283913cb24418820c2),(2,p 0x64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step2239 : Forces 16 158 11 [1,3,10,0,0,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x325ad64c84206962108)] ?_
  decide +kernel

theorem step2240 : Forces 16 158 11 [1,3,0,10,0,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 10002 [(189,p 0x3ef9eb51b5cb41caa641483c718838c2),(246,p 0x3ef9eb5195cb41caa2394834518828c2),(75,p 0x3ed98b51754a41c89e39482c518828c2),(416,p 0x3ed98b51754a41c89e31482c418820c2),(95,p 0x3ec98b51754a41c89e31482c418820c2),(151,p 0xcae5ad455121071e294a1c318818c2)] ?_
  decide +kernel

theorem step5595 : Forces 16 158 12 [1,3,0,0,10,0,5,0,0,7,0,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step5596 : Forces 16 158 12 [1,3,11,0,10,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step5597 : Forces 16 158 12 [1,3,0,11,10,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 9995 [(55,p 0x1f7cf5a8cae5a0e54a31441883c718838c2),(718,p 0x1f7cd5a8cae520e4c8314398834518828c2),(111,p 0x1f6cc5a8bae520e4c831439882c518828c2),(55,p 0x1f64c5a8bae520e44831439882c518828c2),(55,p 0x1f64b5a8baa520e44731431882c518828c2)] ?_
  decide +kernel

theorem step5598 : Forces 16 158 12 [1,3,0,0,10,11,5,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 9999 [(40,p 0x1f7cf5a8fae5a0e29061482913c718838c2),(81,p 0x1f7cf5a8cae5a0e29061282913c718838c2),(404,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(81,p 0x1f7cf5a8cae520e290612828f34618830c2),(283,p 0xfb25ad45d5250710830b24418820c2),(121,p 0x7d72d6a2a89083891c318818c2),(101,p 0x64b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step5599 : Forces 16 158 12 [1,3,0,0,10,0,5,11,0,7,0,0,9,6,2] [] Required := by
  refine priced 10002 [(824,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(117,p 0x1f6cc5a8b94940a49c990628d2c418820c2),(118,p 0x1f64b5a8a94940949c88e628b24418820c2),(353,p 0xcae5ad45494a078c62891c318818c2)] ?_
  decide +kernel

theorem step11037 : Forces 16 158 13 [1,3,0,0,10,0,5,0,11,7,0,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step11038 : Forces 16 158 13 [1,3,12,0,10,0,5,0,11,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11039 : Forces 16 158 13 [1,3,0,12,10,0,5,0,11,7,0,0,9,6,2] [] Required := by
  refine priced 9998 [(89,p 0xfbe7ad435692e5a0e54a31441883c718838c2),(90,p 0xfbe6ad431692e5a0e4c8314398834518828c2),(535,p 0xfbe6ad431692e520e4c8314398834518828c2),(90,p 0xfb662d42d692e520e4c831439882c518828c2),(178,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step11040 : Forces 16 158 13 [1,3,0,0,10,12,5,0,11,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step11041 : Forces 16 158 13 [1,3,0,0,10,0,5,12,11,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step11042 : Forces 16 158 13 [1,3,0,0,10,0,5,0,11,7,12,0,9,6,2] [] Required := by
  refine priced 10004 [(29,p 0xf9ec58f6287b125cb41ca9262913c718838c2),(145,p 0xf9ec58f6286b125cb41ca9262913c718838c2),(29,p 0xf9ec58f6286b125cb41ca92628f3c718838c2),(609,p 0xf9ec58d62863125cb41c990628f2c518828c2),(405,p 0x631821080e63091c318818c2),(87,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11043 : Forces 16 158 13 [1,3,0,0,10,0,5,0,11,7,0,12,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(209,p 0x64b5a85ad254941c88e628b24418820c2),(208,p 0x325ad44c941c78e628b1c318818c2),(208,p 0x5ad644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step5600 : Forces 16 158 12 [1,3,0,0,10,0,5,0,11,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step11037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11038⟩, step11039⟩, True.intro⟩, step11040⟩, True.intro⟩, step11041⟩, True.intro⟩, True.intro⟩, step11042⟩, step11043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5601 : Forces 16 158 12 [1,3,0,0,10,0,5,0,0,7,11,0,9,6,2] [] Required := by
  refine priced 10000 [(112,p 0x1f3d8b1ec51b5cb41ca92628f3c718838c2),(225,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(562,p 0x1f3d8b1ac5175ca41c990628f2c518828c2),(337,p 0x18c61544841c78c62891c318818c2),(225,p 0x94a418c6)] ?_
  decide +kernel

theorem step5602 : Forces 16 158 12 [1,3,0,0,10,0,5,0,0,7,0,11,9,6,2] [] Required := by
  refine priced 9999 [(513,p 0xf9eb5195ca41c990628f2c518828c2),(384,p 0xd98b51754a41c890628f2c518828c2),(385,p 0xb96b5154c941c78e628b1c318818c2),(256,p 0x5ad654842078c62891c318818c2)] ?_
  decide +kernel

theorem step2241 : Forces 16 158 11 [1,3,0,0,10,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step5595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5596⟩, step5597⟩, True.intro⟩, step5598⟩, True.intro⟩, step5599⟩, step5600⟩, True.intro⟩, step5601⟩, step5602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2242 : Forces 16 158 11 [1,3,0,0,0,10,5,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 12 14 15 ?_
  decide +kernel

theorem step2243 : Forces 16 158 11 [1,3,0,0,0,0,5,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 12 14 15 ?_
  decide +kernel

theorem step2244 : Forces 16 158 11 [1,3,0,0,0,0,5,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step2245 : Forces 16 158 11 [1,3,0,0,0,0,5,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step2246 : Forces 16 158 11 [1,3,0,0,0,0,5,0,0,7,0,10,9,6,2] [] Required := by
  refine priced 10002 [(667,p 0x1f3d6a32a94839544f2c518828c2),(666,p 0x192d6a2a99283913cb24418820c2),(667,p 0x94a4294a)] ?_
  decide +kernel

theorem step1000 : Forces 16 158 10 [1,3,0,0,0,0,5,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step2238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2239⟩, step2240⟩, step2241⟩, step2242⟩, True.intro⟩, step2243⟩, step2244⟩, True.intro⟩, step2245⟩, step2246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step652 : Forces 16 158 9 [1,3,0,0,0,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step992⟩, step993⟩, step994⟩, step995⟩, True.intro⟩, step996⟩, step997⟩, True.intro⟩, step998⟩, step999⟩, step1000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430 : Forces 16 158 8 [1,3,0,0,0,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine advance 13 15 ?_ step652
  decide +kernel

end Pure16L158
