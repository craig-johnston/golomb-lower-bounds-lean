import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5418 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step12360 : Forces 15 137 12 [1,3,10,0,0,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step12361 : Forces 15 137 12 [1,3,10,11,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step22560 : Forces 15 137 13 [1,3,10,0,11,0,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22561 : Forces 15 137 13 [1,3,10,12,11,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22562 : Forces 15 137 13 [1,3,10,0,11,12,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step22563 : Forces 15 137 13 [1,3,10,0,11,0,6,12,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(96,p 0x75d396a1ab48b5a05ace54931478a41852082902),(385,p 0x3ae9cb50c5a45ad04c831468a41852082902),(1057,p 0x1d64b5a85ad244731458841842082102),(289,p 0xe96b5873182108)] ?_
  decide +kernel

theorem step22564 : Forces 15 137 13 [1,3,10,0,11,0,6,0,9,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22565 : Forces 15 137 13 [1,3,10,0,11,0,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step12362 : Forces 15 137 12 [1,3,10,0,11,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22561⟩, True.intro⟩, step22562⟩, True.intro⟩, step22563⟩, True.intro⟩, True.intro⟩, step22564⟩, step22565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12363 : Forces 15 137 12 [1,3,10,0,0,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step12364 : Forces 15 137 12 [1,3,10,0,0,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12365 : Forces 15 137 12 [1,3,10,0,0,0,6,0,9,8,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41caa278e41862083102),(416,p 0xe9cc58e62873125cb41caa278a41852082902)] ?_
  decide +kernel

theorem step12366 : Forces 15 137 12 [1,3,10,0,0,0,6,0,9,8,0,11,5,2] [] Required := by
  refine priced 9999 [(1176,p 0x74c5a85ad254941c89e58a41842082102),(589,p 0x16b59321071e6922106),(588,p 0x5ad621081e5922106),(588,p 0x16b5884207962108)] ?_
  decide +kernel

theorem step5419 : Forces 15 137 11 [1,3,10,0,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12361⟩, step12362⟩, step12363⟩, True.intro⟩, step12364⟩, True.intro⟩, True.intro⟩, step12365⟩, step12366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12367 : Forces 15 137 12 [1,3,0,10,0,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12368 : Forces 15 137 12 [1,3,11,10,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step12369 : Forces 15 137 12 [1,3,0,10,11,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step12370 : Forces 15 137 12 [1,3,0,10,0,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step12371 : Forces 15 137 12 [1,3,0,10,0,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12372 : Forces 15 137 12 [1,3,0,10,0,0,6,0,9,8,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e62873125cb41caa239483c618830c2),(1,p 0xe9cc58e62863125ca41c99e39482c518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step22566 : Forces 15 137 13 [1,3,0,10,0,0,6,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22567 : Forces 15 137 13 [1,3,12,10,0,0,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22568 : Forces 15 137 13 [1,3,0,10,12,0,6,0,9,8,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22569 : Forces 15 137 13 [1,3,0,10,0,12,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step22570 : Forces 15 137 13 [1,3,0,10,0,0,6,12,9,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22571 : Forces 15 137 13 [1,3,0,10,0,0,6,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12373 : Forces 15 137 12 [1,3,0,10,0,0,6,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step22566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22567⟩, True.intro⟩, step22568⟩, step22569⟩, True.intro⟩, step22570⟩, True.intro⟩, True.intro⟩, step22571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5420 : Forces 15 137 11 [1,3,0,10,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12368⟩, True.intro⟩, step12369⟩, step12370⟩, True.intro⟩, step12371⟩, True.intro⟩, True.intro⟩, step12372⟩, step12373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12374 : Forces 15 137 12 [1,3,0,0,10,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22572 : Forces 15 137 13 [1,3,11,0,10,0,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22573 : Forces 15 137 13 [1,3,11,12,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22574 : Forces 15 137 13 [1,3,11,0,10,12,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step22575 : Forces 15 137 13 [1,3,11,0,10,0,6,12,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(96,p 0x75d396a1ab48b5a05ace54931478a41852082902),(385,p 0x3ae9cb50c5a45ad04c831468a41852082902),(1057,p 0x1d64b5a85ad244731458841842082102),(289,p 0xe96b5873182108)] ?_
  decide +kernel

theorem step22576 : Forces 15 137 13 [1,3,11,0,10,0,6,0,9,8,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22577 : Forces 15 137 13 [1,3,11,0,10,0,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step12375 : Forces 15 137 12 [1,3,11,0,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22573⟩, True.intro⟩, step22574⟩, True.intro⟩, step22575⟩, True.intro⟩, True.intro⟩, step22576⟩, step22577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12376 : Forces 15 137 12 [1,3,0,11,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step12377 : Forces 15 137 12 [1,3,0,0,10,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step12378 : Forces 15 137 12 [1,3,0,0,10,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12379 : Forces 15 137 12 [1,3,0,0,10,0,6,0,9,8,11,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step22578 : Forces 15 137 13 [1,3,0,0,10,0,6,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22579 : Forces 15 137 13 [1,3,12,0,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22580 : Forces 15 137 13 [1,3,0,12,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22581 : Forces 15 137 13 [1,3,0,0,10,12,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step22582 : Forces 15 137 13 [1,3,0,0,10,0,6,12,9,8,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22583 : Forces 15 137 13 [1,3,0,0,10,0,6,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12380 : Forces 15 137 12 [1,3,0,0,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step22578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22579⟩, step22580⟩, True.intro⟩, step22581⟩, True.intro⟩, step22582⟩, True.intro⟩, True.intro⟩, step22583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5421 : Forces 15 137 11 [1,3,0,0,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12375⟩, step12376⟩, True.intro⟩, step12377⟩, True.intro⟩, step12378⟩, True.intro⟩, True.intro⟩, step12379⟩, step12380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12381 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step12382 : Forces 15 137 12 [1,3,11,0,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step22584 : Forces 15 137 13 [1,3,0,11,0,10,6,0,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22585 : Forces 15 137 13 [1,3,12,11,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22586 : Forces 15 137 13 [1,3,0,11,12,10,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22587 : Forces 15 137 13 [1,3,0,11,0,10,6,12,9,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step22588 : Forces 15 137 13 [1,3,0,11,0,10,6,0,9,8,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22589 : Forces 15 137 13 [1,3,0,11,0,10,6,0,9,8,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step12383 : Forces 15 137 12 [1,3,0,11,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22585⟩, True.intro⟩, step22586⟩, True.intro⟩, True.intro⟩, step22587⟩, True.intro⟩, True.intro⟩, step22588⟩, step22589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12384 : Forces 15 137 12 [1,3,0,0,11,10,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step12385 : Forces 15 137 12 [1,3,0,0,0,10,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12386 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,8,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12387 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5422 : Forces 15 137 11 [1,3,0,0,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12382⟩, step12383⟩, step12384⟩, True.intro⟩, True.intro⟩, step12385⟩, True.intro⟩, True.intro⟩, step12386⟩, step12387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5423 : Forces 15 137 11 [1,3,0,0,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step5424 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,8,10,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step5425 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,8,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2415 : Forces 15 137 10 [1,3,0,0,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step5418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5419⟩, step5420⟩, step5421⟩, step5422⟩, True.intro⟩, step5423⟩, True.intro⟩, True.intro⟩, step5424⟩, step5425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2416 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a32b94839344f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step2417 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1d396a32a94839544f2c518828c2),(476,p 0x1d396a32a94839344f2c518828c2),(477,p 0x2d6b2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step2418 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2b94839344f34518828c2),(2,p 0x74e62cbaea9283913cd24418820c2),(2,p 0xe630aaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step5426 : Forces 15 137 11 [1,3,9,0,0,0,6,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c9a278c41852082902),(2,p 0x3a73165d754941c89e68841842082102),(2,p 0x73185554c841c79a2108)] ?_
  decide +kernel

theorem step5427 : Forces 15 137 11 [1,3,9,10,0,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4d11ca40c51852882942),(1,p 0x3a73165d754941c89e3148)] ?_
  decide +kernel

theorem step5428 : Forces 15 137 11 [1,3,9,0,10,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(513,p 0x1d398b3acae520e4c831478c41852082902),(256,p 0x1d398b32ba64a0e44731458a41842082102),(257,p 0x1d398b2eba64a0e44731458a41842082102),(256,p 0x1d398b2eba64a0e44731458841842082102),(1026,p 0x154c8420318c)] ?_
  decide +kernel

theorem step5429 : Forces 15 137 11 [1,3,9,0,0,10,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2eba6420e21061e58841842082102),(1428,p 0x63185532108162108),(1429,p 0x5532108162108),(1428,p 0x154c8420294a)] ?_
  decide +kernel

theorem step5430 : Forces 15 137 11 [1,3,9,0,0,0,6,10,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x1d398b3ab96940a49c9a268a41852082902),(270,p 0x1d398b2ea92940949c89e58a41842082102),(1081,p 0x63185494a47962108)] ?_
  decide +kernel

theorem step5431 : Forces 15 137 11 [1,3,9,0,0,0,6,0,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d398b2e5a9254941c89e58a41842082102),(1666,p 0x294a1a294a)] ?_
  decide +kernel

theorem step5432 : Forces 15 137 11 [1,3,9,0,0,0,6,0,0,10,8,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1d398b1cc5195ca41c9a278a41852082902),(1,p 0x63184c84207962108)] ?_
  decide +kernel

theorem step5433 : Forces 15 137 11 [1,3,9,0,0,0,6,0,0,0,8,10,5,2] [] Required := by
  refine priced 10000 [(98,p 0x75d5cb41caa678e41862083102),(20,p 0x75d5ca41c9a678e41862083102),(98,p 0x75b5ca41c9a678e41862083102),(19,p 0x75b5ca41c9a268c41862083102),(196,p 0x7575ca41c9a268c41852082902),(157,p 0x75754a41c9a268c41852082902),(373,p 0x5d754941c89e58a41842082102),(490,p 0x1755321071e6922106),(157,p 0x55321081a294a)] ?_
  decide +kernel

theorem step2419 : Forces 15 137 10 [1,3,9,0,0,0,6,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5427⟩, step5428⟩, step5429⟩, True.intro⟩, step5430⟩, step5431⟩, step5432⟩, True.intro⟩, step5433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2420 : Forces 15 137 10 [1,3,0,9,0,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595ca41c9a2394834518828c2),(1,p 0x3a73165d754941c89e314824418820c2)] ?_
  decide +kernel

end Pure15L137
