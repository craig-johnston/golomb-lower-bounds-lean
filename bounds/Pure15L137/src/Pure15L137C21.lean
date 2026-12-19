import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3620 : Forces 15 137 11 [1,3,0,0,9,0,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8327 : Forces 15 137 12 [1,3,10,0,9,0,5,0,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8328 : Forces 15 137 12 [1,3,10,11,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8329 : Forces 15 137 12 [1,3,10,0,9,11,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 40 [(2,p 0xebae9ca4972d0714830941478e41872083902),(1,p 0x75d5cb524992838841858841842082102),(3,p 0x3abaa52924c841c2108),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step8330 : Forces 15 137 12 [1,3,10,0,9,0,5,11,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(615,p 0xebad98a48b520528e4c931468a41852082902),(462,p 0xebac96a48a520528e4c831468a41852082902),(154,p 0x3abaa52923c63142108),(154,p 0x3abaa52923463142108),(307,p 0x325ad6)] ?_
  decide +kernel

theorem step17336 : Forces 15 137 13 [1,3,10,0,9,0,5,0,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17337 : Forces 15 137 13 [1,3,10,12,9,0,5,0,7,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17338 : Forces 15 137 13 [1,3,10,0,9,12,5,0,7,11,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step17339 : Forces 15 137 13 [1,3,10,0,9,0,5,12,7,11,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x75d396a1cb48b5a05ace54a31478e41862083102),(4,p 0x3ae9cb50b5a45ad04c831468a41852082902),(2,p 0x1d74c5a85ad244831468a41852082902),(6,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step17340 : Forces 15 137 13 [1,3,10,0,9,0,5,0,7,11,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17341 : Forces 15 137 13 [1,3,10,0,9,0,5,0,7,11,0,12,6,2] [] Required := by
  refine collision 8 10 11 13 18 ?_
  decide +kernel

theorem step8331 : Forces 15 137 12 [1,3,10,0,9,0,5,0,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step17336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17337⟩, True.intro⟩, step17338⟩, True.intro⟩, step17339⟩, True.intro⟩, True.intro⟩, step17340⟩, step17341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17342 : Forces 15 137 13 [1,3,10,0,9,0,5,0,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17343 : Forces 15 137 13 [1,3,10,12,9,0,5,0,7,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17344 : Forces 15 137 13 [1,3,10,0,9,12,5,0,7,0,11,0,6,2] [] Required := by
  refine priced 10005 [(208,p 0x74e62ce9ca4972d0714830941488e41872083902),(209,p 0x74e62ce9ca4972d0714830941478e41872083902),(625,p 0x3a73165cb524992838841858841842082102),(1250,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step17345 : Forces 15 137 13 [1,3,10,0,9,0,5,12,7,0,11,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x74e62ce98a48b520528e4c931468a41852082902),(555,p 0x74e62cc96a48a520528e4c831468a41852082902),(556,p 0xc630318c)] ?_
  decide +kernel

theorem step17346 : Forces 15 137 13 [1,3,10,0,9,0,5,0,7,12,11,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17347 : Forces 15 137 13 [1,3,10,0,9,0,5,0,7,0,11,12,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8332 : Forces 15 137 12 [1,3,10,0,9,0,5,0,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step17342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17343⟩, True.intro⟩, step17344⟩, True.intro⟩, step17345⟩, True.intro⟩, step17346⟩, True.intro⟩, step17347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8333 : Forces 15 137 12 [1,3,10,0,9,0,5,0,7,0,0,11,6,2] [] Required := by
  refine priced 10000 [(345,p 0x7592d492a520e44731458a41852082902),(345,p 0x7572d49264a0e3c731458841842082102),(689,p 0x7572949264a0e3c731458841842082102),(1380,p 0x1754a52489083873182108),(689,p 0x5d529491084073182108)] ?_
  decide +kernel

theorem step3621 : Forces 15 137 11 [1,3,10,0,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8328⟩, True.intro⟩, step8329⟩, True.intro⟩, step8330⟩, True.intro⟩, step8331⟩, step8332⟩, step8333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3622 : Forces 15 137 11 [1,3,0,10,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0x1d75d31492e520e4c8314398834518828c2),(257,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3623 : Forces 15 137 11 [1,3,0,0,9,10,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(481,p 0x1d75d39492e5a0e29061282913c718838c2),(63,p 0x1d75d39492e5a0e290612828f2c518828c2),(272,p 0xebab96a493250710830b24318818c2),(356,p 0x75954a52499083891c318818c2),(20,p 0x1d65529491084091c318818c2)] ?_
  decide +kernel

theorem step3624 : Forces 15 137 11 [1,3,0,0,9,0,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(659,p 0x1d75d314916a40a51c992628f2c518828c2),(110,p 0x1d7592d4914a40a51c990628d2c518828c2),(110,p 0x1d7592d4914a40a51c890628d2c518828c2),(110,p 0xebac96a48a520890628d2c518828c2),(110,p 0x75954a52478c628b1c318818c2),(110,p 0x75754a52478c62891c318818c2),(110,p 0x1d5ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step8334 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17348 : Forces 15 137 13 [1,3,11,0,9,0,5,0,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step17349 : Forces 15 137 13 [1,3,11,12,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step17350 : Forces 15 137 13 [1,3,11,0,9,12,5,0,7,10,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step17351 : Forces 15 137 13 [1,3,11,0,9,0,5,12,7,10,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step17352 : Forces 15 137 13 [1,3,11,0,9,0,5,0,7,10,12,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step28669 : Forces 15 137 14 [1,3,11,0,9,0,5,0,7,10,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28670 : Forces 15 137 14 [1,3,11,13,9,0,5,0,7,10,0,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c99062873103186),(2,p 0x3a5ad42d692a4a0e4473143188),(2,p 0x16b59321071e318a)] ?_
  decide +kernel

theorem step28671 : Forces 15 137 14 [1,3,11,0,9,13,5,0,7,10,0,12,6,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step28672 : Forces 15 137 14 [1,3,11,0,9,0,5,13,7,10,0,12,6,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step28673 : Forces 15 137 14 [1,3,11,0,9,0,5,0,7,10,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step17353 : Forces 15 137 13 [1,3,11,0,9,0,5,0,7,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step28669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28670⟩, True.intro⟩, step28671⟩, True.intro⟩, step28672⟩, True.intro⟩, True.intro⟩, step28673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8335 : Forces 15 137 12 [1,3,11,0,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step17348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17349⟩, True.intro⟩, step17350⟩, True.intro⟩, step17351⟩, True.intro⟩, True.intro⟩, step17352⟩, step17353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8336 : Forces 15 137 12 [1,3,0,11,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8337 : Forces 15 137 12 [1,3,0,0,9,11,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8338 : Forces 15 137 12 [1,3,0,0,9,0,5,11,7,10,0,0,6,2] [] Required := by
  refine priced 10001 [(645,p 0x75d396a18b48b5a0992628f2c518828c2),(323,p 0x3ae9ab50b5a4990628d2c518828c2),(322,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step8339 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,10,11,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8340 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step3625 : Forces 15 137 11 [1,3,0,0,9,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8335⟩, step8336⟩, True.intro⟩, step8337⟩, True.intro⟩, step8338⟩, True.intro⟩, True.intro⟩, step8339⟩, step8340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8341 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17354 : Forces 15 137 13 [1,3,11,0,9,0,5,0,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17355 : Forces 15 137 13 [1,3,11,12,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17356 : Forces 15 137 13 [1,3,11,0,9,12,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 9999 [(448,p 0x74e62ce9ca4972d0714830941478e41862083102),(45,p 0x74e62cc96a497290712830941478a41852082902),(628,p 0x3a73165cb524992838841858841842082102),(135,p 0x1d318b2e52924c941c2108)] ?_
  decide +kernel

theorem step17357 : Forces 15 137 13 [1,3,11,0,9,0,5,12,7,0,10,0,6,2] [] Required := by
  refine priced 10000 [(165,p 0x74e62ce9ca48b5205a8e4c931478c41852082902),(579,p 0x74e62cc96a48b520528e4c831468a41852082902),(413,p 0x3a73165cb524529044731458a41842082102),(496,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step17358 : Forces 15 137 13 [1,3,11,0,9,0,5,0,7,12,10,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17359 : Forces 15 137 13 [1,3,11,0,9,0,5,0,7,0,10,12,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8342 : Forces 15 137 12 [1,3,11,0,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step17354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17355⟩, True.intro⟩, step17356⟩, True.intro⟩, step17357⟩, True.intro⟩, step17358⟩, True.intro⟩, step17359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8343 : Forces 15 137 12 [1,3,0,11,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step8344 : Forces 15 137 12 [1,3,0,0,9,11,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0xe9cc59d39492e5a0e29061282913c718838c2),(128,p 0xe9cc59d39492e5a0e290612828f3c618830c2),(384,p 0x74e62cb96a493250710830b24318818c2),(257,p 0x3a73165ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step8345 : Forces 15 137 12 [1,3,0,0,9,0,5,11,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(712,p 0xe9cc59d314916a40a51c992628f2c518828c2),(135,p 0xe9cc5992d4914a40a51c992628f2c518828c2),(102,p 0x74e62cc96a48a520890628d2c518828c2),(204,p 0x3a73165ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step8346 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,11,10,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8347 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,0,10,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3a62925ca41c990628f34518828c2),(715,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3626 : Forces 15 137 11 [1,3,0,0,9,0,5,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step8341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8342⟩, step8343⟩, True.intro⟩, step8344⟩, True.intro⟩, step8345⟩, True.intro⟩, step8346⟩, True.intro⟩, step8347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8348 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8349 : Forces 15 137 12 [1,3,11,0,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 9998 [(588,p 0x75d31492a520e4c831478a41852082902),(588,p 0x7572949264a0e3c731458841842082102),(1177,p 0x1754a52489083873182108)] ?_
  decide +kernel

theorem step8350 : Forces 15 137 12 [1,3,0,11,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 28 [(1,p 0x75d31492e520e4c9314398834518828c2),(1,p 0x75d31492a520e4c831439882c518828c2),(1,p 0x7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step8351 : Forces 15 137 12 [1,3,0,0,9,11,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step8352 : Forces 15 137 12 [1,3,0,0,9,0,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step8353 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8354 : Forces 15 137 12 [1,3,0,0,9,0,5,0,7,0,11,10,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3a62925ca41c990628f34518828c2),(715,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3627 : Forces 15 137 11 [1,3,0,0,9,0,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8349⟩, step8350⟩, True.intro⟩, step8351⟩, True.intro⟩, step8352⟩, True.intro⟩, step8353⟩, step8354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1884 : Forces 15 137 10 [1,3,0,0,9,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3621⟩, step3622⟩, True.intro⟩, step3623⟩, True.intro⟩, step3624⟩, True.intro⟩, step3625⟩, step3626⟩, step3627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3628 : Forces 15 137 11 [1,3,0,0,0,9,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step3629 : Forces 15 137 11 [1,3,10,0,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step3630 : Forces 15 137 11 [1,3,0,10,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(179,p 0x1d75d39492e5a0e29062641483c718838c2),(178,p 0x1d75d31492a520e25061e39482c518828c2),(357,p 0x1d7592d492a520e25061e39482c418820c2),(536,p 0x1d7572d492a4a0e21061e314824418820c2),(357,p 0xc6305294)] ?_
  decide +kernel

theorem step3631 : Forces 15 137 11 [1,3,0,0,10,9,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(481,p 0x1d75d39492e5a0e29061282913c718838c2),(63,p 0x1d75d39492e5a0e290612828f2c518828c2),(272,p 0xebab96a493250710830b24318818c2),(356,p 0x75954a52499083891c318818c2),(20,p 0x1d65529491084091c318818c2)] ?_
  decide +kernel

theorem step3632 : Forces 15 137 11 [1,3,0,0,0,9,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(208,p 0x1d75d394918a40b51c528c4cf2c518828c2),(417,p 0xebac96a48a520528e4cf2c518828c2),(208,p 0xebab96a48a520528e3cd24418820c2),(209,p 0x75d5cb52452903cd24418820c2),(208,p 0x75d5cb524529034b24418820c2),(208,p 0x3abaa52922c91c318818c2)] ?_
  decide +kernel

theorem step8355 : Forces 15 137 12 [1,3,0,0,0,9,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step8356 : Forces 15 137 12 [1,3,11,0,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step17360 : Forces 15 137 13 [1,3,0,11,0,9,5,0,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17361 : Forces 15 137 13 [1,3,12,11,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x75d396a1cb4972d071483131ca40e51872883942),(972,p 0xeba5ad42d692a4a0e21061e3148),(139,p 0x3a5ad64c841c314a),(139,p 0xe96b588420294a)] ?_
  decide +kernel

theorem step17362 : Forces 15 137 13 [1,3,0,11,12,9,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10000 [(286,p 0x75d396a1cb497290714830941442083c718838c2),(571,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step17363 : Forces 15 137 13 [1,3,0,11,0,9,5,12,7,10,0,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step17364 : Forces 15 137 13 [1,3,0,11,0,9,5,0,7,10,12,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x74e62c731439892e5a0e29062239483c618830c2),(80,p 0x74e62c731439892e5a0e290622394824418820c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28674 : Forces 15 137 14 [1,3,0,11,0,9,5,0,7,10,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28675 : Forces 15 137 14 [1,3,13,11,0,9,5,0,7,10,0,12,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step28676 : Forces 15 137 14 [1,3,0,11,13,9,5,0,7,10,0,12,6,2] [] Required := by
  refine priced 10002 [(323,p 0x1d396a1cb4972d0714830941442083c718838c2),(752,p 0x74c5a85ad254941c4a0c24418820c2),(215,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step28677 : Forces 15 137 14 [1,3,0,11,0,9,5,13,7,10,0,12,6,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step28678 : Forces 15 137 14 [1,3,0,11,0,9,5,0,7,10,13,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17365 : Forces 15 137 13 [1,3,0,11,0,9,5,0,7,10,0,12,6,2] [] Required := by
  refine splitGap ?_ step28674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28675⟩, True.intro⟩, step28676⟩, True.intro⟩, True.intro⟩, step28677⟩, True.intro⟩, True.intro⟩, step28678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8357 : Forces 15 137 12 [1,3,0,11,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step17360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17361⟩, True.intro⟩, step17362⟩, True.intro⟩, True.intro⟩, step17363⟩, True.intro⟩, True.intro⟩, step17364⟩, step17365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8358 : Forces 15 137 12 [1,3,0,0,11,9,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8359 : Forces 15 137 12 [1,3,0,0,0,9,5,11,7,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step8360 : Forces 15 137 12 [1,3,0,0,0,9,5,0,7,10,11,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0xe9cc58e628731264b41c5a0c5513c718838c2),(741,p 0x74e62c63144c941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step8361 : Forces 15 137 12 [1,3,0,0,0,9,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step3633 : Forces 15 137 11 [1,3,0,0,0,9,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8356⟩, step8357⟩, step8358⟩, True.intro⟩, True.intro⟩, step8359⟩, True.intro⟩, True.intro⟩, step8360⟩, step8361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3634 : Forces 15 137 11 [1,3,0,0,0,9,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 10003 [(184,p 0x1d398b3a72925cb41c520c4d13c718838c2),(102,p 0x1d398b3a72925cb41c520c4cf3c618830c2),(205,p 0x1d398b3a72925cb41c520c4cf34518828c2),(61,p 0x1d398b2e5a924c941c4a0c3cb24418820c2),(552,p 0x1d398b2e5a924c941c420c3cb24418820c2),(62,p 0x1d398b2e52924c941c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step8362 : Forces 15 137 12 [1,3,0,0,0,9,5,0,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step8363 : Forces 15 137 12 [1,3,11,0,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step17366 : Forces 15 137 13 [1,3,0,11,0,9,5,0,7,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17367 : Forces 15 137 13 [1,3,12,11,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17368 : Forces 15 137 13 [1,3,0,11,12,9,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 87 [(3,p 0x3ae9ca4992d0714830a4144a083c718838c2),(2,p 0x3ae9ca495290714830941442083c718838c2),(2,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step17369 : Forces 15 137 13 [1,3,0,11,0,9,5,12,7,0,0,10,6,2] [] Required := by
  refine priced 7 [(1,p 0x1d64b524529029471e39482c418820c2)] ?_
  decide +kernel

theorem step28679 : Forces 15 137 14 [1,3,0,11,0,9,5,0,7,12,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28680 : Forces 15 137 14 [1,3,13,11,0,9,5,0,7,12,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28681 : Forces 15 137 14 [1,3,0,11,13,9,5,0,7,12,0,10,6,2] [] Required := by
  refine priced 10002 [(323,p 0x1d396a1cb4972d0714830941442083c718838c2),(752,p 0x74c5a85ad254941c4a0c24418820c2),(215,p 0xb5ac42101c318818c2)] ?_
  decide +kernel

theorem step28682 : Forces 15 137 14 [1,3,0,11,0,9,5,13,7,12,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step28683 : Forces 15 137 14 [1,3,0,11,0,9,5,0,7,12,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17370 : Forces 15 137 13 [1,3,0,11,0,9,5,0,7,12,0,10,6,2] [] Required := by
  refine splitGap ?_ step28679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28680⟩, True.intro⟩, step28681⟩, True.intro⟩, True.intro⟩, step28682⟩, True.intro⟩, True.intro⟩, step28683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17371 : Forces 15 137 13 [1,3,0,11,0,9,5,0,7,0,12,10,6,2] [] Required := by
  refine priced 25 [(1,p 0x1d31492a520e25061e39482c418820c2),(1,p 0x192d492a4a0e21061e314824418820c2),(1,p 0x172d492a4a0e21061e314824418820c2),(1,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8364 : Forces 15 137 12 [1,3,0,11,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step17366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17367⟩, True.intro⟩, step17368⟩, True.intro⟩, True.intro⟩, step17369⟩, True.intro⟩, step17370⟩, step17371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17372 : Forces 15 137 13 [1,3,0,0,11,9,5,0,7,0,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step17373 : Forces 15 137 13 [1,3,12,0,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17374 : Forces 15 137 13 [1,3,0,12,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 87 [(3,p 0x3ae9ca4992d0714830a4144a083c718838c2),(2,p 0x3ae9ca495290714830941442083c718838c2),(2,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step17375 : Forces 15 137 13 [1,3,0,0,11,9,5,12,7,0,0,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xeba62922d4814a38f34518828c2),(2,p 0x7572d4914a40d24418820c2),(2,p 0x2ea94a4891c318818c2)] ?_
  decide +kernel

theorem step17376 : Forces 15 137 13 [1,3,0,0,11,9,5,0,7,12,0,10,6,2] [] Required := by
  refine priced 9998 [(559,p 0x3a72d439692e520e290612828f3c618830c2),(140,p 0x3a72d439692a520e250610828f2c518828c2),(280,p 0xc96b513250710830b1c318818c2),(210,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step17377 : Forces 15 137 13 [1,3,0,0,11,9,5,0,7,0,12,10,6,2] [] Required := by
  refine priced 10000 [(145,p 0x1d39492e5a0e29061282912c518828c2),(1304,p 0xc96a493250710830d24418820c2),(290,p 0xb94a493250710830b1c318818c2)] ?_
  decide +kernel

theorem step8365 : Forces 15 137 12 [1,3,0,0,11,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step17372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17373⟩, step17374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17375⟩, True.intro⟩, step17376⟩, step17377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8366 : Forces 15 137 12 [1,3,0,0,0,9,5,11,7,0,0,10,6,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step8367 : Forces 15 137 12 [1,3,0,0,0,9,5,0,7,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8368 : Forces 15 137 12 [1,3,0,0,0,9,5,0,7,0,11,10,6,2] [] Required := by
  refine priced 9999 [(488,p 0x3a629254941c4a0c44f2c418820c2),(975,p 0x325a924c941c4a0c3cd24418820c2),(244,p 0x5ca52442103491c318818c2),(732,p 0x294a)] ?_
  decide +kernel

theorem step3635 : Forces 15 137 11 [1,3,0,0,0,9,5,0,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8363⟩, step8364⟩, step8365⟩, True.intro⟩, True.intro⟩, step8366⟩, True.intro⟩, step8367⟩, step8368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1885 : Forces 15 137 10 [1,3,0,0,0,9,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3629⟩, step3630⟩, step3631⟩, True.intro⟩, True.intro⟩, step3632⟩, True.intro⟩, step3633⟩, step3634⟩, step3635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1886 : Forces 15 137 10 [1,3,0,0,0,0,5,9,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x3aeba5a922d4814a39344f2c518828c2),(357,p 0x3aeb25a92294814a39344d2c418820c2),(358,p 0x3ab94a50f2c91c318818c2)] ?_
  decide +kernel

end Pure15L137
