import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3612 : Forces 15 137 11 [1,3,9,0,0,0,5,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step3613 : Forces 15 137 11 [1,3,9,10,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(204,p 0x1d75d35492e5a0e55320a40e51872883942),(612,p 0x1d7572d492a4a0e3cf14a40a51852882942),(1021,p 0x3acae52924c941c7962948)] ?_
  decide +kernel

theorem step8313 : Forces 15 137 12 [1,3,9,0,10,0,5,0,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step8314 : Forces 15 137 12 [1,3,9,11,10,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step8315 : Forces 15 137 12 [1,3,9,0,10,11,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xebae98a495290712830941478e41872083902),(6,p 0x195ca5284210)] ?_
  decide +kernel

theorem step8316 : Forces 15 137 12 [1,3,9,0,10,0,5,11,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(615,p 0xebad98a48b520528e4c931468a41852082902),(462,p 0xebac96a48a520528e4c831468a41852082902),(154,p 0x3abaa52923c63142108),(154,p 0x3abaa52923463142108),(307,p 0x325ad6)] ?_
  decide +kernel

theorem step35269 : Forces 15 137 15 [1,3,9,0,10,0,5,0,7,11,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step35270 : Forces 15 137 15 [1,3,9,14,10,0,5,0,7,11,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step35271 : Forces 15 137 15 [1,3,9,0,10,14,5,0,7,11,0,0,6,2] [] Required := by
  refine priced 9997 [(571,p 0x75d396a1cb4972d0714830941478e41872083902),(858,p 0x3a5ad64c841c2108),(571,p 0x325ad6)] ?_
  decide +kernel

theorem step35272 : Forces 15 137 15 [1,3,9,0,10,0,5,14,7,11,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d74b5a85ad244731458a41842082102),(1428,p 0xc96b5873182108)] ?_
  decide +kernel

theorem step38482 : Forces 15 137 16 [1,3,9,0,10,0,5,0,7,11,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step38483 : Forces 15 137 16 [1,3,9,15,10,0,5,0,7,11,14,0,6,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step38484 : Forces 15 137 16 [1,3,9,0,10,15,5,0,7,11,14,0,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step40386 : Forces 15 137 17 [1,3,9,0,10,0,5,15,7,11,14,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step40387 : Forces 15 137 17 [1,3,9,16,10,0,5,15,7,11,14,0,6,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step42051 : Forces 15 137 18 [1,3,9,0,10,16,5,15,7,11,14,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42052 : Forces 15 137 18 [1,3,9,17,10,16,5,15,7,11,14,0,6,2] [] Required := by
  refine collision 2 6 6 11 52 ?_
  decide +kernel

theorem step42053 : Forces 15 137 18 [1,3,9,0,10,16,5,15,7,11,14,17,6,2] [] Required := by
  refine collision 9 11 11 14 25 ?_
  decide +kernel

theorem step40388 : Forces 15 137 17 [1,3,9,0,10,16,5,15,7,11,14,0,6,2] [] Required := by
  refine splitGap ?_ step42051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40389 : Forces 15 137 17 [1,3,9,0,10,0,5,15,7,11,14,16,6,2] [] Required := by
  refine collision 7 9 11 13 22 ?_
  decide +kernel

theorem step38485 : Forces 15 137 16 [1,3,9,0,10,0,5,15,7,11,14,0,6,2] [] Required := by
  refine splitGap ?_ step40386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40387⟩, True.intro⟩, step40388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40390 : Forces 15 137 17 [1,3,9,0,10,0,5,0,7,11,14,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40391 : Forces 15 137 17 [1,3,9,16,10,0,5,0,7,11,14,15,6,2] [] Required := by
  refine collision 2 5 10 13 35 ?_
  decide +kernel

theorem step40392 : Forces 15 137 17 [1,3,9,0,10,16,5,0,7,11,14,15,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step40393 : Forces 15 137 17 [1,3,9,0,10,0,5,16,7,11,14,15,6,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38486 : Forces 15 137 16 [1,3,9,0,10,0,5,0,7,11,14,15,6,2] [] Required := by
  refine splitGap ?_ step40390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40391⟩, True.intro⟩, step40392⟩, True.intro⟩, step40393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35273 : Forces 15 137 15 [1,3,9,0,10,0,5,0,7,11,14,0,6,2] [] Required := by
  refine splitGap ?_ step38482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38483⟩, True.intro⟩, step38484⟩, True.intro⟩, step38485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38487 : Forces 15 137 16 [1,3,9,0,10,0,5,0,7,11,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step38488 : Forces 15 137 16 [1,3,9,15,10,0,5,0,7,11,0,14,6,2] [] Required := by
  refine priced 6 [(1,p 0x3a5ad42d692a4a0e4473143188)] ?_
  decide +kernel

theorem step38489 : Forces 15 137 16 [1,3,9,0,10,15,5,0,7,11,0,14,6,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step38490 : Forces 15 137 16 [1,3,9,0,10,0,5,15,7,11,0,14,6,2] [] Required := by
  refine collision 7 9 11 14 22 ?_
  decide +kernel

theorem step40394 : Forces 15 137 17 [1,3,9,0,10,0,5,0,7,11,15,14,6,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40395 : Forces 15 137 17 [1,3,9,16,10,0,5,0,7,11,15,14,6,2] [] Required := by
  refine collision 2 5 10 13 35 ?_
  decide +kernel

theorem step40396 : Forces 15 137 17 [1,3,9,0,10,16,5,0,7,11,15,14,6,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step40397 : Forces 15 137 17 [1,3,9,0,10,0,5,16,7,11,15,14,6,2] [] Required := by
  refine priced 9999 [(833,p 0x44731458a41852082902),(2500,p 0x73182108),(834,p 0x63182108)] ?_
  decide +kernel

theorem step38491 : Forces 15 137 16 [1,3,9,0,10,0,5,0,7,11,15,14,6,2] [] Required := by
  refine splitGap ?_ step40394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40395⟩, True.intro⟩, step40396⟩, True.intro⟩, step40397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35274 : Forces 15 137 15 [1,3,9,0,10,0,5,0,7,11,0,14,6,2] [] Required := by
  refine splitGap ?_ step38487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38488⟩, True.intro⟩, step38489⟩, True.intro⟩, step38490⟩, True.intro⟩, True.intro⟩, step38491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28666 : Forces 15 137 14 [1,3,9,0,10,0,5,0,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step35269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35270⟩, True.intro⟩, step35271⟩, True.intro⟩, step35272⟩, True.intro⟩, True.intro⟩, step35273⟩, step35274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17333 : Forces 15 137 13 [1,3,9,0,10,0,5,0,7,11,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28666
  decide +kernel

theorem step8317 : Forces 15 137 12 [1,3,9,0,10,0,5,0,7,11,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17333
  decide +kernel

theorem step35275 : Forces 15 137 15 [1,3,9,0,10,0,5,0,7,0,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step35276 : Forces 15 137 15 [1,3,9,14,10,0,5,0,7,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step38492 : Forces 15 137 16 [1,3,9,0,10,14,5,0,7,0,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step38493 : Forces 15 137 16 [1,3,9,15,10,14,5,0,7,0,11,0,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step38494 : Forces 15 137 16 [1,3,9,0,10,14,5,15,7,0,11,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52058a41842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step40398 : Forces 15 137 17 [1,3,9,0,10,14,5,0,7,15,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step40399 : Forces 15 137 17 [1,3,9,16,10,14,5,0,7,15,11,0,6,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step42054 : Forces 15 137 18 [1,3,9,0,10,14,5,16,7,15,11,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42055 : Forces 15 137 18 [1,3,9,17,10,14,5,16,7,15,11,0,6,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step42056 : Forces 15 137 18 [1,3,9,0,10,14,5,16,7,15,11,17,6,2] [] Required := by
  refine collision 7 9 11 13 23 ?_
  decide +kernel

theorem step40400 : Forces 15 137 17 [1,3,9,0,10,14,5,16,7,15,11,0,6,2] [] Required := by
  refine splitGap ?_ step42054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40401 : Forces 15 137 17 [1,3,9,0,10,14,5,0,7,15,11,16,6,2] [] Required := by
  refine collision 4 6 11 14 24 ?_
  decide +kernel

theorem step38495 : Forces 15 137 16 [1,3,9,0,10,14,5,0,7,15,11,0,6,2] [] Required := by
  refine splitGap ?_ step40398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38496 : Forces 15 137 16 [1,3,9,0,10,14,5,0,7,0,11,15,6,2] [] Required := by
  refine priced 5 [(1,p 0x5cb524992838841858841842082102),(1,p 0x5294)] ?_
  decide +kernel

theorem step35277 : Forces 15 137 15 [1,3,9,0,10,14,5,0,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step38492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38494⟩, True.intro⟩, step38495⟩, True.intro⟩, step38496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35278 : Forces 15 137 15 [1,3,9,0,10,0,5,14,7,0,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x74e62cc96a48a520528e4c831458a41852082902),(1,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step38497 : Forces 15 137 16 [1,3,9,0,10,0,5,0,7,14,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step38498 : Forces 15 137 16 [1,3,9,15,10,0,5,0,7,14,11,0,6,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step38499 : Forces 15 137 16 [1,3,9,0,10,15,5,0,7,14,11,0,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step38500 : Forces 15 137 16 [1,3,9,0,10,0,5,15,7,14,11,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a731644731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step38501 : Forces 15 137 16 [1,3,9,0,10,0,5,0,7,14,11,15,6,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step35279 : Forces 15 137 15 [1,3,9,0,10,0,5,0,7,14,11,0,6,2] [] Required := by
  refine splitGap ?_ step38497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38498⟩, True.intro⟩, step38499⟩, True.intro⟩, step38500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35280 : Forces 15 137 15 [1,3,9,0,10,0,5,0,7,0,11,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step28667 : Forces 15 137 14 [1,3,9,0,10,0,5,0,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step35275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35276⟩, True.intro⟩, step35277⟩, True.intro⟩, step35278⟩, True.intro⟩, step35279⟩, True.intro⟩, step35280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17334 : Forces 15 137 13 [1,3,9,0,10,0,5,0,7,0,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28667
  decide +kernel

theorem step8318 : Forces 15 137 12 [1,3,9,0,10,0,5,0,7,0,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17334
  decide +kernel

theorem step8319 : Forces 15 137 12 [1,3,9,0,10,0,5,0,7,0,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x17294a1084063182108)] ?_
  decide +kernel

theorem step3614 : Forces 15 137 11 [1,3,9,0,10,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step8313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8314⟩, True.intro⟩, step8315⟩, True.intro⟩, step8316⟩, True.intro⟩, step8317⟩, step8318⟩, step8319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3615 : Forces 15 137 11 [1,3,9,0,0,10,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xcae52942108162108)] ?_
  decide +kernel

theorem step3616 : Forces 15 137 11 [1,3,9,0,0,0,5,10,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0x1d7572d4914a40a51c99e58a41852082902),(715,p 0x1d6d72d4914a40a51c89e58841842082102),(714,p 0x75754a52479a2108)] ?_
  decide +kernel

theorem step8320 : Forces 15 137 12 [1,3,9,0,0,0,5,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step8321 : Forces 15 137 12 [1,3,9,11,0,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad44c841c79a2948)] ?_
  decide +kernel

theorem step35281 : Forces 15 137 15 [1,3,9,0,11,0,5,0,7,10,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step35282 : Forces 15 137 15 [1,3,9,14,11,0,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step35283 : Forces 15 137 15 [1,3,9,0,11,14,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step35284 : Forces 15 137 15 [1,3,9,0,11,0,5,14,7,10,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d74b5a85ad244731458a41842082102),(1428,p 0xc96b5873182108)] ?_
  decide +kernel

theorem step38502 : Forces 15 137 16 [1,3,9,0,11,0,5,0,7,10,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62c731431892e520e4c831478c41852082902),(2,p 0x1d398b2a4a0e44731468841842082102),(2,p 0x398c26420e3c63142108)] ?_
  decide +kernel

theorem step38503 : Forces 15 137 16 [1,3,9,15,11,0,5,0,7,10,14,0,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step38504 : Forces 15 137 16 [1,3,9,0,11,15,5,0,7,10,14,0,6,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step38505 : Forces 15 137 16 [1,3,9,0,11,0,5,15,7,10,14,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3a731644731458a41842082102),(1666,p 0x318c)] ?_
  decide +kernel

theorem step40402 : Forces 15 137 17 [1,3,9,0,11,0,5,0,7,10,14,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40403 : Forces 15 137 17 [1,3,9,16,11,0,5,0,7,10,14,15,6,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step40404 : Forces 15 137 17 [1,3,9,0,11,16,5,0,7,10,14,15,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step40405 : Forces 15 137 17 [1,3,9,0,11,0,5,16,7,10,14,15,6,2] [] Required := by
  refine collision 7 9 11 14 23 ?_
  decide +kernel

theorem step38506 : Forces 15 137 16 [1,3,9,0,11,0,5,0,7,10,14,15,6,2] [] Required := by
  refine splitGap ?_ step40402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40403⟩, True.intro⟩, step40404⟩, True.intro⟩, step40405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35285 : Forces 15 137 15 [1,3,9,0,11,0,5,0,7,10,14,0,6,2] [] Required := by
  refine splitGap ?_ step38502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38503⟩, True.intro⟩, step38504⟩, True.intro⟩, step38505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38507 : Forces 15 137 16 [1,3,9,0,11,0,5,0,7,10,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c831478c41852082902),(2,p 0x3a5ad42d692a4a0e44731468841842082102),(2,p 0x2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step38508 : Forces 15 137 16 [1,3,9,15,11,0,5,0,7,10,0,14,6,2] [] Required := by
  refine priced 6 [(1,p 0x3a5ad42d692a4a0e4473143188)] ?_
  decide +kernel

theorem step38509 : Forces 15 137 16 [1,3,9,0,11,15,5,0,7,10,0,14,6,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step38510 : Forces 15 137 16 [1,3,9,0,11,0,5,15,7,10,0,14,6,2] [] Required := by
  refine collision 7 9 11 14 22 ?_
  decide +kernel

theorem step40406 : Forces 15 137 17 [1,3,9,0,11,0,5,0,7,10,15,14,6,2] [16] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step40407 : Forces 15 137 17 [1,3,9,16,11,0,5,0,7,10,15,14,6,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step40408 : Forces 15 137 17 [1,3,9,0,11,16,5,0,7,10,15,14,6,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step40409 : Forces 15 137 17 [1,3,9,0,11,0,5,16,7,10,15,14,6,2] [] Required := by
  refine priced 10002 [(645,p 0x4c831468a41852082902),(323,p 0x44831468a41852082902),(1290,p 0x73182108)] ?_
  decide +kernel

theorem step38511 : Forces 15 137 16 [1,3,9,0,11,0,5,0,7,10,15,14,6,2] [] Required := by
  refine splitGap ?_ step40406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40407⟩, True.intro⟩, step40408⟩, True.intro⟩, step40409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35286 : Forces 15 137 15 [1,3,9,0,11,0,5,0,7,10,0,14,6,2] [] Required := by
  refine splitGap ?_ step38507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38508⟩, True.intro⟩, step38509⟩, True.intro⟩, step38510⟩, True.intro⟩, True.intro⟩, step38511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28668 : Forces 15 137 14 [1,3,9,0,11,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step35281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35282⟩, True.intro⟩, step35283⟩, True.intro⟩, step35284⟩, True.intro⟩, True.intro⟩, step35285⟩, step35286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17335 : Forces 15 137 13 [1,3,9,0,11,0,5,0,7,10,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step28668
  decide +kernel

theorem step8322 : Forces 15 137 12 [1,3,9,0,11,0,5,0,7,10,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step17335
  decide +kernel

theorem step8323 : Forces 15 137 12 [1,3,9,0,0,11,5,0,7,10,0,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0xeba72d439692e5a0e29062678e41872083902),(145,p 0xeba62d42d692a520e25061e58841842082102),(290,p 0xeba62d42d69264a0e21061e58841842082102),(869,p 0xd96b5912107162108)] ?_
  decide +kernel

theorem step8324 : Forces 15 137 12 [1,3,9,0,0,0,5,11,7,10,0,0,6,2] [] Required := by
  refine priced 10002 [(84,p 0xeba72d4396916b40b59caa678e41872083902),(243,p 0xeba72d4396916b40b59caa678e41862083102),(48,p 0x75d396a18b48b5a09a278c41852082902),(48,p 0x3ae98b50b5a49a268a41852082902),(192,p 0x3ae98b50b5a48a258a41852082902),(391,p 0x3ae98b50b5a489e58a41842082102),(63,p 0x1d2d6b1e5922106),(288,p 0x74b5ac7962108),(127,p 0x192d6b1e294a)] ?_
  decide +kernel

theorem step8325 : Forces 15 137 12 [1,3,9,0,0,0,5,0,7,10,11,0,6,2] [] Required := by
  refine priced 9996 [(312,p 0xe9cc58e62873125cb41caa678e41862083102),(157,p 0xe9cc58e62873125cb41caa278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278c41852082902),(156,p 0xe9cc58e62873125cb41c9a278a41852082902),(156,p 0x3a63164c941c79a48841842082102),(157,p 0x318c)] ?_
  decide +kernel

theorem step8326 : Forces 15 137 12 [1,3,9,0,0,0,5,0,7,10,0,11,6,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step3617 : Forces 15 137 11 [1,3,9,0,0,0,5,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8321⟩, step8322⟩, step8323⟩, True.intro⟩, step8324⟩, True.intro⟩, True.intro⟩, step8325⟩, step8326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3618 : Forces 15 137 11 [1,3,9,0,0,0,5,0,7,0,10,0,6,2] [] Required := by
  refine priced 9999 [(367,p 0x1d398b3a72925cb41caa678e41862083102),(92,p 0x1d398b325a9254941c89e58a41842082102),(183,p 0x1d398b2e5a9254941c89e58a41842082102),(459,p 0x1d398b2e5a9254941c89e58841842082102),(92,p 0x1d398b2e5a924c941c89e58841842082102),(91,p 0x1d398b2e5a924c941c79e58841842082102)] ?_
  decide +kernel

theorem step3619 : Forces 15 137 11 [1,3,9,0,0,0,5,0,7,0,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084206962108)] ?_
  decide +kernel

theorem step1882 : Forces 15 137 10 [1,3,9,0,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3613⟩, step3614⟩, step3615⟩, True.intro⟩, step3616⟩, True.intro⟩, step3617⟩, step3618⟩, step3619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1883 : Forces 15 137 10 [1,3,0,9,0,0,5,0,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x3aeba5a9254a41c99e39482c518828c2),(312,p 0x3aeb65a9254a41c99e39482c518828c2),(313,p 0x3aeb65a9254a41c99e39482c418820c2),(312,p 0x3aeb25a9254a41c99e39482c418820c2)] ?_
  decide +kernel

end Pure15L137
