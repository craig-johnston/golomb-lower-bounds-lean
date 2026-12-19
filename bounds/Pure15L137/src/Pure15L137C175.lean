import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5802 : Forces 15 137 11 [1,3,0,0,8,0,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13305 : Forces 15 137 12 [1,3,10,0,8,0,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step13306 : Forces 15 137 12 [1,3,10,11,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step23904 : Forces 15 137 13 [1,3,10,0,8,11,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step23905 : Forces 15 137 13 [1,3,10,12,8,11,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step23906 : Forces 15 137 13 [1,3,10,0,8,11,9,12,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1d7592d4916a40a51c78c41852082902),(1429,p 0x75754a5242108),(714,p 0x65754a5242108)] ?_
  decide +kernel

theorem step23907 : Forces 15 137 13 [1,3,10,0,8,11,9,0,6,12,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step39611 : Forces 15 137 16 [1,3,10,0,8,11,9,0,6,0,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39612 : Forces 15 137 16 [1,3,10,15,8,11,9,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step41323 : Forces 15 137 17 [1,3,10,0,8,11,9,15,6,0,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41324 : Forces 15 137 17 [1,3,10,16,8,11,9,15,6,0,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step41325 : Forces 15 137 17 [1,3,10,0,8,11,9,15,6,16,12,0,5,2] [] Required := by
  refine collision 4 7 9 11 28 ?_
  decide +kernel

theorem step41326 : Forces 15 137 17 [1,3,10,0,8,11,9,15,6,0,12,16,5,2] [] Required := by
  refine collision 7 9 11 13 21 ?_
  decide +kernel

theorem step39613 : Forces 15 137 16 [1,3,10,0,8,11,9,15,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step41323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41325⟩, True.intro⟩, step41326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39614 : Forces 15 137 16 [1,3,10,0,8,11,9,0,6,15,12,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x3a7316398a1cc4972d0714830941478e41862083102),(715,p 0xc6304210)] ?_
  decide +kernel

theorem step39615 : Forces 15 137 16 [1,3,10,0,8,11,9,0,6,0,12,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step37086 : Forces 15 137 15 [1,3,10,0,8,11,9,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step39611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39613⟩, True.intro⟩, step39614⟩, True.intro⟩, step39615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32203 : Forces 15 137 14 [1,3,10,0,8,11,9,0,6,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37086
  decide +kernel

theorem step23908 : Forces 15 137 13 [1,3,10,0,8,11,9,0,6,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32203
  decide +kernel

theorem step23909 : Forces 15 137 13 [1,3,10,0,8,11,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13307 : Forces 15 137 12 [1,3,10,0,8,11,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step23904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23906⟩, True.intro⟩, step23907⟩, step23908⟩, step23909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13308 : Forces 15 137 12 [1,3,10,0,8,0,9,11,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebac96a48b520528e4c831468a41852082902),(526,p 0x3ab94a5063182108),(1053,p 0x195ca528318c)] ?_
  decide +kernel

theorem step23910 : Forces 15 137 13 [1,3,10,0,8,0,9,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step23911 : Forces 15 137 13 [1,3,10,12,8,0,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step23912 : Forces 15 137 13 [1,3,10,0,8,12,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step23913 : Forces 15 137 13 [1,3,10,0,8,0,9,12,6,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5863182108)] ?_
  decide +kernel

theorem step23914 : Forces 15 137 13 [1,3,10,0,8,0,9,0,6,11,12,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23915 : Forces 15 137 13 [1,3,10,0,8,0,9,0,6,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step13309 : Forces 15 137 12 [1,3,10,0,8,0,9,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step23910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23911⟩, True.intro⟩, step23912⟩, True.intro⟩, step23913⟩, True.intro⟩, True.intro⟩, step23914⟩, step23915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23916 : Forces 15 137 13 [1,3,10,0,8,0,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step23917 : Forces 15 137 13 [1,3,10,12,8,0,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39616 : Forces 15 137 16 [1,3,10,0,8,12,9,0,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39617 : Forces 15 137 16 [1,3,10,15,8,12,9,0,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step39618 : Forces 15 137 16 [1,3,10,0,8,12,9,15,6,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39619 : Forces 15 137 16 [1,3,10,0,8,12,9,0,6,15,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step39620 : Forces 15 137 16 [1,3,10,0,8,12,9,0,6,0,11,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37087 : Forces 15 137 15 [1,3,10,0,8,12,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39618⟩, True.intro⟩, step39619⟩, True.intro⟩, step39620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32204 : Forces 15 137 14 [1,3,10,0,8,12,9,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37087
  decide +kernel

theorem step23918 : Forces 15 137 13 [1,3,10,0,8,12,9,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32204
  decide +kernel

theorem step39621 : Forces 15 137 16 [1,3,10,0,8,0,9,12,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step39622 : Forces 15 137 16 [1,3,10,15,8,0,9,12,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step41327 : Forces 15 137 17 [1,3,10,0,8,15,9,12,6,0,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41328 : Forces 15 137 17 [1,3,10,16,8,15,9,12,6,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step41329 : Forces 15 137 17 [1,3,10,0,8,15,9,12,6,16,11,0,5,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step41330 : Forces 15 137 17 [1,3,10,0,8,15,9,12,6,0,11,16,5,2] [] Required := by
  refine collision 4 6 11 14 23 ?_
  decide +kernel

theorem step39623 : Forces 15 137 16 [1,3,10,0,8,15,9,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step41327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41329⟩, True.intro⟩, step41330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39624 : Forces 15 137 16 [1,3,10,0,8,0,9,12,6,15,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step39625 : Forces 15 137 16 [1,3,10,0,8,0,9,12,6,0,11,15,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x5cb524529044731458a41842082102),(1666,p 0xa528318c)] ?_
  decide +kernel

theorem step37088 : Forces 15 137 15 [1,3,10,0,8,0,9,12,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39622⟩, True.intro⟩, step39623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39624⟩, True.intro⟩, step39625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32205 : Forces 15 137 14 [1,3,10,0,8,0,9,12,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37088
  decide +kernel

theorem step23919 : Forces 15 137 13 [1,3,10,0,8,0,9,12,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32205
  decide +kernel

theorem step23920 : Forces 15 137 13 [1,3,10,0,8,0,9,0,6,12,11,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23921 : Forces 15 137 13 [1,3,10,0,8,0,9,0,6,0,11,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step13310 : Forces 15 137 12 [1,3,10,0,8,0,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23917⟩, True.intro⟩, step23918⟩, True.intro⟩, step23919⟩, True.intro⟩, step23920⟩, True.intro⟩, step23921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13311 : Forces 15 137 12 [1,3,10,0,8,0,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0x7572d49264a0e3c731458a41842082102),(666,p 0x7572949264a0e3c731458841842082102),(1000,p 0x5d5294926420e3c63142108),(1667,p 0x5d529491084063182108)] ?_
  decide +kernel

theorem step5803 : Forces 15 137 11 [1,3,10,0,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13306⟩, True.intro⟩, step13307⟩, True.intro⟩, step13308⟩, True.intro⟩, step13309⟩, step13310⟩, step13311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5804 : Forces 15 137 11 [1,3,0,10,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x1d75d31492a520e4c831439882c518828c2),(370,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13312 : Forces 15 137 12 [1,3,0,0,8,10,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step23922 : Forces 15 137 13 [1,3,11,0,8,10,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step23923 : Forces 15 137 13 [1,3,11,12,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step23924 : Forces 15 137 13 [1,3,11,0,8,10,9,12,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step23925 : Forces 15 137 13 [1,3,11,0,8,10,9,0,6,12,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step32206 : Forces 15 137 14 [1,3,11,0,8,10,9,0,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32207 : Forces 15 137 14 [1,3,11,13,8,10,9,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step32208 : Forces 15 137 14 [1,3,11,0,8,10,9,13,6,0,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32209 : Forces 15 137 14 [1,3,11,0,8,10,9,0,6,13,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32210 : Forces 15 137 14 [1,3,11,0,8,10,9,0,6,0,12,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step23926 : Forces 15 137 13 [1,3,11,0,8,10,9,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step32206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32208⟩, True.intro⟩, step32209⟩, True.intro⟩, step32210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23927 : Forces 15 137 13 [1,3,11,0,8,10,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13313 : Forces 15 137 12 [1,3,11,0,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step23922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23924⟩, True.intro⟩, step23925⟩, step23926⟩, step23927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13314 : Forces 15 137 12 [1,3,0,11,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step13315 : Forces 15 137 12 [1,3,0,0,8,10,9,11,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step13316 : Forces 15 137 12 [1,3,0,0,8,10,9,0,6,11,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step23928 : Forces 15 137 13 [1,3,0,0,8,10,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32211 : Forces 15 137 14 [1,3,12,0,8,10,9,0,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32212 : Forces 15 137 14 [1,3,12,13,8,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32213 : Forces 15 137 14 [1,3,12,0,8,10,9,13,6,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32214 : Forces 15 137 14 [1,3,12,0,8,10,9,0,6,13,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32215 : Forces 15 137 14 [1,3,12,0,8,10,9,0,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step23929 : Forces 15 137 13 [1,3,12,0,8,10,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32213⟩, True.intro⟩, step32214⟩, True.intro⟩, step32215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23930 : Forces 15 137 13 [1,3,0,12,8,10,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step23931 : Forces 15 137 13 [1,3,0,0,8,10,9,12,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step23932 : Forces 15 137 13 [1,3,0,0,8,10,9,0,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step23933 : Forces 15 137 13 [1,3,0,0,8,10,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13317 : Forces 15 137 12 [1,3,0,0,8,10,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23929⟩, step23930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23931⟩, True.intro⟩, step23932⟩, True.intro⟩, step23933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13318 : Forces 15 137 12 [1,3,0,0,8,10,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5805 : Forces 15 137 11 [1,3,0,0,8,10,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13313⟩, step13314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13315⟩, True.intro⟩, step13316⟩, step13317⟩, step13318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13319 : Forces 15 137 12 [1,3,0,0,8,0,9,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step13320 : Forces 15 137 12 [1,3,11,0,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebac96a48b520528e4c831468a41852082902),(526,p 0x3ab94a5063182108),(1053,p 0x195ca528318c)] ?_
  decide +kernel

theorem step13321 : Forces 15 137 12 [1,3,0,11,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step13322 : Forces 15 137 12 [1,3,0,0,8,11,9,10,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step13323 : Forces 15 137 12 [1,3,0,0,8,0,9,10,6,11,0,0,5,2] [] Required := by
  refine priced 10002 [(93,p 0xeba72d4396916b40b59ca92628f2c518828c2),(92,p 0xeba72d4316916b40b59ca92628f2c518828c2),(371,p 0x75d396a18b48b5a0990628f2c518828c2),(370,p 0x75d316a16b48b5a0990628d2c518828c2),(555,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23934 : Forces 15 137 13 [1,3,0,0,8,0,9,10,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step23935 : Forces 15 137 13 [1,3,12,0,8,0,9,10,6,0,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step23936 : Forces 15 137 13 [1,3,0,12,8,0,9,10,6,0,11,0,5,2] [] Required := by
  refine priced 10000 [(889,p 0x74e62ce96a48b520528e4c831439882c518828c2),(222,p 0x3a73165cb52452904c831439882c518828c2)] ?_
  decide +kernel

theorem step23937 : Forces 15 137 13 [1,3,0,0,8,12,9,10,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(211,p 0x3a731674c5245a902d4714a30f2c518828c2),(315,p 0x1d398b325a922d4814a38d2c518828c2),(737,p 0xe9cc5972d4914a40d24418820c2),(211,p 0xe9cc5972d4914a40b24318818c2)] ?_
  decide +kernel

theorem step23938 : Forces 15 137 13 [1,3,0,0,8,0,9,10,6,12,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step23939 : Forces 15 137 13 [1,3,0,0,8,0,9,10,6,0,11,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step13324 : Forces 15 137 12 [1,3,0,0,8,0,9,10,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23935⟩, step23936⟩, True.intro⟩, step23937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23938⟩, True.intro⟩, step23939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13325 : Forces 15 137 12 [1,3,0,0,8,0,9,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5806 : Forces 15 137 11 [1,3,0,0,8,0,9,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13320⟩, step13321⟩, True.intro⟩, step13322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13323⟩, step13324⟩, step13325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13326 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23940 : Forces 15 137 13 [1,3,11,0,8,0,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step23941 : Forces 15 137 13 [1,3,11,12,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step23942 : Forces 15 137 13 [1,3,11,0,8,12,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step23943 : Forces 15 137 13 [1,3,11,0,8,0,9,12,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(426,p 0x75d396a1cb48b5a05ace54931478c41862083102),(425,p 0x3ae98b50b5a45ad04c831468a41852082902),(638,p 0xe96b5863182108)] ?_
  decide +kernel

theorem step23944 : Forces 15 137 13 [1,3,11,0,8,0,9,0,6,10,12,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23945 : Forces 15 137 13 [1,3,11,0,8,0,9,0,6,10,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step13327 : Forces 15 137 12 [1,3,11,0,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step23940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23941⟩, True.intro⟩, step23942⟩, True.intro⟩, step23943⟩, True.intro⟩, True.intro⟩, step23944⟩, step23945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13328 : Forces 15 137 12 [1,3,0,11,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(190,p 0xeba72d439692e520e549314418834618830c2),(381,p 0xeba72d431692e520e4c831439882c518828c2),(381,p 0xeba62d42d692a520e4c731439882c518828c2),(96,p 0xeba62d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13329 : Forces 15 137 12 [1,3,0,0,8,11,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13330 : Forces 15 137 12 [1,3,0,0,8,0,9,11,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(93,p 0xeba72d4396916b40b59ca92628f2c518828c2),(92,p 0xeba72d4316916b40b59ca92628f2c518828c2),(371,p 0x75d396a18b48b5a0990628f2c518828c2),(370,p 0x75d316a16b48b5a0990628d2c518828c2),(555,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13331 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,10,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13332 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5807 : Forces 15 137 11 [1,3,0,0,8,0,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13327⟩, step13328⟩, True.intro⟩, step13329⟩, True.intro⟩, step13330⟩, True.intro⟩, True.intro⟩, step13331⟩, step13332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13333 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23946 : Forces 15 137 13 [1,3,11,0,8,0,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step23947 : Forces 15 137 13 [1,3,11,12,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step32216 : Forces 15 137 14 [1,3,11,0,8,12,9,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32217 : Forces 15 137 14 [1,3,11,13,8,12,9,0,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step41331 : Forces 15 137 17 [1,3,11,0,8,12,9,13,6,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41332 : Forces 15 137 17 [1,3,11,16,8,12,9,13,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e),(2,p 0x3a73165cb5245290),(2,p 0x398c2a5292)] ?_
  decide +kernel

theorem step41333 : Forces 15 137 17 [1,3,11,0,8,12,9,13,6,16,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step41334 : Forces 15 137 17 [1,3,11,0,8,12,9,13,6,0,10,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39626 : Forces 15 137 16 [1,3,11,0,8,12,9,13,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41333⟩, True.intro⟩, step41334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37089 : Forces 15 137 15 [1,3,11,0,8,12,9,13,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39626
  decide +kernel

theorem step32218 : Forces 15 137 14 [1,3,11,0,8,12,9,13,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37089
  decide +kernel

theorem step32219 : Forces 15 137 14 [1,3,11,0,8,12,9,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step32220 : Forces 15 137 14 [1,3,11,0,8,12,9,0,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step23948 : Forces 15 137 13 [1,3,11,0,8,12,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32218⟩, True.intro⟩, step32219⟩, True.intro⟩, step32220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32221 : Forces 15 137 14 [1,3,11,0,8,0,9,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32222 : Forces 15 137 14 [1,3,11,13,8,0,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step32223 : Forces 15 137 14 [1,3,11,0,8,13,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32224 : Forces 15 137 14 [1,3,11,0,8,0,9,12,6,13,10,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step32225 : Forces 15 137 14 [1,3,11,0,8,0,9,12,6,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step23949 : Forces 15 137 13 [1,3,11,0,8,0,9,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32222⟩, True.intro⟩, step32223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32224⟩, True.intro⟩, step32225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23950 : Forces 15 137 13 [1,3,11,0,8,0,9,0,6,12,10,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23951 : Forces 15 137 13 [1,3,11,0,8,0,9,0,6,0,10,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13334 : Forces 15 137 12 [1,3,11,0,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23947⟩, True.intro⟩, step23948⟩, True.intro⟩, step23949⟩, True.intro⟩, step23950⟩, True.intro⟩, step23951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13335 : Forces 15 137 12 [1,3,0,11,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 147 [(10,p 0xe9cc59d31492e520e4c831439882c518828c2),(4,p 0xe9cc5992d492a4a0e4c831439882c518828c2),(1,p 0xe9cc5992d49264a0e44731439882c518828c2),(2,p 0xe9cc5972d49264a0e447314398824418820c2)] ?_
  decide +kernel

theorem step23952 : Forces 15 137 13 [1,3,0,0,8,11,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32226 : Forces 15 137 14 [1,3,12,0,8,11,9,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32227 : Forces 15 137 14 [1,3,12,13,8,11,9,0,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step32228 : Forces 15 137 14 [1,3,12,0,8,11,9,13,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32229 : Forces 15 137 14 [1,3,12,0,8,11,9,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32230 : Forces 15 137 14 [1,3,12,0,8,11,9,0,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step23953 : Forces 15 137 13 [1,3,12,0,8,11,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32228⟩, True.intro⟩, step32229⟩, True.intro⟩, step32230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23954 : Forces 15 137 13 [1,3,0,12,8,11,9,0,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step32231 : Forces 15 137 14 [1,3,0,0,8,11,9,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step37090 : Forces 15 137 15 [1,3,13,0,8,11,9,12,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37091 : Forces 15 137 15 [1,3,13,14,8,11,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step37092 : Forces 15 137 15 [1,3,13,0,8,11,9,12,6,14,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step37093 : Forces 15 137 15 [1,3,13,0,8,11,9,12,6,0,10,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step32232 : Forces 15 137 14 [1,3,13,0,8,11,9,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step37090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37092⟩, True.intro⟩, step37093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32233 : Forces 15 137 14 [1,3,0,13,8,11,9,12,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32234 : Forces 15 137 14 [1,3,0,0,8,11,9,12,6,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32235 : Forces 15 137 14 [1,3,0,0,8,11,9,12,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step23955 : Forces 15 137 13 [1,3,0,0,8,11,9,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32232⟩, step32233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32234⟩, True.intro⟩, step32235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23956 : Forces 15 137 13 [1,3,0,0,8,11,9,0,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step23957 : Forces 15 137 13 [1,3,0,0,8,11,9,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13336 : Forces 15 137 12 [1,3,0,0,8,11,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23953⟩, step23954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23955⟩, True.intro⟩, step23956⟩, True.intro⟩, step23957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23958 : Forces 15 137 13 [1,3,0,0,8,0,9,11,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step32236 : Forces 15 137 14 [1,3,12,0,8,0,9,11,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32237 : Forces 15 137 14 [1,3,12,13,8,0,9,11,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step37094 : Forces 15 137 15 [1,3,12,0,8,13,9,11,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37095 : Forces 15 137 15 [1,3,12,14,8,13,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step37096 : Forces 15 137 15 [1,3,12,0,8,13,9,11,6,14,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step37097 : Forces 15 137 15 [1,3,12,0,8,13,9,11,6,0,10,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step32238 : Forces 15 137 14 [1,3,12,0,8,13,9,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step37094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37096⟩, True.intro⟩, step37097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32239 : Forces 15 137 14 [1,3,12,0,8,0,9,11,6,13,10,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step32240 : Forces 15 137 14 [1,3,12,0,8,0,9,11,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step23959 : Forces 15 137 13 [1,3,12,0,8,0,9,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32237⟩, True.intro⟩, step32238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32239⟩, True.intro⟩, step32240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23960 : Forces 15 137 13 [1,3,0,12,8,0,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step23961 : Forces 15 137 13 [1,3,0,0,8,12,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step23962 : Forces 15 137 13 [1,3,0,0,8,0,9,11,6,12,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step23963 : Forces 15 137 13 [1,3,0,0,8,0,9,11,6,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13337 : Forces 15 137 12 [1,3,0,0,8,0,9,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23959⟩, step23960⟩, True.intro⟩, step23961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23962⟩, True.intro⟩, step23963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13338 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,11,10,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13339 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,0,10,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5808 : Forces 15 137 11 [1,3,0,0,8,0,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13334⟩, step13335⟩, True.intro⟩, step13336⟩, True.intro⟩, step13337⟩, True.intro⟩, step13338⟩, True.intro⟩, step13339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13340 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13341 : Forces 15 137 12 [1,3,11,0,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23964 : Forces 15 137 13 [1,3,0,11,8,0,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23965 : Forces 15 137 13 [1,3,12,11,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23966 : Forces 15 137 13 [1,3,0,11,8,12,9,0,6,0,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step32241 : Forces 15 137 14 [1,3,0,11,8,0,9,12,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step32242 : Forces 15 137 14 [1,3,13,11,8,0,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32243 : Forces 15 137 14 [1,3,0,11,8,13,9,12,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32244 : Forces 15 137 14 [1,3,0,11,8,0,9,12,6,13,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step37098 : Forces 15 137 15 [1,3,0,11,8,0,9,12,6,0,13,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe98a48b520528e4c8314398834518828c2),(2,p 0x5cb5245290447314318824418820c2),(2,p 0x1529491e318a1c318818c2)] ?_
  decide +kernel

theorem step37099 : Forces 15 137 15 [1,3,14,11,8,0,9,12,6,0,13,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37100 : Forces 15 137 15 [1,3,0,11,8,14,9,12,6,0,13,10,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step37101 : Forces 15 137 15 [1,3,0,11,8,0,9,12,6,14,13,10,5,2] [] Required := by
  refine collision 6 9 9 11 27 ?_
  decide +kernel

theorem step32245 : Forces 15 137 14 [1,3,0,11,8,0,9,12,6,0,13,10,5,2] [] Required := by
  refine splitGap ?_ step37098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37099⟩, True.intro⟩, True.intro⟩, step37100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23967 : Forces 15 137 13 [1,3,0,11,8,0,9,12,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step32241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32242⟩, True.intro⟩, True.intro⟩, step32243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32244⟩, step32245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32246 : Forces 15 137 14 [1,3,0,11,8,0,9,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32247 : Forces 15 137 14 [1,3,13,11,8,0,9,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32248 : Forces 15 137 14 [1,3,0,11,8,13,9,0,6,12,0,10,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32249 : Forces 15 137 14 [1,3,0,11,8,0,9,13,6,12,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step32250 : Forces 15 137 14 [1,3,0,11,8,0,9,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step23968 : Forces 15 137 13 [1,3,0,11,8,0,9,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32247⟩, True.intro⟩, True.intro⟩, step32248⟩, True.intro⟩, step32249⟩, True.intro⟩, True.intro⟩, step32250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23969 : Forces 15 137 13 [1,3,0,11,8,0,9,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d31492a520e4c831439882c518828c2),(278,p 0x192d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13342 : Forces 15 137 12 [1,3,0,11,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23965⟩, True.intro⟩, True.intro⟩, step23966⟩, True.intro⟩, step23967⟩, True.intro⟩, step23968⟩, step23969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23970 : Forces 15 137 13 [1,3,0,0,8,11,9,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step23971 : Forces 15 137 13 [1,3,12,0,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23972 : Forces 15 137 13 [1,3,0,12,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step23973 : Forces 15 137 13 [1,3,0,0,8,11,9,12,6,0,0,10,5,2] [] Required := by
  refine priced 10002 [(513,p 0x1d74e5245a90294714a31134618830c2),(256,p 0x3ab94a48b1c318818c2),(1026,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step23974 : Forces 15 137 13 [1,3,0,0,8,11,9,0,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step23975 : Forces 15 137 13 [1,3,0,0,8,11,9,0,6,0,12,10,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d39492e520e250612828f34618830c2),(238,p 0x5cb524992838d24418820c2),(953,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step13343 : Forces 15 137 12 [1,3,0,0,8,11,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23971⟩, step23972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23973⟩, True.intro⟩, step23974⟩, step23975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13344 : Forces 15 137 12 [1,3,0,0,8,0,9,11,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13345 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13346 : Forces 15 137 12 [1,3,0,0,8,0,9,0,6,0,11,10,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5809 : Forces 15 137 11 [1,3,0,0,8,0,9,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13341⟩, step13342⟩, True.intro⟩, step13343⟩, True.intro⟩, step13344⟩, True.intro⟩, step13345⟩, step13346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2512 : Forces 15 137 10 [1,3,0,0,8,0,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5803⟩, step5804⟩, True.intro⟩, step5805⟩, True.intro⟩, step5806⟩, True.intro⟩, step5807⟩, step5808⟩, step5809⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
