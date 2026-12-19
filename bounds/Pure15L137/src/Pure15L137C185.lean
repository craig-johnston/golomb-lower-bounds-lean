import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5922 : Forces 15 137 11 [1,3,0,0,9,0,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13641 : Forces 15 137 12 [1,3,10,0,9,0,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step13642 : Forces 15 137 12 [1,3,10,11,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step24382 : Forces 15 137 13 [1,3,10,0,9,11,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step24383 : Forces 15 137 13 [1,3,10,12,9,11,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524b948389418420a),(2,p 0x3aeae5a9254941c420c),(2,p 0x1d5d5294926420e)] ?_
  decide +kernel

theorem step24384 : Forces 15 137 13 [1,3,10,0,9,11,8,12,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24385 : Forces 15 137 13 [1,3,10,0,9,11,8,0,6,12,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39744 : Forces 15 137 16 [1,3,10,0,9,11,8,0,6,0,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39745 : Forces 15 137 16 [1,3,10,15,9,11,8,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step41401 : Forces 15 137 17 [1,3,10,0,9,11,8,15,6,0,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41402 : Forces 15 137 17 [1,3,10,16,9,11,8,15,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step41403 : Forces 15 137 17 [1,3,10,0,9,11,8,15,6,16,12,0,5,2] [] Required := by
  refine collision 4 7 9 11 28 ?_
  decide +kernel

theorem step41404 : Forces 15 137 17 [1,3,10,0,9,11,8,15,6,0,12,16,5,2] [] Required := by
  refine collision 6 8 11 14 23 ?_
  decide +kernel

theorem step39746 : Forces 15 137 16 [1,3,10,0,9,11,8,15,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step41401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41403⟩, True.intro⟩, step41404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41405 : Forces 15 137 17 [1,3,10,0,9,11,8,0,6,15,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c497290712830841478c41852082902),(2,p 0x74e62ca92838841868841842082102),(2,p 0x73184c841c2108)] ?_
  decide +kernel

theorem step41406 : Forces 15 137 17 [1,3,10,16,9,11,8,0,6,15,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c624b948389418420a),(2,p 0x3a731654941c420c),(2,p 0x398c26420e)] ?_
  decide +kernel

theorem step41407 : Forces 15 137 17 [1,3,10,0,9,11,8,16,6,15,12,0,5,2] [] Required := by
  refine priced 9996 [(714,p 0x1d398b1cc50e62478e41862083102),(715,p 0x6318)] ?_
  decide +kernel

theorem step41408 : Forces 15 137 17 [1,3,10,0,9,11,8,0,6,15,12,16,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step39747 : Forces 15 137 16 [1,3,10,0,9,11,8,0,6,15,12,0,5,2] [] Required := by
  refine splitGap ?_ step41405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39748 : Forces 15 137 16 [1,3,10,0,9,11,8,0,6,0,12,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37178 : Forces 15 137 15 [1,3,10,0,9,11,8,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step39744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39746⟩, True.intro⟩, step39747⟩, True.intro⟩, step39748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32520 : Forces 15 137 14 [1,3,10,0,9,11,8,0,6,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37178
  decide +kernel

theorem step24386 : Forces 15 137 13 [1,3,10,0,9,11,8,0,6,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32520
  decide +kernel

theorem step24387 : Forces 15 137 13 [1,3,10,0,9,11,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13643 : Forces 15 137 12 [1,3,10,0,9,11,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24384⟩, True.intro⟩, step24385⟩, step24386⟩, step24387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13644 : Forces 15 137 12 [1,3,10,0,9,0,8,11,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebac96a48b520528e4c831468a41852082902),(526,p 0x3ab94a5063182108),(1053,p 0x195ca528318c)] ?_
  decide +kernel

theorem step24388 : Forces 15 137 13 [1,3,10,0,9,0,8,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step24389 : Forces 15 137 13 [1,3,10,12,9,0,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step24390 : Forces 15 137 13 [1,3,10,0,9,12,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 10004 [(222,p 0x75d396a1cb4972d0714830941478e41872083902),(445,p 0x75d396a1cb4972d0714830941478c41862083102),(666,p 0xe96b5894202108)] ?_
  decide +kernel

theorem step24391 : Forces 15 137 13 [1,3,10,0,9,0,8,12,6,11,0,0,5,2] [] Required := by
  refine priced 10002 [(426,p 0x75d396a1cb48b5a05ace54931478c41862083102),(425,p 0x3ae98b50b5a45ad04c831468a41852082902),(638,p 0xe96b5863182108)] ?_
  decide +kernel

theorem step24392 : Forces 15 137 13 [1,3,10,0,9,0,8,0,6,11,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24393 : Forces 15 137 13 [1,3,10,0,9,0,8,0,6,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step13645 : Forces 15 137 12 [1,3,10,0,9,0,8,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step24388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24389⟩, True.intro⟩, step24390⟩, True.intro⟩, step24391⟩, True.intro⟩, True.intro⟩, step24392⟩, step24393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24394 : Forces 15 137 13 [1,3,10,0,9,0,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24395 : Forces 15 137 13 [1,3,10,12,9,0,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step39749 : Forces 15 137 16 [1,3,10,0,9,12,8,0,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39750 : Forces 15 137 16 [1,3,10,15,9,12,8,0,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step39751 : Forces 15 137 16 [1,3,10,0,9,12,8,15,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39752 : Forces 15 137 16 [1,3,10,0,9,12,8,0,6,15,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39753 : Forces 15 137 16 [1,3,10,0,9,12,8,0,6,0,11,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step37179 : Forces 15 137 15 [1,3,10,0,9,12,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39751⟩, True.intro⟩, step39752⟩, True.intro⟩, step39753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32521 : Forces 15 137 14 [1,3,10,0,9,12,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37179
  decide +kernel

theorem step24396 : Forces 15 137 13 [1,3,10,0,9,12,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32521
  decide +kernel

theorem step24397 : Forces 15 137 13 [1,3,10,0,9,0,8,12,6,0,11,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62cc96a48b520528e4c831468a41852082902),(1053,p 0x3a73165cb524529044731458841842082102),(526,p 0xa528318c)] ?_
  decide +kernel

theorem step24398 : Forces 15 137 13 [1,3,10,0,9,0,8,0,6,12,11,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24399 : Forces 15 137 13 [1,3,10,0,9,0,8,0,6,0,11,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13646 : Forces 15 137 12 [1,3,10,0,9,0,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24395⟩, True.intro⟩, step24396⟩, True.intro⟩, step24397⟩, True.intro⟩, step24398⟩, True.intro⟩, step24399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13647 : Forces 15 137 12 [1,3,10,0,9,0,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(417,p 0x7592d492a4a0e44731468a41852082902),(833,p 0x7572d49264a0e3c731458841842082102),(1042,p 0x5d5294926420e3c63142108),(1041,p 0x5d529491084063182108)] ?_
  decide +kernel

theorem step5923 : Forces 15 137 11 [1,3,10,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13642⟩, True.intro⟩, step13643⟩, True.intro⟩, step13644⟩, True.intro⟩, step13645⟩, step13646⟩, step13647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5924 : Forces 15 137 11 [1,3,0,10,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x1d75d31492a520e4c831439882c518828c2),(370,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13648 : Forces 15 137 12 [1,3,0,0,9,10,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24400 : Forces 15 137 13 [1,3,11,0,9,10,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step24401 : Forces 15 137 13 [1,3,11,12,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step24402 : Forces 15 137 13 [1,3,11,0,9,10,8,12,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24403 : Forces 15 137 13 [1,3,11,0,9,10,8,0,6,12,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step32522 : Forces 15 137 14 [1,3,11,0,9,10,8,0,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32523 : Forces 15 137 14 [1,3,11,13,9,10,8,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step32524 : Forces 15 137 14 [1,3,11,0,9,10,8,13,6,0,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32525 : Forces 15 137 14 [1,3,11,0,9,10,8,0,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32526 : Forces 15 137 14 [1,3,11,0,9,10,8,0,6,0,12,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step24404 : Forces 15 137 13 [1,3,11,0,9,10,8,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step32522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32524⟩, True.intro⟩, step32525⟩, True.intro⟩, step32526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24405 : Forces 15 137 13 [1,3,11,0,9,10,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13649 : Forces 15 137 12 [1,3,11,0,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24402⟩, True.intro⟩, step24403⟩, step24404⟩, step24405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13650 : Forces 15 137 12 [1,3,0,11,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(667,p 0xebae9ca4972d071483094144a083c718838c2),(666,p 0x325ad6)] ?_
  decide +kernel

theorem step13651 : Forces 15 137 12 [1,3,0,0,9,10,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step13652 : Forces 15 137 12 [1,3,0,0,9,10,8,0,6,11,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step24406 : Forces 15 137 13 [1,3,0,0,9,10,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32527 : Forces 15 137 14 [1,3,12,0,9,10,8,0,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32528 : Forces 15 137 14 [1,3,12,13,9,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32529 : Forces 15 137 14 [1,3,12,0,9,10,8,13,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32530 : Forces 15 137 14 [1,3,12,0,9,10,8,0,6,13,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32531 : Forces 15 137 14 [1,3,12,0,9,10,8,0,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step24407 : Forces 15 137 13 [1,3,12,0,9,10,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32529⟩, True.intro⟩, step32530⟩, True.intro⟩, step32531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24408 : Forces 15 137 13 [1,3,0,12,9,10,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24409 : Forces 15 137 13 [1,3,0,0,9,10,8,12,6,0,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step24410 : Forces 15 137 13 [1,3,0,0,9,10,8,0,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step24411 : Forces 15 137 13 [1,3,0,0,9,10,8,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13653 : Forces 15 137 12 [1,3,0,0,9,10,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24407⟩, step24408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24409⟩, True.intro⟩, step24410⟩, True.intro⟩, step24411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13654 : Forces 15 137 12 [1,3,0,0,9,10,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step5925 : Forces 15 137 11 [1,3,0,0,9,10,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13649⟩, step13650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13651⟩, True.intro⟩, step13652⟩, step13653⟩, step13654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13655 : Forces 15 137 12 [1,3,0,0,9,0,8,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step13656 : Forces 15 137 12 [1,3,11,0,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(1053,p 0xebac96a48b520528e4c831468a41852082902),(526,p 0x3ab94a5063182108),(1053,p 0x195ca528318c)] ?_
  decide +kernel

theorem step13657 : Forces 15 137 12 [1,3,0,11,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13658 : Forces 15 137 12 [1,3,0,0,9,11,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step13659 : Forces 15 137 12 [1,3,0,0,9,0,8,10,6,11,0,0,5,2] [] Required := by
  refine priced 10002 [(93,p 0xeba72d4396916b40b59ca92628f2c518828c2),(92,p 0xeba72d4316916b40b59ca92628f2c518828c2),(371,p 0x75d396a18b48b5a0990628f2c518828c2),(370,p 0x75d316a16b48b5a0990628d2c518828c2),(555,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13660 : Forces 15 137 12 [1,3,0,0,9,0,8,10,6,0,11,0,5,2] [] Required := by
  refine priced 10000 [(444,p 0xe9cc59d314916a40a51c992628f2c518828c2),(223,p 0xe9cc5992d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step13661 : Forces 15 137 12 [1,3,0,0,9,0,8,10,6,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step5926 : Forces 15 137 11 [1,3,0,0,9,0,8,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13656⟩, step13657⟩, True.intro⟩, step13658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13659⟩, step13660⟩, step13661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13662 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24412 : Forces 15 137 13 [1,3,11,0,9,0,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step24413 : Forces 15 137 13 [1,3,11,12,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step24414 : Forces 15 137 13 [1,3,11,0,9,12,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10004 [(222,p 0x75d396a1cb4972d0714830941478e41872083902),(445,p 0x75d396a1cb4972d0714830941478c41862083102),(666,p 0xe96b5894202108)] ?_
  decide +kernel

theorem step24415 : Forces 15 137 13 [1,3,11,0,9,0,8,12,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(426,p 0x75d396a1cb48b5a05ace54931478c41862083102),(425,p 0x3ae98b50b5a45ad04c831468a41852082902),(638,p 0xe96b5863182108)] ?_
  decide +kernel

theorem step24416 : Forces 15 137 13 [1,3,11,0,9,0,8,0,6,10,12,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24417 : Forces 15 137 13 [1,3,11,0,9,0,8,0,6,10,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step13663 : Forces 15 137 12 [1,3,11,0,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24413⟩, True.intro⟩, step24414⟩, True.intro⟩, step24415⟩, True.intro⟩, True.intro⟩, step24416⟩, step24417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13664 : Forces 15 137 12 [1,3,0,11,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xeba72d439692e5a0e549314418834618830c2),(151,p 0xeba72d431692e520e4c831439882c518828c2),(303,p 0xeba72d431692a520e4c831439882c518828c2),(455,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step13665 : Forces 15 137 12 [1,3,0,0,9,11,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13666 : Forces 15 137 12 [1,3,0,0,9,0,8,11,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(93,p 0xeba72d4396916b40b59ca92628f2c518828c2),(92,p 0xeba72d4316916b40b59ca92628f2c518828c2),(371,p 0x75d396a18b48b5a0990628f2c518828c2),(370,p 0x75d316a16b48b5a0990628d2c518828c2),(555,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13667 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,10,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13668 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5927 : Forces 15 137 11 [1,3,0,0,9,0,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13663⟩, step13664⟩, True.intro⟩, step13665⟩, True.intro⟩, step13666⟩, True.intro⟩, True.intro⟩, step13667⟩, step13668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13669 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24418 : Forces 15 137 13 [1,3,11,0,9,0,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step24419 : Forces 15 137 13 [1,3,11,12,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step32532 : Forces 15 137 14 [1,3,11,0,9,12,8,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32533 : Forces 15 137 14 [1,3,11,13,9,12,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32534 : Forces 15 137 14 [1,3,11,0,9,12,8,13,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32535 : Forces 15 137 14 [1,3,11,0,9,12,8,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step32536 : Forces 15 137 14 [1,3,11,0,9,12,8,0,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step24420 : Forces 15 137 13 [1,3,11,0,9,12,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32534⟩, True.intro⟩, step32535⟩, True.intro⟩, step32536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32537 : Forces 15 137 14 [1,3,11,0,9,0,8,12,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step32538 : Forces 15 137 14 [1,3,11,13,9,0,8,12,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step41409 : Forces 15 137 17 [1,3,11,0,9,13,8,12,6,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41410 : Forces 15 137 17 [1,3,11,16,9,13,8,12,6,0,10,0,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step41411 : Forces 15 137 17 [1,3,11,0,9,13,8,12,6,16,10,0,5,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step41412 : Forces 15 137 17 [1,3,11,0,9,13,8,12,6,0,10,16,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step39754 : Forces 15 137 16 [1,3,11,0,9,13,8,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step41409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41411⟩, True.intro⟩, step41412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37180 : Forces 15 137 15 [1,3,11,0,9,13,8,12,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39754
  decide +kernel

theorem step32539 : Forces 15 137 14 [1,3,11,0,9,13,8,12,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37180
  decide +kernel

theorem step32540 : Forces 15 137 14 [1,3,11,0,9,0,8,12,6,13,10,0,5,2] [] Required := by
  refine priced 61 [(1,p 0xe9cc58e6286b1254931478c41852082902),(1,p 0xe9cc58e628631254931478c41852082902),(1,p 0xe9cc58e628631254931478a41852082902),(2,p 0xe9cc58e62863124c831478a41852082902),(1,p 0xe9cc58e62863124c831468a41852082902)] ?_
  decide +kernel

theorem step32541 : Forces 15 137 14 [1,3,11,0,9,0,8,12,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step24421 : Forces 15 137 13 [1,3,11,0,9,0,8,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32538⟩, True.intro⟩, step32539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32540⟩, True.intro⟩, step32541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24422 : Forces 15 137 13 [1,3,11,0,9,0,8,0,6,12,10,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step24423 : Forces 15 137 13 [1,3,11,0,9,0,8,0,6,0,10,12,5,2] [] Required := by
  refine priced 11 [(2,p 0x172d49264a0e3c731458841842082102),(1,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step13670 : Forces 15 137 12 [1,3,11,0,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24419⟩, True.intro⟩, step24420⟩, True.intro⟩, step24421⟩, True.intro⟩, step24422⟩, True.intro⟩, step24423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13671 : Forces 15 137 12 [1,3,0,11,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0xe9cc59d31492e520e4c9314398834518828c2),(232,p 0xe9cc59d31492e520e4c931439882c518828c2),(233,p 0xe9cc59d31492e520e4c831439882c518828c2),(232,p 0xe9cc5992d492a4a0e4c731439882c518828c2),(233,p 0xe9cc5972d49264a0e3c7314318824418820c2)] ?_
  decide +kernel

theorem step24424 : Forces 15 137 13 [1,3,0,0,9,11,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32542 : Forces 15 137 14 [1,3,12,0,9,11,8,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32543 : Forces 15 137 14 [1,3,12,13,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step32544 : Forces 15 137 14 [1,3,12,0,9,11,8,13,6,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32545 : Forces 15 137 14 [1,3,12,0,9,11,8,0,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step32546 : Forces 15 137 14 [1,3,12,0,9,11,8,0,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24425 : Forces 15 137 13 [1,3,12,0,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32544⟩, True.intro⟩, step32545⟩, True.intro⟩, step32546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24426 : Forces 15 137 13 [1,3,0,12,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24427 : Forces 15 137 13 [1,3,0,0,9,11,8,12,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24428 : Forces 15 137 13 [1,3,0,0,9,11,8,0,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step24429 : Forces 15 137 13 [1,3,0,0,9,11,8,0,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13672 : Forces 15 137 12 [1,3,0,0,9,11,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24425⟩, step24426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24427⟩, True.intro⟩, step24428⟩, True.intro⟩, step24429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24430 : Forces 15 137 13 [1,3,0,0,9,0,8,11,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step24431 : Forces 15 137 13 [1,3,12,0,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(112,p 0x74e62ce9ca48b5205a8e4c931468a41852082902),(562,p 0x74e62cc96a48b520528e4c931468a41852082902),(787,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step24432 : Forces 15 137 13 [1,3,0,12,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x74e62ce98a48b520528e4c931439882c518828c2),(159,p 0x3a731664b52452904c831439882c518828c2),(238,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step24433 : Forces 15 137 13 [1,3,0,0,9,12,8,11,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24434 : Forces 15 137 13 [1,3,0,0,9,0,8,11,6,12,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step24435 : Forces 15 137 13 [1,3,0,0,9,0,8,11,6,0,10,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step13673 : Forces 15 137 12 [1,3,0,0,9,0,8,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24431⟩, step24432⟩, True.intro⟩, step24433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24434⟩, True.intro⟩, step24435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13674 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,11,10,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step13675 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,0,10,11,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5928 : Forces 15 137 11 [1,3,0,0,9,0,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13670⟩, step13671⟩, True.intro⟩, step13672⟩, True.intro⟩, step13673⟩, True.intro⟩, step13674⟩, True.intro⟩, step13675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13676 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13677 : Forces 15 137 12 [1,3,11,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step24436 : Forces 15 137 13 [1,3,0,11,9,0,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24437 : Forces 15 137 13 [1,3,12,11,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step24438 : Forces 15 137 13 [1,3,0,11,9,12,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step24439 : Forces 15 137 13 [1,3,0,11,9,0,8,12,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step32547 : Forces 15 137 14 [1,3,0,11,9,0,8,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32548 : Forces 15 137 14 [1,3,13,11,9,0,8,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32549 : Forces 15 137 14 [1,3,0,11,9,13,8,0,6,12,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step37181 : Forces 15 137 15 [1,3,0,11,9,0,8,13,6,12,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad04c8314398834518828c2),(2,p 0x74b5a85ad2447314318824418820c2),(2,p 0x2d6b1e318a1c318818c2)] ?_
  decide +kernel

theorem step37182 : Forces 15 137 15 [1,3,14,11,9,0,8,13,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37183 : Forces 15 137 15 [1,3,0,11,9,14,8,13,6,12,0,10,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step37184 : Forces 15 137 15 [1,3,0,11,9,0,8,13,6,12,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step32550 : Forces 15 137 14 [1,3,0,11,9,0,8,13,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step37181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37182⟩, True.intro⟩, True.intro⟩, step37183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32551 : Forces 15 137 14 [1,3,0,11,9,0,8,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24440 : Forces 15 137 13 [1,3,0,11,9,0,8,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32548⟩, True.intro⟩, True.intro⟩, step32549⟩, True.intro⟩, step32550⟩, True.intro⟩, True.intro⟩, step32551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24441 : Forces 15 137 13 [1,3,0,11,9,0,8,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d31492a520e4c831439882c518828c2),(278,p 0x192d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13678 : Forces 15 137 12 [1,3,0,11,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24437⟩, True.intro⟩, True.intro⟩, step24438⟩, True.intro⟩, step24439⟩, True.intro⟩, step24440⟩, step24441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24442 : Forces 15 137 13 [1,3,0,0,9,11,8,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24443 : Forces 15 137 13 [1,3,12,0,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step24444 : Forces 15 137 13 [1,3,0,12,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24445 : Forces 15 137 13 [1,3,0,0,9,11,8,12,6,0,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24446 : Forces 15 137 13 [1,3,0,0,9,11,8,0,6,12,0,10,5,2] [] Required := by
  refine priced 9998 [(288,p 0x3a72d439692e520e290612828f34618830c2),(144,p 0x3a72d439692e520e250612828f34618830c2),(287,p 0x3a72d439692e520e250612828f34518828c2),(576,p 0xb5ac990838b1c318818c2),(72,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step24447 : Forces 15 137 13 [1,3,0,0,9,11,8,0,6,0,12,10,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d39492e520e250612828f34618830c2),(238,p 0x5cb524992838d24418820c2),(953,p 0x5ca524992838b1c318818c2)] ?_
  decide +kernel

theorem step13679 : Forces 15 137 12 [1,3,0,0,9,11,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step24442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24443⟩, step24444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24445⟩, True.intro⟩, step24446⟩, step24447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13680 : Forces 15 137 12 [1,3,0,0,9,0,8,11,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13681 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13682 : Forces 15 137 12 [1,3,0,0,9,0,8,0,6,0,11,10,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3a6a925ca41c992628f2c518828c2),(527,p 0x2e5a924c941c78e628d24418820c2),(526,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step5929 : Forces 15 137 11 [1,3,0,0,9,0,8,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13677⟩, step13678⟩, True.intro⟩, step13679⟩, True.intro⟩, step13680⟩, True.intro⟩, step13681⟩, step13682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2529 : Forces 15 137 10 [1,3,0,0,9,0,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5923⟩, step5924⟩, True.intro⟩, step5925⟩, True.intro⟩, step5926⟩, True.intro⟩, step5927⟩, step5928⟩, step5929⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
