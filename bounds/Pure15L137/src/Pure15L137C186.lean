import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5930 : Forces 15 137 11 [1,3,0,0,0,9,8,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step13683 : Forces 15 137 12 [1,3,10,0,0,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e25062278c41852082902),(2,p 0x1d7572d492a4a0e21061e68841842082102),(2,p 0xeaea94a49321071a2108)] ?_
  decide +kernel

theorem step13684 : Forces 15 137 12 [1,3,10,11,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step24448 : Forces 15 137 13 [1,3,10,0,11,9,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step24449 : Forces 15 137 13 [1,3,10,12,11,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524b948389418420a),(2,p 0x3aeae5a9254941c420c),(2,p 0x1d5d5294926420e)] ?_
  decide +kernel

theorem step24450 : Forces 15 137 13 [1,3,10,0,11,9,8,12,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24451 : Forces 15 137 13 [1,3,10,0,11,9,8,0,6,12,0,0,5,2] [] Required := by
  refine priced 10004 [(222,p 0x75d396a1cb4972d0714830941478e41872083902),(445,p 0x75d396a1cb4972d0714830941478c41862083102),(666,p 0xe96b5894202108)] ?_
  decide +kernel

theorem step39755 : Forces 15 137 16 [1,3,10,0,11,9,8,0,6,0,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39756 : Forces 15 137 16 [1,3,10,15,11,9,8,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step39757 : Forces 15 137 16 [1,3,10,0,11,9,8,15,6,0,12,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d398b3a72922d4816a38a51888e41872083902),(151,p 0x74e62cb96a48a52068a41842082102),(1212,p 0x731854a5242108)] ?_
  decide +kernel

theorem step39758 : Forces 15 137 16 [1,3,10,0,11,9,8,0,6,15,12,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x3a7316398a1cc4972d0714830941478e41862083102),(715,p 0xc6304210)] ?_
  decide +kernel

theorem step39759 : Forces 15 137 16 [1,3,10,0,11,9,8,0,6,0,12,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37185 : Forces 15 137 15 [1,3,10,0,11,9,8,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step39755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39757⟩, True.intro⟩, step39758⟩, True.intro⟩, step39759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32552 : Forces 15 137 14 [1,3,10,0,11,9,8,0,6,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37185
  decide +kernel

theorem step24452 : Forces 15 137 13 [1,3,10,0,11,9,8,0,6,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32552
  decide +kernel

theorem step24453 : Forces 15 137 13 [1,3,10,0,11,9,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13685 : Forces 15 137 12 [1,3,10,0,11,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24450⟩, True.intro⟩, step24451⟩, step24452⟩, step24453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13686 : Forces 15 137 12 [1,3,10,0,0,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13687 : Forces 15 137 12 [1,3,10,0,0,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step24454 : Forces 15 137 13 [1,3,10,0,0,9,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24455 : Forces 15 137 13 [1,3,10,12,0,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step39760 : Forces 15 137 16 [1,3,10,0,12,9,8,0,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39761 : Forces 15 137 16 [1,3,10,15,12,9,8,0,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step39762 : Forces 15 137 16 [1,3,10,0,12,9,8,15,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39763 : Forces 15 137 16 [1,3,10,0,12,9,8,0,6,15,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39764 : Forces 15 137 16 [1,3,10,0,12,9,8,0,6,0,11,15,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x5cb524992838841858841842082102),(1666,p 0xa94a4884202108)] ?_
  decide +kernel

theorem step37186 : Forces 15 137 15 [1,3,10,0,12,9,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39762⟩, True.intro⟩, step39763⟩, True.intro⟩, step39764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32553 : Forces 15 137 14 [1,3,10,0,12,9,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37186
  decide +kernel

theorem step24456 : Forces 15 137 13 [1,3,10,0,12,9,8,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32553
  decide +kernel

theorem step24457 : Forces 15 137 13 [1,3,10,0,0,9,8,12,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24458 : Forces 15 137 13 [1,3,10,0,0,9,8,0,6,12,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182108162108)] ?_
  decide +kernel

theorem step24459 : Forces 15 137 13 [1,3,10,0,0,9,8,0,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13688 : Forces 15 137 12 [1,3,10,0,0,9,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24455⟩, step24456⟩, True.intro⟩, True.intro⟩, step24457⟩, True.intro⟩, step24458⟩, True.intro⟩, step24459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13689 : Forces 15 137 12 [1,3,10,0,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d492a4a0e21061e68841842082102),(476,p 0x2ea94a49321071a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step5931 : Forces 15 137 11 [1,3,10,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13684⟩, step13685⟩, True.intro⟩, True.intro⟩, step13686⟩, True.intro⟩, step13687⟩, step13688⟩, step13689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13690 : Forces 15 137 12 [1,3,0,10,0,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step13691 : Forces 15 137 12 [1,3,11,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step13692 : Forces 15 137 12 [1,3,0,10,11,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(667,p 0xebae9ca4972d071483094144a083c718838c2),(666,p 0x325ad6)] ?_
  decide +kernel

theorem step13693 : Forces 15 137 12 [1,3,0,10,0,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13694 : Forces 15 137 12 [1,3,0,10,0,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step13695 : Forces 15 137 12 [1,3,0,10,0,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24460 : Forces 15 137 13 [1,3,0,10,0,9,8,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24461 : Forces 15 137 13 [1,3,12,10,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24462 : Forces 15 137 13 [1,3,0,10,12,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(185,p 0x3ae9ca4992d071483094144a083c718838c2),(185,p 0x3ae9ca497290714830941442083c718838c2),(186,p 0x3ae9ca4972907148309414420834618830c2),(370,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step24463 : Forces 15 137 13 [1,3,0,10,0,9,8,12,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24464 : Forces 15 137 13 [1,3,0,10,0,9,8,0,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step24465 : Forces 15 137 13 [1,3,0,10,0,9,8,0,6,0,12,11,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13696 : Forces 15 137 12 [1,3,0,10,0,9,8,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24461⟩, True.intro⟩, step24462⟩, True.intro⟩, True.intro⟩, step24463⟩, True.intro⟩, step24464⟩, step24465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5932 : Forces 15 137 11 [1,3,0,10,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13691⟩, True.intro⟩, step13692⟩, True.intro⟩, True.intro⟩, step13693⟩, True.intro⟩, step13694⟩, step13695⟩, step13696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13697 : Forces 15 137 12 [1,3,0,0,10,9,8,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24466 : Forces 15 137 13 [1,3,11,0,10,9,8,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step24467 : Forces 15 137 13 [1,3,11,12,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step24468 : Forces 15 137 13 [1,3,11,0,10,9,8,12,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1d7592d4916a40a51c78c41852082902),(1429,p 0x75754a5242108),(714,p 0x65754a5242108)] ?_
  decide +kernel

theorem step24469 : Forces 15 137 13 [1,3,11,0,10,9,8,0,6,12,0,0,5,2] [] Required := by
  refine priced 10004 [(222,p 0x75d396a1cb4972d0714830941478e41872083902),(445,p 0x75d396a1cb4972d0714830941478c41862083102),(666,p 0xe96b5894202108)] ?_
  decide +kernel

theorem step32554 : Forces 15 137 14 [1,3,11,0,10,9,8,0,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32555 : Forces 15 137 14 [1,3,11,13,10,9,8,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step32556 : Forces 15 137 14 [1,3,11,0,10,9,8,13,6,0,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32557 : Forces 15 137 14 [1,3,11,0,10,9,8,0,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32558 : Forces 15 137 14 [1,3,11,0,10,9,8,0,6,0,12,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step24470 : Forces 15 137 13 [1,3,11,0,10,9,8,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step32554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32556⟩, True.intro⟩, step32557⟩, True.intro⟩, step32558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24471 : Forces 15 137 13 [1,3,11,0,10,9,8,0,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13698 : Forces 15 137 12 [1,3,11,0,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24468⟩, True.intro⟩, step24469⟩, step24470⟩, step24471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13699 : Forces 15 137 12 [1,3,0,11,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine priced 10005 [(667,p 0xebae9ca4972d071483094144a083c718838c2),(666,p 0x325ad6)] ?_
  decide +kernel

theorem step13700 : Forces 15 137 12 [1,3,0,0,10,9,8,11,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13701 : Forces 15 137 12 [1,3,0,0,10,9,8,0,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step24472 : Forces 15 137 13 [1,3,0,0,10,9,8,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32559 : Forces 15 137 14 [1,3,12,0,10,9,8,0,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32560 : Forces 15 137 14 [1,3,12,13,10,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32561 : Forces 15 137 14 [1,3,12,0,10,9,8,13,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32562 : Forces 15 137 14 [1,3,12,0,10,9,8,0,6,13,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32563 : Forces 15 137 14 [1,3,12,0,10,9,8,0,6,0,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step24473 : Forces 15 137 13 [1,3,12,0,10,9,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32561⟩, True.intro⟩, step32562⟩, True.intro⟩, step32563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24474 : Forces 15 137 13 [1,3,0,12,10,9,8,0,6,0,11,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24475 : Forces 15 137 13 [1,3,0,0,10,9,8,12,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24476 : Forces 15 137 13 [1,3,0,0,10,9,8,0,6,12,11,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step24477 : Forces 15 137 13 [1,3,0,0,10,9,8,0,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13702 : Forces 15 137 12 [1,3,0,0,10,9,8,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24473⟩, step24474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24475⟩, True.intro⟩, step24476⟩, True.intro⟩, step24477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24478 : Forces 15 137 13 [1,3,0,0,10,9,8,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24479 : Forces 15 137 13 [1,3,12,0,10,9,8,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24480 : Forces 15 137 13 [1,3,0,12,10,9,8,0,6,0,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24481 : Forces 15 137 13 [1,3,0,0,10,9,8,12,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24482 : Forces 15 137 13 [1,3,0,0,10,9,8,0,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step32564 : Forces 15 137 14 [1,3,0,0,10,9,8,0,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d31492e520e250610828f34518828c2),(2,p 0xb96a495250710830d24418820c2),(2,p 0x54a52499083891c318818c2)] ?_
  decide +kernel

theorem step32565 : Forces 15 137 14 [1,3,13,0,10,9,8,0,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32566 : Forces 15 137 14 [1,3,0,13,10,9,8,0,6,0,12,11,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step32567 : Forces 15 137 14 [1,3,0,0,10,9,8,13,6,0,12,11,5,2] [] Required := by
  refine collision 5 8 10 14 30 ?_
  decide +kernel

theorem step32568 : Forces 15 137 14 [1,3,0,0,10,9,8,0,6,13,12,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step24483 : Forces 15 137 13 [1,3,0,0,10,9,8,0,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step32564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32565⟩, step32566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32567⟩, True.intro⟩, step32568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13703 : Forces 15 137 12 [1,3,0,0,10,9,8,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24479⟩, step24480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24481⟩, True.intro⟩, step24482⟩, step24483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5933 : Forces 15 137 11 [1,3,0,0,10,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13698⟩, step13699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13700⟩, True.intro⟩, step13701⟩, step13702⟩, step13703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5934 : Forces 15 137 11 [1,3,0,0,0,9,8,10,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x1d75d394918a40b51c528c55334618830c2),(882,p 0x75d5cb52452903cd24418820c2),(295,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step13704 : Forces 15 137 12 [1,3,0,0,0,9,8,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step13705 : Forces 15 137 12 [1,3,11,0,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step24484 : Forces 15 137 13 [1,3,0,11,0,9,8,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24485 : Forces 15 137 13 [1,3,12,11,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step24486 : Forces 15 137 13 [1,3,0,11,12,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24487 : Forces 15 137 13 [1,3,0,11,0,9,8,12,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step24488 : Forces 15 137 13 [1,3,0,11,0,9,8,0,6,10,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24489 : Forces 15 137 13 [1,3,0,11,0,9,8,0,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13706 : Forces 15 137 12 [1,3,0,11,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24485⟩, True.intro⟩, step24486⟩, True.intro⟩, True.intro⟩, step24487⟩, True.intro⟩, True.intro⟩, step24488⟩, step24489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13707 : Forces 15 137 12 [1,3,0,0,11,9,8,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13708 : Forces 15 137 12 [1,3,0,0,0,9,8,11,6,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13709 : Forces 15 137 12 [1,3,0,0,0,9,8,0,6,10,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step13710 : Forces 15 137 12 [1,3,0,0,0,9,8,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5935 : Forces 15 137 11 [1,3,0,0,0,9,8,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13705⟩, step13706⟩, step13707⟩, True.intro⟩, True.intro⟩, step13708⟩, True.intro⟩, True.intro⟩, step13709⟩, step13710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13711 : Forces 15 137 12 [1,3,0,0,0,9,8,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step24490 : Forces 15 137 13 [1,3,11,0,0,9,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24491 : Forces 15 137 13 [1,3,11,12,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step32569 : Forces 15 137 14 [1,3,11,0,12,9,8,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32570 : Forces 15 137 14 [1,3,11,13,12,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32571 : Forces 15 137 14 [1,3,11,0,12,9,8,13,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step32572 : Forces 15 137 14 [1,3,11,0,12,9,8,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step32573 : Forces 15 137 14 [1,3,11,0,12,9,8,0,6,0,10,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step24492 : Forces 15 137 13 [1,3,11,0,12,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32571⟩, True.intro⟩, step32572⟩, True.intro⟩, step32573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24493 : Forces 15 137 13 [1,3,11,0,0,9,8,12,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24494 : Forces 15 137 13 [1,3,11,0,0,9,8,0,6,12,10,0,5,2] [] Required := by
  refine priced 10002 [(472,p 0x74e62c731439892e5a0e29062678c41862083102),(94,p 0x74e62c731439892e520e29062278c41862083102),(189,p 0x3a7316358a2a4a0e21061e68841842082102),(94,p 0x1d398b2a4a0e21061e68841842082102),(189,p 0x1d398b2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step24495 : Forces 15 137 13 [1,3,11,0,0,9,8,0,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13712 : Forces 15 137 12 [1,3,11,0,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24491⟩, step24492⟩, True.intro⟩, True.intro⟩, step24493⟩, True.intro⟩, step24494⟩, True.intro⟩, step24495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13713 : Forces 15 137 12 [1,3,0,11,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24496 : Forces 15 137 13 [1,3,0,0,11,9,8,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32574 : Forces 15 137 14 [1,3,12,0,11,9,8,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32575 : Forces 15 137 14 [1,3,12,13,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step32576 : Forces 15 137 14 [1,3,12,0,11,9,8,13,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x1d398b3a7292314816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102)] ?_
  decide +kernel

theorem step32577 : Forces 15 137 14 [1,3,12,0,11,9,8,0,6,13,10,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32578 : Forces 15 137 14 [1,3,12,0,11,9,8,0,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24497 : Forces 15 137 13 [1,3,12,0,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32576⟩, True.intro⟩, step32577⟩, True.intro⟩, step32578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24498 : Forces 15 137 13 [1,3,0,12,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24499 : Forces 15 137 13 [1,3,0,0,11,9,8,12,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step24500 : Forces 15 137 13 [1,3,0,0,11,9,8,0,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step24501 : Forces 15 137 13 [1,3,0,0,11,9,8,0,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13714 : Forces 15 137 12 [1,3,0,0,11,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24497⟩, step24498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24499⟩, True.intro⟩, step24500⟩, True.intro⟩, step24501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13715 : Forces 15 137 12 [1,3,0,0,0,9,8,11,6,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13716 : Forces 15 137 12 [1,3,0,0,0,9,8,0,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step13717 : Forces 15 137 12 [1,3,0,0,0,9,8,0,6,0,10,11,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9254941c4a0c3cd24418820c2),(834,p 0x325a924c941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step5936 : Forces 15 137 11 [1,3,0,0,0,9,8,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13712⟩, step13713⟩, step13714⟩, True.intro⟩, True.intro⟩, step13715⟩, True.intro⟩, step13716⟩, True.intro⟩, step13717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5937 : Forces 15 137 11 [1,3,0,0,0,9,8,0,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2530 : Forces 15 137 10 [1,3,0,0,0,9,8,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5931⟩, step5932⟩, step5933⟩, True.intro⟩, True.intro⟩, step5934⟩, True.intro⟩, step5935⟩, step5936⟩, step5937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5938 : Forces 15 137 11 [1,3,0,0,0,0,8,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a39344f34518828c2),(2,p 0x1d7572d4914a4113cd24418820c2),(2,p 0xeaea94a48f3491c318818c2)] ?_
  decide +kernel

theorem step5939 : Forces 15 137 11 [1,3,10,0,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195ca5286962108)] ?_
  decide +kernel

theorem step5940 : Forces 15 137 11 [1,3,0,10,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(469,p 0x1d75d314916a40a51c9a239482c518828c2),(156,p 0x1d7592d4914a40a51c9a239482c518828c2),(625,p 0x1d7572d4914a40a51c99e31482c418820c2)] ?_
  decide +kernel

theorem step5941 : Forces 15 137 11 [1,3,0,0,10,0,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(567,p 0x1d75d314916a40a51c992628f2c518828c2),(355,p 0x1d7592d4914a40a51c990628d2c518828c2),(142,p 0xebab96a48a52088e628b24418820c2),(142,p 0x75954a52478c628b1c318818c2),(71,p 0x75754a52478c62891c318818c2),(71,p 0x1d5d529490e63091c318818c2)] ?_
  decide +kernel

theorem step5942 : Forces 15 137 11 [1,3,0,0,0,10,8,9,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x1d75d394918a40b51c528c55334618830c2),(882,p 0x75d5cb52452903cd24418820c2),(295,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step5943 : Forces 15 137 11 [1,3,0,0,0,0,8,9,6,10,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step5944 : Forces 15 137 11 [1,3,0,0,0,0,8,9,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step5945 : Forces 15 137 11 [1,3,0,0,0,0,8,9,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step2531 : Forces 15 137 10 [1,3,0,0,0,0,8,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5939⟩, step5940⟩, step5941⟩, step5942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step5943⟩, step5944⟩, step5945⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
