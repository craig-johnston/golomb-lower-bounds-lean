import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5866 : Forces 15 137 11 [1,3,0,0,0,8,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step13487 : Forces 15 137 12 [1,3,10,0,0,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e25062278c41852082902),(2,p 0x1d7572d492a4a0e21061e68841842082102),(2,p 0xeaea94a49321071a2108)] ?_
  decide +kernel

theorem step13488 : Forces 15 137 12 [1,3,10,11,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step24170 : Forces 15 137 13 [1,3,10,0,11,8,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step24171 : Forces 15 137 13 [1,3,10,12,11,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524b948389418420a),(2,p 0x3aeae5a9254941c420c),(2,p 0x1d5d5294926420e)] ?_
  decide +kernel

theorem step24172 : Forces 15 137 13 [1,3,10,0,11,8,9,12,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1d7592d4916a40a51c78c41852082902),(1429,p 0x75754a5242108),(714,p 0x65754a5242108)] ?_
  decide +kernel

theorem step24173 : Forces 15 137 13 [1,3,10,0,11,8,9,0,6,12,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step39686 : Forces 15 137 16 [1,3,10,0,11,8,9,0,6,0,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39687 : Forces 15 137 16 [1,3,10,15,11,8,9,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step39688 : Forces 15 137 16 [1,3,10,0,11,8,9,15,6,0,12,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d398b3a72922d4816a38a51888e41872083902),(151,p 0x74e62cb96a48a52068a41842082102),(1212,p 0x731854a5242108)] ?_
  decide +kernel

theorem step39689 : Forces 15 137 16 [1,3,10,0,11,8,9,0,6,15,12,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x3a7316398a1cc4972d0714830941478e41862083102),(715,p 0xc6304210)] ?_
  decide +kernel

theorem step39690 : Forces 15 137 16 [1,3,10,0,11,8,9,0,6,0,12,15,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x5cb524992838841858841842082102),(1666,p 0xa94a4884202108)] ?_
  decide +kernel

theorem step37144 : Forces 15 137 15 [1,3,10,0,11,8,9,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step39686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39688⟩, True.intro⟩, step39689⟩, True.intro⟩, step39690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32407 : Forces 15 137 14 [1,3,10,0,11,8,9,0,6,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37144
  decide +kernel

theorem step24174 : Forces 15 137 13 [1,3,10,0,11,8,9,0,6,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32407
  decide +kernel

theorem step24175 : Forces 15 137 13 [1,3,10,0,11,8,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13489 : Forces 15 137 12 [1,3,10,0,11,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24172⟩, True.intro⟩, step24173⟩, step24174⟩, step24175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13490 : Forces 15 137 12 [1,3,10,0,0,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13491 : Forces 15 137 12 [1,3,10,0,0,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step24176 : Forces 15 137 13 [1,3,10,0,0,8,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24177 : Forces 15 137 13 [1,3,10,12,0,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step39691 : Forces 15 137 16 [1,3,10,0,12,8,9,0,6,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39692 : Forces 15 137 16 [1,3,10,15,12,8,9,0,6,0,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step39693 : Forces 15 137 16 [1,3,10,0,12,8,9,15,6,0,11,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d398b3a72922d4816a38a51878e41862083102),(334,p 0x74e62cb96a48a52068841842082102),(666,p 0x74e62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step39694 : Forces 15 137 16 [1,3,10,0,12,8,9,0,6,15,11,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x3a7316398a1cc4972d0714830941478e41862083102),(715,p 0xc6304210)] ?_
  decide +kernel

theorem step39695 : Forces 15 137 16 [1,3,10,0,12,8,9,0,6,0,11,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37145 : Forces 15 137 15 [1,3,10,0,12,8,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step39691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39693⟩, True.intro⟩, step39694⟩, True.intro⟩, step39695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32408 : Forces 15 137 14 [1,3,10,0,12,8,9,0,6,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37145
  decide +kernel

theorem step24178 : Forces 15 137 13 [1,3,10,0,12,8,9,0,6,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32408
  decide +kernel

theorem step24179 : Forces 15 137 13 [1,3,10,0,0,8,9,12,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24180 : Forces 15 137 13 [1,3,10,0,0,8,9,0,6,12,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182108162108)] ?_
  decide +kernel

theorem step24181 : Forces 15 137 13 [1,3,10,0,0,8,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13492 : Forces 15 137 12 [1,3,10,0,0,8,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24177⟩, step24178⟩, True.intro⟩, True.intro⟩, step24179⟩, True.intro⟩, step24180⟩, True.intro⟩, step24181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13493 : Forces 15 137 12 [1,3,10,0,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x7572d492a4a0e21061e68841842082102),(476,p 0x2ea94a49321071a2108),(952,p 0x5d529491a2108)] ?_
  decide +kernel

theorem step5867 : Forces 15 137 11 [1,3,10,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13488⟩, step13489⟩, True.intro⟩, True.intro⟩, step13490⟩, True.intro⟩, step13491⟩, step13492⟩, step13493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13494 : Forces 15 137 12 [1,3,0,10,0,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step13495 : Forces 15 137 12 [1,3,11,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a49321071a2948)] ?_
  decide +kernel

theorem step13496 : Forces 15 137 12 [1,3,0,10,11,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 87 [(3,p 0xebae9ca4992d0714830a4144a083c718838c2),(2,p 0xebae9ca495290714830941442083c718838c2),(2,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step13497 : Forces 15 137 12 [1,3,0,10,0,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13498 : Forces 15 137 12 [1,3,0,10,0,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step13499 : Forces 15 137 12 [1,3,0,10,0,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24182 : Forces 15 137 13 [1,3,0,10,0,8,9,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24183 : Forces 15 137 13 [1,3,12,10,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24184 : Forces 15 137 13 [1,3,0,10,12,8,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x3ae9ca4972907128309414420834618830c2),(1,p 0x1d64b524a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24185 : Forces 15 137 13 [1,3,0,10,0,8,9,12,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24186 : Forces 15 137 13 [1,3,0,10,0,8,9,0,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step24187 : Forces 15 137 13 [1,3,0,10,0,8,9,0,6,0,12,11,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13500 : Forces 15 137 12 [1,3,0,10,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24183⟩, True.intro⟩, step24184⟩, True.intro⟩, True.intro⟩, step24185⟩, True.intro⟩, step24186⟩, step24187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5868 : Forces 15 137 11 [1,3,0,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13495⟩, True.intro⟩, step13496⟩, True.intro⟩, True.intro⟩, step13497⟩, True.intro⟩, step13498⟩, step13499⟩, step13500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13501 : Forces 15 137 12 [1,3,0,0,10,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step24188 : Forces 15 137 13 [1,3,11,0,10,8,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step24189 : Forces 15 137 13 [1,3,11,12,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step24190 : Forces 15 137 13 [1,3,11,0,10,8,9,12,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24191 : Forces 15 137 13 [1,3,11,0,10,8,9,0,6,12,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step32409 : Forces 15 137 14 [1,3,11,0,10,8,9,0,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32410 : Forces 15 137 14 [1,3,11,13,10,8,9,0,6,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step32411 : Forces 15 137 14 [1,3,11,0,10,8,9,13,6,0,12,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step32412 : Forces 15 137 14 [1,3,11,0,10,8,9,0,6,13,12,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32413 : Forces 15 137 14 [1,3,11,0,10,8,9,0,6,0,12,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24192 : Forces 15 137 13 [1,3,11,0,10,8,9,0,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step32409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32411⟩, True.intro⟩, step32412⟩, True.intro⟩, step32413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24193 : Forces 15 137 13 [1,3,11,0,10,8,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13502 : Forces 15 137 12 [1,3,11,0,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step24188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24190⟩, True.intro⟩, step24191⟩, step24192⟩, step24193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13503 : Forces 15 137 12 [1,3,0,11,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 87 [(3,p 0xebae9ca4992d0714830a4144a083c718838c2),(2,p 0xebae9ca495290714830941442083c718838c2),(2,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step13504 : Forces 15 137 12 [1,3,0,0,10,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13505 : Forces 15 137 12 [1,3,0,0,10,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step24194 : Forces 15 137 13 [1,3,0,0,10,8,9,0,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32414 : Forces 15 137 14 [1,3,12,0,10,8,9,0,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32415 : Forces 15 137 14 [1,3,12,13,10,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32416 : Forces 15 137 14 [1,3,12,0,10,8,9,13,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1d398b3a6a922d4816a38a51878c41862083102),(967,p 0x74e62cb96a48a52068841842082102),(645,p 0xc6305294)] ?_
  decide +kernel

theorem step32417 : Forces 15 137 14 [1,3,12,0,10,8,9,0,6,13,11,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x3a7316398a1cc4972d0714830941478e41862083102),(344,p 0x3a63164c841c2108),(345,p 0x6318)] ?_
  decide +kernel

theorem step32418 : Forces 15 137 14 [1,3,12,0,10,8,9,0,6,0,11,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step24195 : Forces 15 137 13 [1,3,12,0,10,8,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step32414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32416⟩, True.intro⟩, step32417⟩, True.intro⟩, step32418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24196 : Forces 15 137 13 [1,3,0,12,10,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24197 : Forces 15 137 13 [1,3,0,0,10,8,9,12,6,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step24198 : Forces 15 137 13 [1,3,0,0,10,8,9,0,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step24199 : Forces 15 137 13 [1,3,0,0,10,8,9,0,6,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13506 : Forces 15 137 12 [1,3,0,0,10,8,9,0,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24195⟩, step24196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24197⟩, True.intro⟩, step24198⟩, True.intro⟩, step24199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13507 : Forces 15 137 12 [1,3,0,0,10,8,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5869 : Forces 15 137 11 [1,3,0,0,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13502⟩, step13503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13504⟩, True.intro⟩, step13505⟩, step13506⟩, step13507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5870 : Forces 15 137 11 [1,3,0,0,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x1d75d394918a40b51c528c55334618830c2),(882,p 0x75d5cb52452903cd24418820c2),(295,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step13508 : Forces 15 137 12 [1,3,0,0,0,8,9,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step13509 : Forces 15 137 12 [1,3,11,0,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 9998 [(588,p 0xeba72d439692e5a0e29062678c41862083102),(294,p 0x3ab96b51321071a48841842082102),(294,p 0x365ad62508162108),(589,p 0x365ad62108162108),(294,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step24200 : Forces 15 137 13 [1,3,0,11,0,8,9,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step24201 : Forces 15 137 13 [1,3,12,11,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step24202 : Forces 15 137 13 [1,3,0,11,12,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 9997 [(117,p 0x75d396a1cb49d2d0716830a4144a083c718838c2),(292,p 0x75d396a1cb497290714830941442083c718838c2),(117,p 0x75d396a1cb497290714830941442083c618830c2),(234,p 0x3ae9cb50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step24203 : Forces 15 137 13 [1,3,0,11,0,8,9,12,6,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step24204 : Forces 15 137 13 [1,3,0,11,0,8,9,0,6,10,12,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x74e62c731439892e5a0e290622394834618830c2),(555,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24205 : Forces 15 137 13 [1,3,0,11,0,8,9,0,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13510 : Forces 15 137 12 [1,3,0,11,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24201⟩, True.intro⟩, step24202⟩, True.intro⟩, True.intro⟩, step24203⟩, True.intro⟩, True.intro⟩, step24204⟩, step24205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13511 : Forces 15 137 12 [1,3,0,0,11,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xeba72d439692e520e290612828f34618830c2),(370,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step13512 : Forces 15 137 12 [1,3,0,0,0,8,9,11,6,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13513 : Forces 15 137 12 [1,3,0,0,0,8,9,0,6,10,11,0,5,2] [] Required := by
  refine priced 9997 [(500,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(333,p 0xe9cc58e62873125ca41c4a0c3cf2c518828c2)] ?_
  decide +kernel

theorem step13514 : Forces 15 137 12 [1,3,0,0,0,8,9,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5871 : Forces 15 137 11 [1,3,0,0,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13509⟩, step13510⟩, step13511⟩, True.intro⟩, True.intro⟩, step13512⟩, True.intro⟩, True.intro⟩, step13513⟩, step13514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13515 : Forces 15 137 12 [1,3,0,0,0,8,9,0,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step24206 : Forces 15 137 13 [1,3,11,0,0,8,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24207 : Forces 15 137 13 [1,3,11,12,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step32419 : Forces 15 137 14 [1,3,11,0,12,8,9,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32420 : Forces 15 137 14 [1,3,11,13,12,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32421 : Forces 15 137 14 [1,3,11,0,12,8,9,13,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step32422 : Forces 15 137 14 [1,3,11,0,12,8,9,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step32423 : Forces 15 137 14 [1,3,11,0,12,8,9,0,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24208 : Forces 15 137 13 [1,3,11,0,12,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32421⟩, True.intro⟩, step32422⟩, True.intro⟩, step32423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24209 : Forces 15 137 13 [1,3,11,0,0,8,9,12,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24210 : Forces 15 137 13 [1,3,11,0,0,8,9,0,6,12,10,0,5,2] [] Required := by
  refine priced 10002 [(472,p 0x74e62c731439892e5a0e29062678c41862083102),(94,p 0x74e62c731439892e520e29062278c41862083102),(189,p 0x3a7316358a2a4a0e21061e68841842082102),(94,p 0x1d398b2a4a0e21061e68841842082102),(189,p 0x1d398b2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step24211 : Forces 15 137 13 [1,3,11,0,0,8,9,0,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step13516 : Forces 15 137 12 [1,3,11,0,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24207⟩, step24208⟩, True.intro⟩, True.intro⟩, step24209⟩, True.intro⟩, step24210⟩, True.intro⟩, step24211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13517 : Forces 15 137 12 [1,3,0,11,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24212 : Forces 15 137 13 [1,3,0,0,11,8,9,0,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32424 : Forces 15 137 14 [1,3,12,0,11,8,9,0,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32425 : Forces 15 137 14 [1,3,12,13,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step32426 : Forces 15 137 14 [1,3,12,0,11,8,9,13,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32427 : Forces 15 137 14 [1,3,12,0,11,8,9,0,6,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32428 : Forces 15 137 14 [1,3,12,0,11,8,9,0,6,0,10,13,5,2] [] Required := by
  refine collision 4 7 10 13 28 ?_
  decide +kernel

theorem step24213 : Forces 15 137 13 [1,3,12,0,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32426⟩, True.intro⟩, step32427⟩, True.intro⟩, step32428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24214 : Forces 15 137 13 [1,3,0,12,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x74e62ce9ca4992d071483094144a083c718838c2),(2,p 0x74e62ce9ca497290714830941442083c618830c2),(1,p 0x3a731664b524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step24215 : Forces 15 137 13 [1,3,0,0,11,8,9,12,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a731674e52462902d4714a30f34618830c2),(139,p 0x1d398b325a922d4814a38d2c518828c2),(833,p 0xe9cc5972d4914a40d24418820c2),(139,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step24216 : Forces 15 137 13 [1,3,0,0,11,8,9,0,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step24217 : Forces 15 137 13 [1,3,0,0,11,8,9,0,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13518 : Forces 15 137 12 [1,3,0,0,11,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24213⟩, step24214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24215⟩, True.intro⟩, step24216⟩, True.intro⟩, step24217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13519 : Forces 15 137 12 [1,3,0,0,0,8,9,11,6,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step13520 : Forces 15 137 12 [1,3,0,0,0,8,9,0,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step13521 : Forces 15 137 12 [1,3,0,0,0,8,9,0,6,0,10,11,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9254941c4a0c3cd24418820c2),(834,p 0x325a924c941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step5872 : Forces 15 137 11 [1,3,0,0,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13516⟩, step13517⟩, step13518⟩, True.intro⟩, True.intro⟩, step13519⟩, True.intro⟩, step13520⟩, True.intro⟩, step13521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5873 : Forces 15 137 11 [1,3,0,0,0,8,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step2521 : Forces 15 137 10 [1,3,0,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5867⟩, step5868⟩, step5869⟩, True.intro⟩, True.intro⟩, step5870⟩, True.intro⟩, step5871⟩, step5872⟩, step5873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5874 : Forces 15 137 11 [1,3,0,0,0,8,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step5875 : Forces 15 137 11 [1,3,10,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52941ce7162108)] ?_
  decide +kernel

theorem step13522 : Forces 15 137 12 [1,3,0,10,0,8,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step13523 : Forces 15 137 12 [1,3,11,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13524 : Forces 15 137 12 [1,3,0,10,11,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13525 : Forces 15 137 12 [1,3,0,10,0,8,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13526 : Forces 15 137 12 [1,3,0,10,0,8,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d4396918b41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x75b2d6a16b49320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step13527 : Forces 15 137 12 [1,3,0,10,0,8,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24218 : Forces 15 137 13 [1,3,0,10,0,8,0,9,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step24219 : Forces 15 137 13 [1,3,12,10,0,8,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step24220 : Forces 15 137 13 [1,3,0,10,12,8,0,9,6,0,0,11,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca48b520a94730939441c834618830c2),(322,p 0x3ae9ca48b520a92730939441c834618830c2),(323,p 0x1d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step24221 : Forces 15 137 13 [1,3,0,10,0,8,12,9,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(309,p 0x3ae9ca48c5205a8e294626494834618830c2),(185,p 0x1d5cb524529029471e314824418820c2),(679,p 0xeae5a9229481e314824418820c2),(185,p 0xbaa529229481a314824418820c2)] ?_
  decide +kernel

theorem step24222 : Forces 15 137 13 [1,3,0,10,0,8,0,9,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step24223 : Forces 15 137 13 [1,3,0,10,0,8,0,9,6,0,12,11,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13528 : Forces 15 137 12 [1,3,0,10,0,8,0,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step24218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24219⟩, True.intro⟩, step24220⟩, True.intro⟩, step24221⟩, True.intro⟩, True.intro⟩, step24222⟩, step24223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5876 : Forces 15 137 11 [1,3,0,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13523⟩, True.intro⟩, step13524⟩, True.intro⟩, step13525⟩, True.intro⟩, True.intro⟩, step13526⟩, step13527⟩, step13528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13529 : Forces 15 137 12 [1,3,0,0,10,8,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step13530 : Forces 15 137 12 [1,3,11,0,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13531 : Forces 15 137 12 [1,3,0,11,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13532 : Forces 15 137 12 [1,3,0,0,10,8,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step13533 : Forces 15 137 12 [1,3,0,0,10,8,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 9999 [(344,p 0xeba72d439691ab41728e614729134618830c2),(137,p 0xeba72d4396918b41528e612729134618830c2),(69,p 0xeba72d42d6916b41528e612729134618830c2),(137,p 0xeba72d42d6916b41528e612728f34618830c2),(516,p 0x1d2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step24224 : Forces 15 137 13 [1,3,0,0,10,8,0,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24225 : Forces 15 137 13 [1,3,12,0,10,8,0,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step24226 : Forces 15 137 13 [1,3,0,12,10,8,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24227 : Forces 15 137 13 [1,3,0,0,10,8,12,9,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a731674e52462902d4714a30f34618830c2),(139,p 0x1d398b325a922d4814a38d2c518828c2),(833,p 0xe9cc5972d4914a40d24418820c2),(139,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step24228 : Forces 15 137 13 [1,3,0,0,10,8,0,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step32429 : Forces 15 137 14 [1,3,0,0,10,8,0,9,6,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32430 : Forces 15 137 14 [1,3,13,0,10,8,0,9,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32431 : Forces 15 137 14 [1,3,0,13,10,8,0,9,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step32432 : Forces 15 137 14 [1,3,0,0,10,8,13,9,6,0,11,12,5,2] [] Required := by
  refine collision 5 8 10 14 30 ?_
  decide +kernel

theorem step32433 : Forces 15 137 14 [1,3,0,0,10,8,0,9,6,13,11,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step24229 : Forces 15 137 13 [1,3,0,0,10,8,0,9,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step32429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32430⟩, step32431⟩, True.intro⟩, True.intro⟩, step32432⟩, True.intro⟩, True.intro⟩, step32433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13534 : Forces 15 137 12 [1,3,0,0,10,8,0,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24225⟩, step24226⟩, True.intro⟩, True.intro⟩, step24227⟩, True.intro⟩, True.intro⟩, step24228⟩, True.intro⟩, step24229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13535 : Forces 15 137 12 [1,3,0,0,10,8,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5877 : Forces 15 137 11 [1,3,0,0,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13530⟩, step13531⟩, True.intro⟩, True.intro⟩, step13532⟩, True.intro⟩, True.intro⟩, step13533⟩, step13534⟩, step13535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5878 : Forces 15 137 11 [1,3,0,0,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x1d75d394918a40b51c528c55334618830c2),(882,p 0x75d5cb52452903cd24418820c2),(295,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step5879 : Forces 15 137 11 [1,3,0,0,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x1d74e5a872d235682e51cc4d134618830c2),(181,p 0x1d74e5a872d231682a51cc4cf34618830c2),(364,p 0x7592d6a2641cc34b24418820c2),(182,p 0x7572d6a2239cc34b24318818c2),(182,p 0x74b5ac41ce3491c318818c2)] ?_
  decide +kernel

theorem step13536 : Forces 15 137 12 [1,3,0,0,0,8,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step13537 : Forces 15 137 12 [1,3,11,0,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13538 : Forces 15 137 12 [1,3,0,11,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24230 : Forces 15 137 13 [1,3,0,0,11,8,0,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24231 : Forces 15 137 13 [1,3,12,0,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step24232 : Forces 15 137 13 [1,3,0,12,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24233 : Forces 15 137 13 [1,3,0,0,11,8,12,9,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a731674e52462902d4714a30f34618830c2),(139,p 0x1d398b325a922d4814a38d2c518828c2),(833,p 0xe9cc5972d4914a40d24418820c2),(139,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step24234 : Forces 15 137 13 [1,3,0,0,11,8,0,9,6,12,10,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24235 : Forces 15 137 13 [1,3,0,0,11,8,0,9,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13539 : Forces 15 137 12 [1,3,0,0,11,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step24230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24231⟩, step24232⟩, True.intro⟩, True.intro⟩, step24233⟩, True.intro⟩, True.intro⟩, step24234⟩, True.intro⟩, step24235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13540 : Forces 15 137 12 [1,3,0,0,0,8,11,9,6,0,10,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13541 : Forces 15 137 12 [1,3,0,0,0,8,0,9,6,11,10,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step13542 : Forces 15 137 12 [1,3,0,0,0,8,0,9,6,0,10,11,5,2] [] Required := by
  refine priced 4998 [(128,p 0x3a729239482e51cc4d134618830c2),(513,p 0x2e5a9229482641cc3cd24418820c2),(128,p 0xa52839ce3491c318818c2)] ?_
  decide +kernel

theorem step5880 : Forces 15 137 11 [1,3,0,0,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13537⟩, step13538⟩, step13539⟩, True.intro⟩, step13540⟩, True.intro⟩, True.intro⟩, step13541⟩, True.intro⟩, step13542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5881 : Forces 15 137 11 [1,3,0,0,0,8,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step2522 : Forces 15 137 10 [1,3,0,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5875⟩, step5876⟩, step5877⟩, True.intro⟩, step5878⟩, True.intro⟩, True.intro⟩, step5879⟩, step5880⟩, step5881⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
