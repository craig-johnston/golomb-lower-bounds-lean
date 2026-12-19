import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6562 : Forces 15 137 11 [1,3,0,0,0,0,9,0,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step15384 : Forces 15 137 12 [1,3,10,0,0,0,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c9a278c41852082902),(2,p 0x1d398b2e5a9254941c89e68841842082102),(2,p 0x398c2a52924c841c79a2108)] ?_
  decide +kernel

theorem step15385 : Forces 15 137 12 [1,3,10,11,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4d11ca40c51852882942),(1,p 0x1d398b2e5a9254941c89e3148)] ?_
  decide +kernel

theorem step27235 : Forces 15 137 13 [1,3,10,0,11,0,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27236 : Forces 15 137 13 [1,3,10,12,11,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step27237 : Forces 15 137 13 [1,3,10,0,11,12,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62ce9ca4972d0712830941478c41862083102),(555,p 0x3a73165cb524992838841858841842082102),(556,p 0x4210)] ?_
  decide +kernel

theorem step27238 : Forces 15 137 13 [1,3,10,0,11,0,9,12,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(781,p 0x74e62ce96a48b520528e4c831468a41852082902),(157,p 0x3a731664b524529044831468a41852082902),(312,p 0x1d398b2e5a9244731458841842082102),(1094,p 0x318c)] ?_
  decide +kernel

theorem step27239 : Forces 15 137 13 [1,3,10,0,11,0,9,0,8,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27240 : Forces 15 137 13 [1,3,10,0,11,0,9,0,8,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15386 : Forces 15 137 12 [1,3,10,0,11,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27236⟩, True.intro⟩, step27237⟩, True.intro⟩, step27238⟩, True.intro⟩, step27239⟩, True.intro⟩, step27240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15387 : Forces 15 137 12 [1,3,10,0,0,11,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cc59d39492e5a0e29062678e41862083102),(238,p 0xe9cc59d39492e5a0e29062678c41862083102),(714,p 0xe9cc5972d49264a0e21061e58841842082102),(239,p 0x8420294a)] ?_
  decide +kernel

theorem step15388 : Forces 15 137 12 [1,3,10,0,0,0,9,11,8,0,6,0,5,2] [] Required := by
  refine priced 100 [(1,p 0xe9cc59d314916a40b51c9a268a41852082902),(4,p 0xe9cc5972d4916a40a51c9a268a41852082902),(11,p 0x74e62cb96a48a52089e58841842082102),(5,p 0x294a1a294a)] ?_
  decide +kernel

theorem step15389 : Forces 15 137 12 [1,3,10,0,0,0,9,0,8,11,6,0,5,2] [] Required := by
  refine priced 10004 [(96,p 0xe9cc58e62873125cb41caa678c41852082902),(96,p 0xe9cc58e62873125cb41c9a278c41852082902),(96,p 0xe9cc58e62863125cb41c9a278c41852082902),(385,p 0xe9cc58e62863125ca41c9a278c41852082902),(192,p 0xe9cc58e62863125ca41c9a268a41852082902),(97,p 0xe9cc58e62863125ca41c99e68a41852082902)] ?_
  decide +kernel

theorem step15390 : Forces 15 137 12 [1,3,10,0,0,0,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 10003 [(37,p 0x3a62925ca41c9a278c41862083102),(593,p 0x3a62925ca41c9a278c41852082902),(36,p 0x3a62925ca41c9a268c41852082902),(13,p 0x365a925ca41c9a268c41852082902),(73,p 0x2e5a9254941c89e68a41842082102),(131,p 0x2e5a9254941c89e68841842082102),(74,p 0x2e5a924c941c89e58841842082102),(122,p 0x2e52924c841c79a48841842082102),(352,p 0x2a52924c841c79a2108),(24,p 0x529425081a294a),(148,p 0x529421081a294a)] ?_
  decide +kernel

theorem step6563 : Forces 15 137 11 [1,3,10,0,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15385⟩, step15386⟩, step15387⟩, True.intro⟩, step15388⟩, True.intro⟩, step15389⟩, True.intro⟩, step15390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6564 : Forces 15 137 11 [1,3,0,10,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(139,p 0x1d398b3a72925cb41caa641483c618830c2),(278,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(277,p 0x1d398b2e5a9254941c89e31482c418820c2),(278,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step15391 : Forces 15 137 12 [1,3,0,0,10,0,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27241 : Forces 15 137 13 [1,3,11,0,10,0,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27242 : Forces 15 137 13 [1,3,11,12,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step34634 : Forces 15 137 14 [1,3,11,0,10,12,9,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34635 : Forces 15 137 14 [1,3,11,13,10,12,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34636 : Forces 15 137 14 [1,3,11,0,10,12,9,13,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34637 : Forces 15 137 14 [1,3,11,0,10,12,9,0,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step34638 : Forces 15 137 14 [1,3,11,0,10,12,9,0,8,0,6,13,5,2] [] Required := by
  refine priced 11 [(2,p 0x2e5a924c941c58841842082102),(1,p 0x2a52924c841c2108)] ?_
  decide +kernel

theorem step27243 : Forces 15 137 13 [1,3,11,0,10,12,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34636⟩, True.intro⟩, step34637⟩, True.intro⟩, step34638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34639 : Forces 15 137 14 [1,3,11,0,10,0,9,12,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34640 : Forces 15 137 14 [1,3,11,13,10,0,9,12,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x3a731674e5245a902d472a498a1cc40c61863083182),(91,p 0x3a731674c5245a902d4726498a1cc40c61863083182),(91,p 0xe9cc59d314916a40a51c99062873103186),(363,p 0x3a731674b5245a904c83143188),(91,p 0x3a73165cb52452904473143188),(364,p 0xe9cc5972d4922398a),(91,p 0x318c)] ?_
  decide +kernel

theorem step41962 : Forces 15 137 17 [1,3,11,0,10,13,9,12,8,0,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41963 : Forces 15 137 17 [1,3,11,16,10,13,9,12,8,0,6,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0xe9cc59d394916a40b51c528c),(1000,p 0x3a73165cb5245290)] ?_
  decide +kernel

theorem step41964 : Forces 15 137 17 [1,3,11,0,10,13,9,12,8,16,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step41965 : Forces 15 137 17 [1,3,11,0,10,13,9,12,8,0,6,16,5,2] [] Required := by
  refine collision 4 6 11 14 23 ?_
  decide +kernel

theorem step40210 : Forces 15 137 16 [1,3,11,0,10,13,9,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step41962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41964⟩, True.intro⟩, step41965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38252 : Forces 15 137 15 [1,3,11,0,10,13,9,12,8,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step40210
  decide +kernel

theorem step34641 : Forces 15 137 14 [1,3,11,0,10,13,9,12,8,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step38252
  decide +kernel

theorem step34642 : Forces 15 137 14 [1,3,11,0,10,0,9,12,8,13,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34643 : Forces 15 137 14 [1,3,11,0,10,0,9,12,8,0,6,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step27244 : Forces 15 137 13 [1,3,11,0,10,0,9,12,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34640⟩, True.intro⟩, step34641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34642⟩, True.intro⟩, step34643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27245 : Forces 15 137 13 [1,3,11,0,10,0,9,0,8,12,6,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e62c731439892e5a0e54931478c41862083102),(217,p 0x74e62c731439892e520e4c831478c41852082902),(218,p 0x74e62c731431892e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step27246 : Forces 15 137 13 [1,3,11,0,10,0,9,0,8,0,6,12,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d49264a0e3c731458a41842082102),(1428,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step15392 : Forces 15 137 12 [1,3,11,0,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27242⟩, True.intro⟩, step27243⟩, True.intro⟩, step27244⟩, True.intro⟩, step27245⟩, True.intro⟩, step27246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15393 : Forces 15 137 12 [1,3,0,11,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e4c8314398834518828c2),(1,p 0xe9cc5972d492a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step27247 : Forces 15 137 13 [1,3,0,0,10,11,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34644 : Forces 15 137 14 [1,3,12,0,10,11,9,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34645 : Forces 15 137 14 [1,3,12,13,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34646 : Forces 15 137 14 [1,3,12,0,10,11,9,13,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34647 : Forces 15 137 14 [1,3,12,0,10,11,9,0,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step34648 : Forces 15 137 14 [1,3,12,0,10,11,9,0,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step27248 : Forces 15 137 13 [1,3,12,0,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34646⟩, True.intro⟩, step34647⟩, True.intro⟩, step34648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27249 : Forces 15 137 13 [1,3,0,12,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27250 : Forces 15 137 13 [1,3,0,0,10,11,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step27251 : Forces 15 137 13 [1,3,0,0,10,11,9,0,8,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step27252 : Forces 15 137 13 [1,3,0,0,10,11,9,0,8,0,6,12,5,2] [] Required := by
  refine priced 10000 [(460,p 0x1d35492a4a0e250610828f2c518828c2),(115,p 0xc96a495250710830d24418820c2),(574,p 0xb96a495250710830d24418820c2),(115,p 0xb96a493250710830b24418820c2),(230,p 0xb96a493250710830b1c318818c2),(115,p 0x5cb524992838b1c318818c2)] ?_
  decide +kernel

theorem step15394 : Forces 15 137 12 [1,3,0,0,10,11,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27248⟩, step27249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27250⟩, True.intro⟩, step27251⟩, True.intro⟩, step27252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27253 : Forces 15 137 13 [1,3,0,0,10,0,9,11,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step27254 : Forces 15 137 13 [1,3,12,0,10,0,9,11,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c831468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step27255 : Forces 15 137 13 [1,3,0,12,10,0,9,11,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520528e4c8314398834518828c2),(1,p 0x3a73165cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step34649 : Forces 15 137 14 [1,3,0,0,10,12,9,11,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step38253 : Forces 15 137 15 [1,3,13,0,10,12,9,11,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38254 : Forces 15 137 15 [1,3,13,14,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 1 5 5 9 40 ?_
  decide +kernel

theorem step38255 : Forces 15 137 15 [1,3,13,0,10,12,9,11,8,14,6,0,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step38256 : Forces 15 137 15 [1,3,13,0,10,12,9,11,8,0,6,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step34650 : Forces 15 137 14 [1,3,13,0,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38255⟩, True.intro⟩, step38256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34651 : Forces 15 137 14 [1,3,0,13,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d394916a40b51c528c34618830c2),(91,p 0x74e62ce98a48b5205a8e34618830c2),(91,p 0x74e62ce98a48b520528e34518828c2),(363,p 0x3a731674b5245a902c518828c2),(91,p 0x3a73165cb524529024418820c2),(273,p 0x1d398b2e5a9224418820c2),(91,p 0x1d398b2e5a9224318818c2)] ?_
  decide +kernel

theorem step34652 : Forces 15 137 14 [1,3,0,0,10,12,9,11,8,13,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step34653 : Forces 15 137 14 [1,3,0,0,10,12,9,11,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27256 : Forces 15 137 13 [1,3,0,0,10,12,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34650⟩, step34651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34652⟩, True.intro⟩, step34653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27257 : Forces 15 137 13 [1,3,0,0,10,0,9,11,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27258 : Forces 15 137 13 [1,3,0,0,10,0,9,11,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step15395 : Forces 15 137 12 [1,3,0,0,10,0,9,11,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27254⟩, step27255⟩, True.intro⟩, step27256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27257⟩, True.intro⟩, step27258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15396 : Forces 15 137 12 [1,3,0,0,10,0,9,0,8,11,6,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(2,p 0xe9cc58e62863125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step15397 : Forces 15 137 12 [1,3,0,0,10,0,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6565 : Forces 15 137 11 [1,3,0,0,10,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15392⟩, step15393⟩, True.intro⟩, step15394⟩, True.intro⟩, step15395⟩, True.intro⟩, step15396⟩, True.intro⟩, step15397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15398 : Forces 15 137 12 [1,3,0,0,0,10,9,0,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step15399 : Forces 15 137 12 [1,3,11,0,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xe9cc59d39492e5a0e29062678e41862083102),(238,p 0xe9cc59d39492e5a0e29062678c41862083102),(714,p 0xe9cc5972d49264a0e21061e58841842082102),(239,p 0x8420294a)] ?_
  decide +kernel

theorem step15400 : Forces 15 137 12 [1,3,0,11,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step27259 : Forces 15 137 13 [1,3,0,0,11,10,9,0,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step34654 : Forces 15 137 14 [1,3,12,0,11,10,9,0,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step34655 : Forces 15 137 14 [1,3,12,13,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step34656 : Forces 15 137 14 [1,3,12,0,11,10,9,13,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step34657 : Forces 15 137 14 [1,3,12,0,11,10,9,0,8,13,6,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step34658 : Forces 15 137 14 [1,3,12,0,11,10,9,0,8,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step27260 : Forces 15 137 13 [1,3,12,0,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34656⟩, True.intro⟩, step34657⟩, True.intro⟩, step34658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27261 : Forces 15 137 13 [1,3,0,12,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step27262 : Forces 15 137 13 [1,3,0,0,11,10,9,12,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step27263 : Forces 15 137 13 [1,3,0,0,11,10,9,0,8,12,6,0,5,2] [] Required := by
  refine priced 40 [(3,p 0x74e62c731439892e5a0e290612828f34618830c2),(1,p 0x1d318b1084091c318818c2)] ?_
  decide +kernel

theorem step27264 : Forces 15 137 13 [1,3,0,0,11,10,9,0,8,0,6,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step15401 : Forces 15 137 12 [1,3,0,0,11,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27260⟩, step27261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27262⟩, True.intro⟩, step27263⟩, True.intro⟩, step27264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15402 : Forces 15 137 12 [1,3,0,0,0,10,9,11,8,0,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step15403 : Forces 15 137 12 [1,3,0,0,0,10,9,0,8,11,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step15404 : Forces 15 137 12 [1,3,0,0,0,10,9,0,8,0,6,11,5,2] [] Required := by
  refine priced 10001 [(94,p 0x3a62925ca41c4a0c44f34518828c2),(283,p 0x3a629254941c4a0c3cd24418820c2),(95,p 0x3a629254941c420c3cd24418820c2),(1037,p 0x2e5a9254941c420c3cd24418820c2),(95,p 0x172d4926420e3cb24418820c2)] ?_
  decide +kernel

theorem step6566 : Forces 15 137 11 [1,3,0,0,0,10,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15399⟩, step15400⟩, step15401⟩, True.intro⟩, True.intro⟩, step15402⟩, True.intro⟩, step15403⟩, True.intro⟩, step15404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6567 : Forces 15 137 11 [1,3,0,0,0,0,9,10,8,0,6,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6568 : Forces 15 137 11 [1,3,0,0,0,0,9,0,8,10,6,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x1d398b1cc50e624b96839544f34518828c2),(476,p 0x1d398b1cc50c624b94839344f34518828c2),(238,p 0x1d398b1cc50c624b94839344d2c518828c2),(715,p 0x631818c6)] ?_
  decide +kernel

theorem step6569 : Forces 15 137 11 [1,3,0,0,0,0,9,0,8,0,6,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2675 : Forces 15 137 10 [1,3,0,0,0,0,9,0,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6563⟩, step6564⟩, step6565⟩, step6566⟩, True.intro⟩, step6567⟩, True.intro⟩, step6568⟩, True.intro⟩, step6569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6570 : Forces 15 137 11 [1,3,0,0,0,0,0,9,8,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c5245a9055344f34518828c2),(2,p 0x3a73165cb52452904d13cd24418820c2),(2,p 0x398c2a529244f3491c318818c2)] ?_
  decide +kernel

theorem step6571 : Forces 15 137 11 [1,3,10,0,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1d398b3a62922d482a9a268c41852082902),(416,p 0x1d398b365a922d482699e68a41852082902),(417,p 0x1d398b2e5a9229482689e58841842082102),(833,p 0x79a294a)] ?_
  decide +kernel

theorem step6572 : Forces 15 137 11 [1,3,0,10,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62922d482a9a2394834518828c2),(1,p 0x1d398b2e5a9229482689e314824418820c2)] ?_
  decide +kernel

theorem step15405 : Forces 15 137 12 [1,3,0,0,10,0,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step15406 : Forces 15 137 12 [1,3,11,0,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d314916a4154c831468a41852082902),(435,p 0xe9cc5992d4916a4134c831468a41852082902),(434,p 0xe9cc5972d4914a41344731458841842082102)] ?_
  decide +kernel

theorem step15407 : Forces 15 137 12 [1,3,0,11,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a4154c8314398834518828c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step27265 : Forces 15 137 13 [1,3,0,0,10,11,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34659 : Forces 15 137 14 [1,3,12,0,10,11,0,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34660 : Forces 15 137 14 [1,3,12,13,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38257 : Forces 15 137 15 [1,3,12,0,10,11,13,9,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38258 : Forces 15 137 15 [1,3,12,14,10,11,13,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step38259 : Forces 15 137 15 [1,3,12,0,10,11,13,9,8,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step38260 : Forces 15 137 15 [1,3,12,0,10,11,13,9,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step34661 : Forces 15 137 14 [1,3,12,0,10,11,13,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38259⟩, True.intro⟩, step38260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34662 : Forces 15 137 14 [1,3,12,0,10,11,0,9,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step34663 : Forces 15 137 14 [1,3,12,0,10,11,0,9,8,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step27266 : Forces 15 137 13 [1,3,12,0,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34660⟩, True.intro⟩, True.intro⟩, step34661⟩, True.intro⟩, True.intro⟩, step34662⟩, True.intro⟩, step34663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27267 : Forces 15 137 13 [1,3,0,12,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step27268 : Forces 15 137 13 [1,3,0,0,10,11,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step27269 : Forces 15 137 13 [1,3,0,0,10,11,0,9,8,12,6,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step27270 : Forces 15 137 13 [1,3,0,0,10,11,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step15408 : Forces 15 137 12 [1,3,0,0,10,11,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27266⟩, step27267⟩, True.intro⟩, True.intro⟩, step27268⟩, True.intro⟩, True.intro⟩, step27269⟩, True.intro⟩, step27270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27271 : Forces 15 137 13 [1,3,0,0,10,0,11,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step27272 : Forces 15 137 13 [1,3,12,0,10,0,11,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce98a48b520528e4c931468a41852082902),(476,p 0x74e62cc96a48b520528e4c831468a41852082902),(715,p 0x3a73165cb524529044731458841842082102)] ?_
  decide +kernel

theorem step27273 : Forces 15 137 13 [1,3,0,12,10,0,11,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520528e4c8314398834518828c2),(1,p 0x3a73165cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step34664 : Forces 15 137 14 [1,3,0,0,10,12,11,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step34665 : Forces 15 137 14 [1,3,13,0,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step34666 : Forces 15 137 14 [1,3,0,13,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step34667 : Forces 15 137 14 [1,3,0,0,10,12,11,9,8,13,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a7316398a18c48f34518828c2),(2,p 0xe9cc58d24418820c2),(2,p 0x1cc6091c318818c2)] ?_
  decide +kernel

theorem step34668 : Forces 15 137 14 [1,3,0,0,10,12,11,9,8,0,6,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step27274 : Forces 15 137 13 [1,3,0,0,10,12,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34665⟩, step34666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34667⟩, True.intro⟩, step34668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27275 : Forces 15 137 13 [1,3,0,0,10,0,11,9,8,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27276 : Forces 15 137 13 [1,3,0,0,10,0,11,9,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step15409 : Forces 15 137 12 [1,3,0,0,10,0,11,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27272⟩, step27273⟩, True.intro⟩, step27274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27275⟩, True.intro⟩, step27276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15410 : Forces 15 137 12 [1,3,0,0,10,0,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step15411 : Forces 15 137 12 [1,3,0,0,10,0,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step6573 : Forces 15 137 11 [1,3,0,0,10,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15406⟩, step15407⟩, True.intro⟩, step15408⟩, step15409⟩, True.intro⟩, True.intro⟩, step15410⟩, True.intro⟩, step15411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15412 : Forces 15 137 12 [1,3,0,0,0,10,0,9,8,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step27277 : Forces 15 137 13 [1,3,11,0,0,10,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27278 : Forces 15 137 13 [1,3,11,12,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a9273111ca40c51852882942),(1,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34669 : Forces 15 137 14 [1,3,11,0,12,10,0,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34670 : Forces 15 137 14 [1,3,11,13,12,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34671 : Forces 15 137 14 [1,3,11,0,12,10,13,9,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step34672 : Forces 15 137 14 [1,3,11,0,12,10,0,9,8,13,6,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34673 : Forces 15 137 14 [1,3,11,0,12,10,0,9,8,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step27279 : Forces 15 137 13 [1,3,11,0,12,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34670⟩, True.intro⟩, True.intro⟩, step34671⟩, True.intro⟩, True.intro⟩, step34672⟩, True.intro⟩, step34673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27280 : Forces 15 137 13 [1,3,11,0,0,10,12,9,8,0,6,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27281 : Forces 15 137 13 [1,3,11,0,0,10,0,9,8,12,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a18c49524e62268a41852082902),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step27282 : Forces 15 137 13 [1,3,11,0,0,10,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step15413 : Forces 15 137 12 [1,3,11,0,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27278⟩, step27279⟩, True.intro⟩, step27280⟩, True.intro⟩, True.intro⟩, step27281⟩, True.intro⟩, step27282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15414 : Forces 15 137 12 [1,3,0,11,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step27283 : Forces 15 137 13 [1,3,0,0,11,10,0,9,8,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step34674 : Forces 15 137 14 [1,3,12,0,11,10,0,9,8,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34675 : Forces 15 137 14 [1,3,12,13,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step38261 : Forces 15 137 15 [1,3,12,0,11,10,13,9,8,0,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step38262 : Forces 15 137 15 [1,3,12,14,11,10,13,9,8,0,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step38263 : Forces 15 137 15 [1,3,12,0,11,10,13,9,8,14,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step38264 : Forces 15 137 15 [1,3,12,0,11,10,13,9,8,0,6,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step34676 : Forces 15 137 14 [1,3,12,0,11,10,13,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38263⟩, True.intro⟩, step38264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34677 : Forces 15 137 14 [1,3,12,0,11,10,0,9,8,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step34678 : Forces 15 137 14 [1,3,12,0,11,10,0,9,8,0,6,13,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a4911ce6162106)] ?_
  decide +kernel

theorem step27284 : Forces 15 137 13 [1,3,12,0,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step34674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34675⟩, True.intro⟩, True.intro⟩, step34676⟩, True.intro⟩, True.intro⟩, step34677⟩, True.intro⟩, step34678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27285 : Forces 15 137 13 [1,3,0,12,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ce98a48b520a92730839439c834518828c2),(1,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step27286 : Forces 15 137 13 [1,3,0,0,11,10,12,9,8,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step27287 : Forces 15 137 13 [1,3,0,0,11,10,0,9,8,12,6,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step27288 : Forces 15 137 13 [1,3,0,0,11,10,0,9,8,0,6,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step15415 : Forces 15 137 12 [1,3,0,0,11,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step27283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27284⟩, step27285⟩, True.intro⟩, True.intro⟩, step27286⟩, True.intro⟩, True.intro⟩, step27287⟩, True.intro⟩, step27288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15416 : Forces 15 137 12 [1,3,0,0,0,10,11,9,8,0,6,0,5,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step15417 : Forces 15 137 12 [1,3,0,0,0,10,0,9,8,11,6,0,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step15418 : Forces 15 137 12 [1,3,0,0,0,10,0,9,8,0,6,11,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step6574 : Forces 15 137 11 [1,3,0,0,0,10,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step15412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15413⟩, step15414⟩, step15415⟩, True.intro⟩, step15416⟩, True.intro⟩, True.intro⟩, step15417⟩, True.intro⟩, step15418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6575 : Forces 15 137 11 [1,3,0,0,0,0,10,9,8,0,6,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x1d398b3a62922d4816a3934cf2c518828c2),(156,p 0x1d398b325a922d4814a39344d2c518828c2),(156,p 0xe9cc5992d4916a41344d2c418820c2),(469,p 0xe9cc5972d4914a4113cd24418820c2),(312,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step6576 : Forces 15 137 11 [1,3,0,0,0,0,0,9,8,10,6,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0xe9cc58e62873125d54cf34618830c2),(91,p 0xe9cc58e62863125d34cf34618830c2),(91,p 0xe9cc58e628631255344f34518828c2),(363,p 0x74e62c73144d344d2c518828c2),(91,p 0x3a73164d13cd24418820c2),(273,p 0x3a73164d13cb24418820c2),(91,p 0x3a73164d13cb24318818c2),(91,p 0x318c)] ?_
  decide +kernel

theorem step6577 : Forces 15 137 11 [1,3,0,0,0,0,0,9,8,0,6,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step2676 : Forces 15 137 10 [1,3,0,0,0,0,0,9,8,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step6570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6571⟩, step6572⟩, step6573⟩, step6574⟩, step6575⟩, True.intro⟩, True.intro⟩, step6576⟩, True.intro⟩, step6577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2677 : Forces 15 137 10 [1,3,0,0,0,0,0,0,8,9,6,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x3a7316398a1cc4975d544f34518828c2),(606,p 0x3a7316398a18c49755344f34518828c2),(151,p 0x3a7316398a18c4975533cd2c518828c2),(152,p 0x1cc61344f3491c318818c2),(151,p 0x18c6113cf2c91c318818c2),(152,p 0x3c631818c6)] ?_
  decide +kernel

theorem step2678 : Forces 15 137 10 [1,3,0,0,0,0,0,0,8,0,6,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xe98a49755344f34518828c2),(2,p 0xb96a4954d13cd24418820c2),(2,p 0xa94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step1527 : Forces 15 137 9 [1,3,0,0,0,0,0,0,0,8,6,0,5,2] [] Required := by
  refine priced 10002 [(27,p 0x74e62c73146575d544f34518828c2),(782,p 0x74e62c731465755344f34518828c2),(27,p 0x74e62c731465755344d2c518828c2),(119,p 0x74e62c73145d75513cb24418820c2),(66,p 0x73185d344f3491c318818c2),(53,p 0x731855344f3491c318818c2),(67,p 0x6b1855144f2c91c318818c2),(13,p 0x63184d144f2c91c318818c2),(66,p 0x63184d13cf2c91c318818c2),(53,p 0x89e318c1c318818c2)] ?_
  decide +kernel

theorem step1528 : Forces 15 137 9 [1,3,0,0,0,0,0,0,0,0,6,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d65755344f34518828c2),(2,p 0x175d54d13cd24418820c2),(2,p 0x1555344f3491c318818c2)] ?_
  decide +kernel

theorem step1529 : Forces 15 137 9 [1,3,0,0,0,0,0,0,0,0,0,6,5,2] [8] Required := by
  refine priced 58 [(4,p 0x75d65755344f34518828c2),(2,p 0x7575d54d13cd24418820c2),(2,p 0x5d555344f3491c318818c2)] ?_
  decide +kernel

theorem step1530 : Forces 15 137 9 [1,3,8,0,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 11 13 11 ?_
  decide +kernel

theorem step1531 : Forces 15 137 9 [1,3,0,8,0,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3aeaeaa689e31482c518828c2),(953,p 0x3acaaaa689e314824418820c2),(1428,p 0x2a9a279a294a)] ?_
  decide +kernel

end Pure15L137
