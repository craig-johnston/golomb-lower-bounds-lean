import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5450 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524b94839344f34518828c2),(2,p 0x3a73165cb524a9283913cd24418820c2),(2,p 0x731854a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step12430 : Forces 15 137 12 [1,3,10,0,0,0,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c9a278c41852082902),(2,p 0x1d398b2e5a9254941c89e68841842082102),(2,p 0x398c2a52924c841c79a2108)] ?_
  decide +kernel

theorem step12431 : Forces 15 137 12 [1,3,10,11,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(645,p 0xe9cc5992d492a520e4cf18a40a51852882942),(323,p 0xe9cc5992d492a4a0e44f18a40a51852882942),(322,p 0x1d398b2e5a924c941c89e2948),(323,p 0x1d318b2e5a924c941c79a2948),(968,p 0xa528318c)] ?_
  decide +kernel

theorem step22638 : Forces 15 137 13 [1,3,10,0,11,0,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22639 : Forces 15 137 13 [1,3,10,12,11,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step22640 : Forces 15 137 13 [1,3,10,0,11,12,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x74e62ce9ca4972d0714830941488e41872083902),(1191,p 0x3a73165cb524992838841858841842082102),(714,p 0xa5284210),(952,p 0x5294)] ?_
  decide +kernel

theorem step22641 : Forces 15 137 13 [1,3,10,0,11,0,6,12,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x74e62cd96a48b520528e4c831468a41852082902),(715,p 0x1d398b2e5a9244731458841842082102),(714,p 0xa528318c)] ?_
  decide +kernel

theorem step22642 : Forces 15 137 13 [1,3,10,0,11,0,6,0,9,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22643 : Forces 15 137 13 [1,3,10,0,11,0,6,0,9,0,8,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12432 : Forces 15 137 12 [1,3,10,0,11,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22639⟩, True.intro⟩, step22640⟩, True.intro⟩, step22641⟩, True.intro⟩, step22642⟩, True.intro⟩, step22643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12433 : Forces 15 137 12 [1,3,10,0,0,11,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xe9cc5972d49264a0e21061e58841842082102),(1666,p 0x52942108162108),(1667,p 0xa528294a)] ?_
  decide +kernel

theorem step12434 : Forces 15 137 12 [1,3,10,0,0,0,6,11,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0xe9cc5992d4916a40a51c9a268a41852082902),(1053,p 0x74e62cb96a48a52089e58841842082102),(526,p 0x294a1a294a)] ?_
  decide +kernel

theorem step12435 : Forces 15 137 12 [1,3,10,0,0,0,6,0,9,11,8,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41caa278e41862083102),(416,p 0xe9cc58e62873125cb41caa278a41852082902)] ?_
  decide +kernel

theorem step12436 : Forces 15 137 12 [1,3,10,0,0,0,6,0,9,0,8,11,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x325a924c941c79e58841842082102),(1666,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step5451 : Forces 15 137 11 [1,3,10,0,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12431⟩, step12432⟩, step12433⟩, True.intro⟩, step12434⟩, True.intro⟩, step12435⟩, True.intro⟩, step12436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5452 : Forces 15 137 11 [1,3,0,10,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10001 [(83,p 0x1d398b3a72925cb41caa641483c718838c2),(334,p 0x1d398b3a62925ca41c9a239482c518828c2),(139,p 0x1d398b3a62925ca41c99e39482c518828c2),(111,p 0x1d398b325a9254a41c99e39482c518828c2),(444,p 0x1d398b2e5a9254941c89e314824418820c2),(139,p 0x1d398b2e5a924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12437 : Forces 15 137 12 [1,3,0,0,10,0,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22644 : Forces 15 137 13 [1,3,11,0,10,0,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step22645 : Forces 15 137 13 [1,3,11,12,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step31434 : Forces 15 137 14 [1,3,11,0,10,12,6,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31435 : Forces 15 137 14 [1,3,11,13,10,12,6,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step31436 : Forces 15 137 14 [1,3,11,0,10,12,6,13,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step31437 : Forces 15 137 14 [1,3,11,0,10,12,6,0,9,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step31438 : Forces 15 137 14 [1,3,11,0,10,12,6,0,9,0,8,13,5,2] [] Required := by
  refine collision 5 7 11 13 18 ?_
  decide +kernel

theorem step22646 : Forces 15 137 13 [1,3,11,0,10,12,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31436⟩, True.intro⟩, step31437⟩, True.intro⟩, step31438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22647 : Forces 15 137 13 [1,3,11,0,10,0,6,12,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x74e62cc96a48b520528e4c831468a41852082902),(1053,p 0x3a73165cb524529044731458841842082102),(526,p 0xa528318c)] ?_
  decide +kernel

theorem step22648 : Forces 15 137 13 [1,3,11,0,10,0,6,0,9,12,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22649 : Forces 15 137 13 [1,3,11,0,10,0,6,0,9,0,8,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step12438 : Forces 15 137 12 [1,3,11,0,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22645⟩, True.intro⟩, step22646⟩, True.intro⟩, step22647⟩, True.intro⟩, step22648⟩, True.intro⟩, step22649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12439 : Forces 15 137 12 [1,3,0,11,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 147 [(10,p 0xe9cc59d31492e520e4c831439882c518828c2),(4,p 0xe9cc5992d492a4a0e4c831439882c518828c2),(1,p 0xe9cc5992d49264a0e44731439882c518828c2),(2,p 0xe9cc5972d49264a0e447314398824418820c2)] ?_
  decide +kernel

theorem step22650 : Forces 15 137 13 [1,3,0,0,10,11,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step31439 : Forces 15 137 14 [1,3,12,0,10,11,6,0,9,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step31440 : Forces 15 137 14 [1,3,12,13,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step36614 : Forces 15 137 15 [1,3,12,0,10,11,6,13,9,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step36615 : Forces 15 137 15 [1,3,12,14,10,11,6,13,9,0,8,0,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step36616 : Forces 15 137 15 [1,3,12,0,10,11,6,13,9,14,8,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step36617 : Forces 15 137 15 [1,3,12,0,10,11,6,13,9,0,8,14,5,2] [] Required := by
  refine collision 4 6 11 14 21 ?_
  decide +kernel

theorem step31441 : Forces 15 137 14 [1,3,12,0,10,11,6,13,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step36614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36616⟩, True.intro⟩, step36617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31442 : Forces 15 137 14 [1,3,12,0,10,11,6,0,9,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step31443 : Forces 15 137 14 [1,3,12,0,10,11,6,0,9,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step22651 : Forces 15 137 13 [1,3,12,0,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31441⟩, True.intro⟩, step31442⟩, True.intro⟩, step31443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22652 : Forces 15 137 13 [1,3,0,12,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22653 : Forces 15 137 13 [1,3,0,0,10,11,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step22654 : Forces 15 137 13 [1,3,0,0,10,11,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step22655 : Forces 15 137 13 [1,3,0,0,10,11,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 13 17 ?_
  decide +kernel

theorem step12440 : Forces 15 137 12 [1,3,0,0,10,11,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22651⟩, step22652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22653⟩, True.intro⟩, step22654⟩, True.intro⟩, step22655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12441 : Forces 15 137 12 [1,3,0,0,10,0,6,11,9,0,8,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xe9cc59d2d4916a40a51c992628f2c518828c2),(666,p 0x74e62cb96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step12442 : Forces 15 137 12 [1,3,0,0,10,0,6,0,9,11,8,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step12443 : Forces 15 137 12 [1,3,0,0,10,0,6,0,9,0,8,11,5,2] [] Required := by
  refine priced 9998 [(263,p 0x3a62925ca41c992628f2c518828c2),(526,p 0x3a629254941c990628f2c518828c2),(264,p 0x2e52924c941c78e628b24318818c2),(263,p 0x2e52924c941c78c628b24318818c2),(263,p 0x2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step5453 : Forces 15 137 11 [1,3,0,0,10,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12438⟩, step12439⟩, True.intro⟩, step12440⟩, True.intro⟩, step12441⟩, True.intro⟩, step12442⟩, True.intro⟩, step12443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12444 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12445 : Forces 15 137 12 [1,3,11,0,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10005 [(88,p 0xe9cc59d39492e5a0e2d062688e41872083902),(351,p 0xe9cc59d39492e5a0e29062678c41862083102),(789,p 0xe9cc5972d49264a0e21061e58841842082102),(176,p 0x14a508420294a)] ?_
  decide +kernel

theorem step12446 : Forces 15 137 12 [1,3,0,11,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0xe9cc59d39492e5a0e29062641483c618830c2),(322,p 0xe9cc5992d492a4a0e21061e314824418820c2),(323,p 0xe9cc5972d492a4a0e21061e314824418820c2),(322,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22656 : Forces 15 137 13 [1,3,0,0,11,10,6,0,9,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22657 : Forces 15 137 13 [1,3,12,0,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22658 : Forces 15 137 13 [1,3,0,12,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x74e62ce9ca4972d0712830941442083c618830c2),(312,p 0x3a731674d524b9483894184a0a34518828c2),(469,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step22659 : Forces 15 137 13 [1,3,0,0,11,10,6,12,9,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step22660 : Forces 15 137 13 [1,3,0,0,11,10,6,0,9,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step22661 : Forces 15 137 13 [1,3,0,0,11,10,6,0,9,0,8,12,5,2] [] Required := by
  refine collision 4 7 10 14 27 ?_
  decide +kernel

theorem step12447 : Forces 15 137 12 [1,3,0,0,11,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step22656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22657⟩, step22658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22659⟩, True.intro⟩, step22660⟩, True.intro⟩, step22661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12448 : Forces 15 137 12 [1,3,0,0,0,10,6,11,9,0,8,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step12449 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,11,8,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12450 : Forces 15 137 12 [1,3,0,0,0,10,6,0,9,0,8,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5454 : Forces 15 137 11 [1,3,0,0,0,10,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step12444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12445⟩, step12446⟩, step12447⟩, True.intro⟩, True.intro⟩, step12448⟩, True.intro⟩, step12449⟩, True.intro⟩, step12450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5455 : Forces 15 137 11 [1,3,0,0,0,0,6,10,9,0,8,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x1d398b3a62922d4816a3934cf2c518828c2),(175,p 0x1d398b325a922d4814a39344d2c518828c2),(527,p 0xe9cc5972d4914a4113cd24418820c2),(351,p 0xe9cc5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step5456 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,10,8,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step5457 : Forces 15 137 11 [1,3,0,0,0,0,6,0,9,0,8,10,5,2] [] Required := by
  refine priced 10000 [(278,p 0x74e524a94839344f2c518828c2),(833,p 0x64b52499283913cd24418820c2),(833,p 0x5ca524992838f34b1c318818c2)] ?_
  decide +kernel

theorem step2424 : Forces 15 137 10 [1,3,0,0,0,0,6,0,9,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step5450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5451⟩, step5452⟩, step5453⟩, step5454⟩, True.intro⟩, step5455⟩, True.intro⟩, step5456⟩, True.intro⟩, step5457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2425 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a7316398a32b94839344f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step2426 : Forces 15 137 10 [1,3,0,0,0,0,6,0,0,0,8,9,5,2] [] Required := by
  refine priced 10002 [(93,p 0xebac9683934d12c518828c2),(78,p 0xebab9683934d12c518828c2),(93,p 0xebab96839344f2c518828c2),(170,p 0xeaea9283913cf2c518828c2),(62,p 0xeaea9283913cd2c418820c2),(171,p 0xeae99283913cd2c418820c2),(279,p 0xcaa99283913cd2c418820c2),(232,p 0xcaa99283913cb24418820c2),(372,p 0xbaa99283913cb1c318818c2)] ?_
  decide +kernel

end Pure15L137
