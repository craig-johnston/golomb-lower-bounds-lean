import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8621 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,0,8,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8622 : Forces 16 158 12 [1,3,11,0,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step8623 : Forces 16 158 12 [1,3,0,11,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 9993 [(169,p 0x1f3d8b3e7a9264b41cba649483c718838c2),(113,p 0x1f3d8b3262925cb41c99e39482c518828c2),(226,p 0x1f3d8b3262925ca41c99e39482c518828c2),(339,p 0x1f3d8b325a925ca41c99e39482c518828c2),(226,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step14327 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14328 : Forces 16 158 13 [1,3,12,0,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14329 : Forces 16 158 13 [1,3,0,12,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18669 : Forces 16 158 14 [1,3,0,0,11,12,9,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18670 : Forces 16 158 14 [1,3,13,0,11,12,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18671 : Forces 16 158 14 [1,3,0,13,11,12,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18672 : Forces 16 158 14 [1,3,0,0,11,12,9,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18673 : Forces 16 158 14 [1,3,0,0,11,12,9,0,6,13,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18674 : Forces 16 158 14 [1,3,0,0,11,12,9,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step14330 : Forces 16 158 13 [1,3,0,0,11,12,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18670⟩, step18671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18672⟩, True.intro⟩, step18673⟩, True.intro⟩, step18674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14331 : Forces 16 158 13 [1,3,0,0,11,0,9,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14332 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,12,8,0,10,5,2] [] Required := by
  refine priced 10000 [(481,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(161,p 0xf9ec58c62863125cb41c990628f2c518828c2),(160,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(54,p 0x63184c841c78c628b24318818c2),(374,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step14333 : Forces 16 158 13 [1,3,0,0,11,0,9,0,6,0,8,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8624 : Forces 16 158 12 [1,3,0,0,11,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step14327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14328⟩, step14329⟩, True.intro⟩, step14330⟩, True.intro⟩, step14331⟩, True.intro⟩, step14332⟩, True.intro⟩, step14333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14334 : Forces 16 158 13 [1,3,0,0,0,11,9,0,6,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14335 : Forces 16 158 13 [1,3,12,0,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step18675 : Forces 16 158 14 [1,3,0,12,0,11,9,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18676 : Forces 16 158 14 [1,3,13,12,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18677 : Forces 16 158 14 [1,3,0,12,13,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18678 : Forces 16 158 14 [1,3,0,12,0,11,9,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step18679 : Forces 16 158 14 [1,3,0,12,0,11,9,0,6,13,8,0,10,5,2] [] Required := by
  refine priced 10003 [(417,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(208,p 0x7cf62c6b1431892e5a0e25061e39482c518828c2),(625,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step18680 : Forces 16 158 14 [1,3,0,12,0,11,9,0,6,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14336 : Forces 16 158 13 [1,3,0,12,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18676⟩, True.intro⟩, step18677⟩, True.intro⟩, True.intro⟩, step18678⟩, True.intro⟩, step18679⟩, True.intro⟩, step18680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18681 : Forces 16 158 14 [1,3,0,0,12,11,9,0,6,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18682 : Forces 16 158 14 [1,3,13,0,12,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18683 : Forces 16 158 14 [1,3,0,13,12,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18684 : Forces 16 158 14 [1,3,0,0,12,11,9,13,6,0,8,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18685 : Forces 16 158 14 [1,3,0,0,12,11,9,0,6,13,8,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18686 : Forces 16 158 14 [1,3,0,0,12,11,9,0,6,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step14337 : Forces 16 158 13 [1,3,0,0,12,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18682⟩, step18683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18684⟩, True.intro⟩, step18685⟩, True.intro⟩, step18686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14338 : Forces 16 158 13 [1,3,0,0,0,11,9,12,6,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(257,p 0x3e73165cb524529044d24418820c2),(256,p 0x3e6b165cb52452903cd24418820c2),(428,p 0x3e63165cb52452903cb24418820c2),(171,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step14339 : Forces 16 158 13 [1,3,0,0,0,11,9,0,6,12,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step14340 : Forces 16 158 13 [1,3,0,0,0,11,9,0,6,0,8,12,10,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step8625 : Forces 16 158 12 [1,3,0,0,0,11,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step14334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14335⟩, step14336⟩, step14337⟩, True.intro⟩, True.intro⟩, step14338⟩, True.intro⟩, step14339⟩, True.intro⟩, step14340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8626 : Forces 16 158 12 [1,3,0,0,0,0,9,11,6,0,8,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step8627 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,11,8,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step8628 : Forces 16 158 12 [1,3,0,0,0,0,9,0,6,0,8,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3956 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step8621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8622⟩, step8623⟩, step8624⟩, step8625⟩, True.intro⟩, step8626⟩, True.intro⟩, step8627⟩, True.intro⟩, step8628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1555 : Forces 16 158 10 [1,3,0,0,0,0,0,9,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(243,p 0xfbe7b166cc52462905d54cf34618830c2),(35,p 0xfbe7b1664c5245a905d54cf34618830c2),(625,p 0xfbe7b1664c5245a9055344d2c518828c2),(139,p 0xfb663165cb52452904d134b24418820c2),(69,p 0x1f318c2a52923cd2c91c318818c2)] ?_
  decide +kernel

theorem step1556 : Forces 16 158 10 [1,3,0,0,0,0,0,0,6,9,8,0,0,5,2] [] Required := by
  refine priced 10002 [(172,p 0xfbe7b163d8a1ec4995d74cf34618830c2),(345,p 0xfbe7b163d8a18c4975d54cf34618830c2),(173,p 0xfbe7b16358a18c49755344f34518828c2),(172,p 0x3ec98c5954cf34b24418820c2),(345,p 0xf98c6113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1557 : Forces 16 158 10 [1,3,0,0,0,0,0,0,6,0,8,9,0,5,2] [] Required := by
  refine priced 10000 [(55,p 0xf9ed60f6acf9ea4996574cf34618830c2),(55,p 0xf9ed60f6acd98a4975534cf34518828c2),(714,p 0xf9ed60f6acd98a49755344f34518828c2),(55,p 0xf9ed60f6acc98a4974d344b24418820c2),(110,p 0xf9ed60f6acc98a4954d33cb24418820c2),(220,p 0x3c631818c6)] ?_
  decide +kernel

theorem step3957 : Forces 16 158 11 [1,3,0,0,0,0,0,0,6,0,8,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4975d54cf34618830c2),(4,p 0x7cf62cd98a49755344f34518828c2),(4,p 0x7cc62cb96a4954d13cb24418820c2),(2,p 0x318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step3958 : Forces 16 158 11 [1,3,10,0,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step8629 : Forces 16 158 12 [1,3,0,10,0,0,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baeaa6394834618830c2),(4,p 0x3e7b166cc524baa9a2394834518828c2),(4,p 0x3e63165cb524aa689e294824418820c2),(2,p 0x6318294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step8630 : Forces 16 158 12 [1,3,11,10,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8631 : Forces 16 158 12 [1,3,0,10,11,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(156,p 0x1f3d8b3e62925d7549314398834618830c2),(44,p 0x1f3d8b3662925d74c9314398834618830c2),(644,p 0x1f3d8b3662925d54c8314398834518828c2),(45,p 0x1f3d8b325a925d54c8314398834518828c2),(178,p 0x1729492689a318a24318818c2)] ?_
  decide +kernel

theorem step14341 : Forces 16 158 13 [1,3,0,10,0,11,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14342 : Forces 16 158 13 [1,3,12,10,0,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14343 : Forces 16 158 13 [1,3,0,10,12,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18687 : Forces 16 158 14 [1,3,0,10,0,11,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18688 : Forces 16 158 14 [1,3,13,10,0,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18689 : Forces 16 158 14 [1,3,0,10,13,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step18690 : Forces 16 158 14 [1,3,0,10,0,11,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 51 [(3,p 0x3e7b1664c5245a902d472239482c518828c2),(2,p 0x3e7b1664b5245a9029471e39482c518828c2),(1,p 0x1b318b2e5a9229481a294824418820c2)] ?_
  decide +kernel

theorem step18691 : Forces 16 158 14 [1,3,0,10,0,11,12,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10002 [(526,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(176,p 0x7cf62c631431892e520e25061e39482c518828c2),(263,p 0xd98c59525071a294824418820c2),(88,p 0x18c61321071a294824418820c2)] ?_
  decide +kernel

theorem step18692 : Forces 16 158 14 [1,3,0,10,0,11,12,0,6,0,8,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14344 : Forces 16 158 13 [1,3,0,10,0,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18688⟩, True.intro⟩, step18689⟩, True.intro⟩, True.intro⟩, step18690⟩, True.intro⟩, step18691⟩, True.intro⟩, step18692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14345 : Forces 16 158 13 [1,3,0,10,0,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(133,p 0xf9ec59f394918a4172ce626414834618830c2),(134,p 0xf9ec59b314916a41728e626394834618830c2),(133,p 0xf9ec5992d4916a41524e62239482c518828c2),(533,p 0xf9ec5992d4916a41524e61e31482c518828c2),(134,p 0xd98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step14346 : Forces 16 158 13 [1,3,0,10,0,11,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0xf9ec58f6286b125d728e626394834618830c2),(666,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step14347 : Forces 16 158 13 [1,3,0,10,0,11,0,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8632 : Forces 16 158 12 [1,3,0,10,0,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14342⟩, True.intro⟩, step14343⟩, True.intro⟩, step14344⟩, step14345⟩, True.intro⟩, step14346⟩, True.intro⟩, step14347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8633 : Forces 16 158 12 [1,3,0,10,0,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9993 [(169,p 0x1f3d8b3e7a9264b41cba649483c718838c2),(113,p 0x1f3d8b3262925cb41c99e39482c518828c2),(226,p 0x1f3d8b3262925ca41c99e39482c518828c2),(339,p 0x1f3d8b325a925ca41c99e39482c518828c2),(226,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step8634 : Forces 16 158 12 [1,3,0,10,0,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(111,p 0x1f3d8b3e6a9231482eba6414834618830c2),(111,p 0x1f3d8b3662922d482eaa6394834618830c2),(111,p 0x1f3d8b3262922d482e9a239482c518828c2),(667,p 0x1f3d8b325a922d482a99e31482c518828c2),(333,p 0x14a50f34529418c6)] ?_
  decide +kernel

theorem step8635 : Forces 16 158 12 [1,3,0,10,0,0,0,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 10000 [(337,p 0x1f3d8b1ec50f624caeba6414834618830c2),(337,p 0x1f3d8b1ac50c624baa99e39482c518828c2),(562,p 0xc63099e79a294824318818c2),(225,p 0x2679a294a1c318818c2)] ?_
  decide +kernel

theorem step8636 : Forces 16 158 12 [1,3,0,10,0,0,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baeaa6394834618830c2),(4,p 0x6cc524baa9a2394834518828c2),(4,p 0x5cb524aa689e294824418820c2),(2,p 0x294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step3959 : Forces 16 158 11 [1,3,0,10,0,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step8629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8630⟩, True.intro⟩, step8631⟩, step8632⟩, step8633⟩, step8634⟩, True.intro⟩, step8635⟩, True.intro⟩, step8636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8637 : Forces 16 158 12 [1,3,0,0,10,0,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step8638 : Forces 16 158 12 [1,3,11,0,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8639 : Forces 16 158 12 [1,3,0,11,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(156,p 0x1f3d8b3e62925d7549314398834618830c2),(44,p 0x1f3d8b3662925d74c9314398834618830c2),(644,p 0x1f3d8b3662925d54c8314398834518828c2),(45,p 0x1f3d8b325a925d54c8314398834518828c2),(178,p 0x1729492689a318a24318818c2)] ?_
  decide +kernel

theorem step14348 : Forces 16 158 13 [1,3,0,0,10,11,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14349 : Forces 16 158 13 [1,3,12,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14350 : Forces 16 158 13 [1,3,0,12,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18693 : Forces 16 158 14 [1,3,0,0,10,11,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18694 : Forces 16 158 14 [1,3,13,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18695 : Forces 16 158 14 [1,3,0,13,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step18696 : Forces 16 158 14 [1,3,0,0,10,11,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f34518828c2),(217,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step18697 : Forces 16 158 14 [1,3,0,0,10,11,12,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step18698 : Forces 16 158 14 [1,3,0,0,10,11,12,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step14351 : Forces 16 158 13 [1,3,0,0,10,11,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18694⟩, step18695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18696⟩, True.intro⟩, step18697⟩, True.intro⟩, step18698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14352 : Forces 16 158 13 [1,3,0,0,10,11,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(286,p 0xf9ec59f354916a41728e612728f34618830c2),(95,p 0xf9ec59b314916a41724e612728f34618830c2),(95,p 0xf9ec5992d4916a41524e612728f2c518828c2),(429,p 0xf9ec5992d4916a41524e610728d2c518828c2),(238,p 0x18c61529490e73891c318818c2)] ?_
  decide +kernel

theorem step14353 : Forces 16 158 13 [1,3,0,0,10,11,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f62863125d728e612728f34618830c2),(370,p 0xc63088e73891c318818c2)] ?_
  decide +kernel

theorem step14354 : Forces 16 158 13 [1,3,0,0,10,11,0,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step8640 : Forces 16 158 12 [1,3,0,0,10,11,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14349⟩, step14350⟩, True.intro⟩, True.intro⟩, step14351⟩, step14352⟩, True.intro⟩, step14353⟩, True.intro⟩, step14354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14355 : Forces 16 158 13 [1,3,0,0,10,0,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14356 : Forces 16 158 13 [1,3,12,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14357 : Forces 16 158 13 [1,3,0,12,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18699 : Forces 16 158 14 [1,3,0,0,10,12,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18700 : Forces 16 158 14 [1,3,13,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18701 : Forces 16 158 14 [1,3,0,13,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step18702 : Forces 16 158 14 [1,3,0,0,10,12,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f34518828c2),(217,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step18703 : Forces 16 158 14 [1,3,0,0,10,12,11,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18704 : Forces 16 158 14 [1,3,0,0,10,12,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step14358 : Forces 16 158 13 [1,3,0,0,10,12,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18700⟩, step18701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18702⟩, True.intro⟩, step18703⟩, True.intro⟩, step18704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14359 : Forces 16 158 13 [1,3,0,0,10,0,11,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14360 : Forces 16 158 13 [1,3,0,0,10,0,11,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10000 [(481,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(161,p 0xf9ec58c62863125cb41c990628f2c518828c2),(160,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(54,p 0x63184c841c78c628b24318818c2),(374,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step14361 : Forces 16 158 13 [1,3,0,0,10,0,11,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8641 : Forces 16 158 12 [1,3,0,0,10,0,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14356⟩, step14357⟩, True.intro⟩, step14358⟩, True.intro⟩, step14359⟩, True.intro⟩, step14360⟩, True.intro⟩, step14361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8642 : Forces 16 158 12 [1,3,0,0,10,0,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(46,p 0x1f3d8b3e6a9231482ea92628f34618830c2),(324,p 0x1f3d8b3662922d482ea92628f34618830c2),(556,p 0x1f3d8b3262922d482a990628d2c518828c2),(185,p 0x18c61529491e68c62891c318818c2)] ?_
  decide +kernel

theorem step8643 : Forces 16 158 12 [1,3,0,0,10,0,0,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 10004 [(593,p 0x1f3d8b1ec50d624baea92628f34618830c2),(148,p 0xf9cc58c628baa88e628d2c518828c2),(296,p 0xc6309a268c628b1c318818c2),(222,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step8644 : Forces 16 158 12 [1,3,0,0,10,0,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step3960 : Forces 16 158 11 [1,3,0,0,10,0,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step8637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8638⟩, step8639⟩, True.intro⟩, step8640⟩, step8641⟩, step8642⟩, True.intro⟩, step8643⟩, True.intro⟩, step8644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
