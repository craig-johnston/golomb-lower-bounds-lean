import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1717 : Forces 16 158 10 [1,3,0,0,0,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 10000 [(55,p 0xf9ed60f6acf9ea4996574cf34618830c2),(55,p 0xf9ed60f6acd98a4975534cf34518828c2),(714,p 0xf9ed60f6acd98a49755344f34518828c2),(55,p 0xf9ed60f6acc98a4974d344b24418820c2),(110,p 0xf9ed60f6acc98a4954d33cb24418820c2),(220,p 0x3c631818c6)] ?_
  decide +kernel

theorem step4524 : Forces 16 158 11 [1,3,0,0,0,0,0,0,8,0,6,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4975d54cf34618830c2),(4,p 0x7cf62cd98a49755344f34518828c2),(4,p 0x7cc62cb96a4954d13cb24418820c2),(2,p 0x318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step4525 : Forces 16 158 11 [1,3,10,0,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step9842 : Forces 16 158 12 [1,3,0,10,0,0,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baeaa6394834618830c2),(4,p 0x3e7b166cc524baa9a2394834518828c2),(4,p 0x3e63165cb524aa689e294824418820c2),(2,p 0x6318294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step9843 : Forces 16 158 12 [1,3,11,10,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step9844 : Forces 16 158 12 [1,3,0,10,11,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9996 [(202,p 0x1f3d8b3e62925d7549314398834618830c2),(67,p 0x1f3d8b3662925d74c8314398834618830c2),(539,p 0x1f3d8b3662925d54c8314398834518828c2),(67,p 0x1f3d8b325a925d54c8314398834518828c2),(101,p 0x18c6172d492a99e318a2c418820c2)] ?_
  decide +kernel

theorem step15749 : Forces 16 158 13 [1,3,0,10,0,11,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15750 : Forces 16 158 13 [1,3,12,10,0,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15751 : Forces 16 158 13 [1,3,0,10,12,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19458 : Forces 16 158 14 [1,3,0,10,0,11,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19459 : Forces 16 158 14 [1,3,13,10,0,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19460 : Forces 16 158 14 [1,3,0,10,13,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step19461 : Forces 16 158 14 [1,3,0,10,0,11,12,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 51 [(3,p 0x3e7b1664c5245a902d472239482c518828c2),(2,p 0x3e7b1664b5245a9029471e39482c518828c2),(1,p 0x1b318b2e5a9229481a294824418820c2)] ?_
  decide +kernel

theorem step19462 : Forces 16 158 14 [1,3,0,10,0,11,12,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10002 [(310,p 0x7cf62c7b143d89325a0e2d0626414834618830c2),(39,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(232,p 0x7cf62c7b1435892e5a0e290622394834618830c2),(39,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(427,p 0x18c61321071a294824418820c2)] ?_
  decide +kernel

theorem step19463 : Forces 16 158 14 [1,3,0,10,0,11,12,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15752 : Forces 16 158 13 [1,3,0,10,0,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19459⟩, True.intro⟩, step19460⟩, True.intro⟩, True.intro⟩, step19461⟩, True.intro⟩, step19462⟩, True.intro⟩, step19463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15753 : Forces 16 158 13 [1,3,0,10,0,11,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10002 [(190,p 0xf9ec59f354916a4172ce626414834618830c2),(96,p 0xf9ec59b314916a41728e622394834618830c2),(95,p 0xf9ec5992d4916a41524e62239482c518828c2),(571,p 0xf9ec5992d4916a41524e61e31482c518828c2),(96,p 0xd98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step15754 : Forces 16 158 13 [1,3,0,10,0,11,0,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15755 : Forces 16 158 13 [1,3,0,10,0,11,0,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9845 : Forces 16 158 12 [1,3,0,10,0,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15750⟩, True.intro⟩, step15751⟩, True.intro⟩, step15752⟩, step15753⟩, True.intro⟩, step15754⟩, True.intro⟩, step15755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9846 : Forces 16 158 12 [1,3,0,10,0,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(55,p 0x1f3d8b3e7a9264b41cba641483c718838c2),(328,p 0x1f3d8b3662925cb41c9a2394834518828c2),(109,p 0x1f3d8b3662925cb41c99e39482c518828c2),(437,p 0x1f3d8b325a925ca41c99e39482c518828c2),(164,p 0x19318b2e5a924c841c79a294824418820c2)] ?_
  decide +kernel

theorem step9847 : Forces 16 158 12 [1,3,0,10,0,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0x1f3d8b3662922d482e9a2394834518828c2),(1,p 0x1f3d8b325a922d482a99e31482c518828c2),(1,p 0xa52879a294a1c318818c2)] ?_
  decide +kernel

theorem step9848 : Forces 16 158 12 [1,3,0,10,0,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(204,p 0x1f3d8b1ec50f624caeba6394834618830c2),(306,p 0x1f3d8b1ec50c624baeaa6394834618830c2),(204,p 0x1f3d8b1ac50c624baa9a2394834518828c2),(306,p 0x318c2679a294a1c318818c2),(307,p 0x2279a294a1c318818c2)] ?_
  decide +kernel

theorem step9849 : Forces 16 158 12 [1,3,0,10,0,0,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baeaa6394834618830c2),(4,p 0x6cc524baa9a2394834518828c2),(4,p 0x5cb524aa689e294824418820c2),(2,p 0x294a2279a294a1c318818c2)] ?_
  decide +kernel

theorem step4526 : Forces 16 158 11 [1,3,0,10,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9843⟩, True.intro⟩, step9844⟩, step9845⟩, step9846⟩, step9847⟩, True.intro⟩, step9848⟩, True.intro⟩, step9849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9850 : Forces 16 158 12 [1,3,0,0,10,0,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step9851 : Forces 16 158 12 [1,3,11,0,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step9852 : Forces 16 158 12 [1,3,0,11,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9996 [(202,p 0x1f3d8b3e62925d7549314398834618830c2),(67,p 0x1f3d8b3662925d74c8314398834618830c2),(539,p 0x1f3d8b3662925d54c8314398834518828c2),(67,p 0x1f3d8b325a925d54c8314398834518828c2),(101,p 0x18c6172d492a99e318a2c418820c2)] ?_
  decide +kernel

theorem step15756 : Forces 16 158 13 [1,3,0,0,10,11,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step15757 : Forces 16 158 13 [1,3,12,0,10,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15758 : Forces 16 158 13 [1,3,0,12,10,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19464 : Forces 16 158 14 [1,3,0,0,10,11,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19465 : Forces 16 158 14 [1,3,13,0,10,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19466 : Forces 16 158 14 [1,3,0,13,10,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step19467 : Forces 16 158 14 [1,3,0,0,10,11,12,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19468 : Forces 16 158 14 [1,3,0,0,10,11,12,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step19469 : Forces 16 158 14 [1,3,0,0,10,11,12,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step15759 : Forces 16 158 13 [1,3,0,0,10,11,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19465⟩, step19466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19467⟩, True.intro⟩, step19468⟩, True.intro⟩, step19469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15760 : Forces 16 158 13 [1,3,0,0,10,11,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(444,p 0xf9ec59f314916a41728e612728f34618830c2),(445,p 0xf9ec5992d4916a41324e610728d2c518828c2),(222,p 0x63185ca52488e73091c318818c2)] ?_
  decide +kernel

theorem step15761 : Forces 16 158 13 [1,3,0,0,10,11,0,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f62863125d728e612728f34618830c2),(370,p 0xc63088e73891c318818c2)] ?_
  decide +kernel

theorem step15762 : Forces 16 158 13 [1,3,0,0,10,11,0,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step9853 : Forces 16 158 12 [1,3,0,0,10,11,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15757⟩, step15758⟩, True.intro⟩, True.intro⟩, step15759⟩, step15760⟩, True.intro⟩, step15761⟩, True.intro⟩, step15762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15763 : Forces 16 158 13 [1,3,0,0,10,0,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step15764 : Forces 16 158 13 [1,3,12,0,10,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15765 : Forces 16 158 13 [1,3,0,12,10,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10004 [(13,p 0xf9ec59f31492e5a0e54931441883c618830c2),(145,p 0xf9ec59f31492e5a0e549314398834618830c2),(13,p 0xf9ec59b31492e5a0e549314398834618830c2),(66,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(591,p 0xf9ec59b31492e520e4c8314398834518828c2),(66,p 0xf9ac5992d492e520e4c8314398834518828c2),(118,p 0xc630b96a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step19470 : Forces 16 158 14 [1,3,0,0,10,12,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19471 : Forces 16 158 14 [1,3,13,0,10,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19472 : Forces 16 158 14 [1,3,0,13,10,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step19473 : Forces 16 158 14 [1,3,0,0,10,12,11,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f34518828c2),(217,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step19474 : Forces 16 158 14 [1,3,0,0,10,12,11,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step19475 : Forces 16 158 14 [1,3,0,0,10,12,11,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step15766 : Forces 16 158 13 [1,3,0,0,10,12,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19471⟩, step19472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19473⟩, True.intro⟩, step19474⟩, True.intro⟩, step19475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15767 : Forces 16 158 13 [1,3,0,0,10,0,11,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(196,p 0xf9ec59b314916a40b51c992628f2c518828c2),(588,p 0xf9ec5992d4916a40b51c990628f2c518828c2),(196,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(196,p 0x3663165ca52478c62891c318818c2),(197,p 0x18c60b52878c62891c318818c2)] ?_
  decide +kernel

theorem step15768 : Forces 16 158 13 [1,3,0,0,10,0,11,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(513,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(256,p 0xf9ec58d62863125cb41c990628f2c518828c2),(513,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step15769 : Forces 16 158 13 [1,3,0,0,10,0,11,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step9854 : Forces 16 158 12 [1,3,0,0,10,0,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15764⟩, step15765⟩, True.intro⟩, step15766⟩, True.intro⟩, step15767⟩, True.intro⟩, step15768⟩, True.intro⟩, step15769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9855 : Forces 16 158 12 [1,3,0,0,10,0,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 9996 [(79,p 0x1f3d8b3e6a9231482ea92628f34618830c2),(238,p 0x1f3d8b3e62922d482ea92628f34618830c2),(635,p 0x1f3d8b325a922d482a990628d2c518828c2),(159,p 0xb52878c63091c318818c2)] ?_
  decide +kernel

theorem step9856 : Forces 16 158 12 [1,3,0,0,10,0,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 99 [(6,p 0x1f3d8b1ec50d624baea92628f34618830c2),(1,p 0x1f3d8b1ac50c624bae990628f2c518828c2),(2,p 0x318c2688c630b1c318818c2),(2,p 0x318c2278c63091c318818c2),(2,p 0x2278c63091c318818c2)] ?_
  decide +kernel

theorem step9857 : Forces 16 158 12 [1,3,0,0,10,0,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step4527 : Forces 16 158 11 [1,3,0,0,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9851⟩, step9852⟩, True.intro⟩, step9853⟩, step9854⟩, step9855⟩, True.intro⟩, step9856⟩, True.intro⟩, step9857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9858 : Forces 16 158 12 [1,3,0,0,0,10,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9859 : Forces 16 158 12 [1,3,11,0,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step15770 : Forces 16 158 13 [1,3,0,11,0,10,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15771 : Forces 16 158 13 [1,3,12,11,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15772 : Forces 16 158 13 [1,3,0,11,12,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19476 : Forces 16 158 14 [1,3,0,11,0,10,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19477 : Forces 16 158 14 [1,3,13,11,0,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19478 : Forces 16 158 14 [1,3,0,11,13,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step23112 : Forces 16 158 16 [1,3,0,11,0,10,12,13,8,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23113 : Forces 16 158 16 [1,3,15,11,0,10,12,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step23114 : Forces 16 158 16 [1,3,0,11,15,10,12,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step23115 : Forces 16 158 16 [1,3,0,11,0,10,12,13,8,15,6,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step23116 : Forces 16 158 16 [1,3,0,11,0,10,12,13,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 35 ?_
  decide +kernel

theorem step21172 : Forces 16 158 15 [1,3,0,11,0,10,12,13,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23113⟩, True.intro⟩, step23114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23115⟩, True.intro⟩, step23116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19479 : Forces 16 158 14 [1,3,0,11,0,10,12,13,8,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21172
  decide +kernel

theorem step19480 : Forces 16 158 14 [1,3,0,11,0,10,12,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(666,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step19481 : Forces 16 158 14 [1,3,0,11,0,10,12,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step15773 : Forces 16 158 13 [1,3,0,11,0,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19477⟩, True.intro⟩, step19478⟩, True.intro⟩, True.intro⟩, step19479⟩, True.intro⟩, step19480⟩, True.intro⟩, step19481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19482 : Forces 16 158 14 [1,3,0,11,0,10,0,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19483 : Forces 16 158 14 [1,3,13,11,0,10,0,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19484 : Forces 16 158 14 [1,3,0,11,13,10,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step23117 : Forces 16 158 16 [1,3,0,11,0,10,13,12,8,0,6,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step23118 : Forces 16 158 16 [1,3,15,11,0,10,13,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x1f358b2e5a9229481e3148),(1,p 0xc98c59729491a2948)] ?_
  decide +kernel

theorem step23119 : Forces 16 158 16 [1,3,0,11,15,10,13,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step23120 : Forces 16 158 16 [1,3,0,11,0,10,13,12,8,15,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step23121 : Forces 16 158 16 [1,3,0,11,0,10,13,12,8,0,6,15,9,5,2] [] Required := by
  refine collision 5 8 10 14 35 ?_
  decide +kernel

theorem step21173 : Forces 16 158 15 [1,3,0,11,0,10,13,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step23117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23118⟩, True.intro⟩, step23119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23120⟩, True.intro⟩, step23121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19485 : Forces 16 158 14 [1,3,0,11,0,10,13,12,8,0,6,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step21173
  decide +kernel

theorem step19486 : Forces 16 158 14 [1,3,0,11,0,10,0,12,8,13,6,0,9,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19487 : Forces 16 158 14 [1,3,0,11,0,10,0,12,8,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15774 : Forces 16 158 13 [1,3,0,11,0,10,0,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19483⟩, True.intro⟩, step19484⟩, True.intro⟩, step19485⟩, True.intro⟩, True.intro⟩, step19486⟩, True.intro⟩, step19487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15775 : Forces 16 158 13 [1,3,0,11,0,10,0,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15776 : Forces 16 158 13 [1,3,0,11,0,10,0,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9860 : Forces 16 158 12 [1,3,0,11,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15771⟩, True.intro⟩, step15772⟩, True.intro⟩, step15773⟩, step15774⟩, True.intro⟩, step15775⟩, True.intro⟩, step15776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15777 : Forces 16 158 13 [1,3,0,0,11,10,0,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step15778 : Forces 16 158 13 [1,3,12,0,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15779 : Forces 16 158 13 [1,3,0,12,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19488 : Forces 16 158 14 [1,3,0,0,11,10,12,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19489 : Forces 16 158 14 [1,3,13,0,11,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19490 : Forces 16 158 14 [1,3,0,13,11,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19491 : Forces 16 158 14 [1,3,0,0,11,10,12,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19492 : Forces 16 158 14 [1,3,0,0,11,10,12,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step19493 : Forces 16 158 14 [1,3,0,0,11,10,12,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step15780 : Forces 16 158 13 [1,3,0,0,11,10,12,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19489⟩, step19490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19491⟩, True.intro⟩, step19492⟩, True.intro⟩, step19493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15781 : Forces 16 158 13 [1,3,0,0,11,10,0,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(444,p 0xf9ec59f314916a41728e612728f34618830c2),(445,p 0xf9ec5992d4916a41324e610728d2c518828c2),(222,p 0x63185ca52488e73091c318818c2)] ?_
  decide +kernel

theorem step15782 : Forces 16 158 13 [1,3,0,0,11,10,0,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f62863125d728e612728f34618830c2),(370,p 0xc63088e73891c318818c2)] ?_
  decide +kernel

theorem step15783 : Forces 16 158 13 [1,3,0,0,11,10,0,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step9861 : Forces 16 158 12 [1,3,0,0,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15778⟩, step15779⟩, True.intro⟩, True.intro⟩, step15780⟩, step15781⟩, True.intro⟩, step15782⟩, True.intro⟩, step15783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15784 : Forces 16 158 13 [1,3,0,0,0,10,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15785 : Forces 16 158 13 [1,3,12,0,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19494 : Forces 16 158 14 [1,3,0,12,0,10,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19495 : Forces 16 158 14 [1,3,13,12,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19496 : Forces 16 158 14 [1,3,0,12,13,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19497 : Forces 16 158 14 [1,3,0,12,0,10,11,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19498 : Forces 16 158 14 [1,3,0,12,0,10,11,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19499 : Forces 16 158 14 [1,3,0,12,0,10,11,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15786 : Forces 16 158 13 [1,3,0,12,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19495⟩, True.intro⟩, step19496⟩, True.intro⟩, True.intro⟩, step19497⟩, True.intro⟩, step19498⟩, True.intro⟩, step19499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19500 : Forces 16 158 14 [1,3,0,0,12,10,11,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19501 : Forces 16 158 14 [1,3,13,0,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19502 : Forces 16 158 14 [1,3,0,13,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19503 : Forces 16 158 14 [1,3,0,0,12,10,11,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19504 : Forces 16 158 14 [1,3,0,0,12,10,11,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19505 : Forces 16 158 14 [1,3,0,0,12,10,11,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step15787 : Forces 16 158 13 [1,3,0,0,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19501⟩, step19502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19503⟩, True.intro⟩, step19504⟩, True.intro⟩, step19505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15788 : Forces 16 158 13 [1,3,0,0,0,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(148,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(445,p 0x7cf62cc96a48b520528e44f2c518828c2),(296,p 0x3e7b165cb5245a903cd24418820c2),(222,p 0x3e6b165cb5245a903cd24418820c2),(370,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step15789 : Forces 16 158 13 [1,3,0,0,0,10,11,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0xf9ec58f6287b1264b41c5a0c4d134618830c2),(430,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(108,p 0x318c26420e2c91c318818c2),(645,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step15790 : Forces 16 158 13 [1,3,0,0,0,10,11,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step9862 : Forces 16 158 12 [1,3,0,0,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15785⟩, step15786⟩, step15787⟩, True.intro⟩, True.intro⟩, step15788⟩, True.intro⟩, step15789⟩, True.intro⟩, step15790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15791 : Forces 16 158 13 [1,3,0,0,0,10,0,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15792 : Forces 16 158 13 [1,3,12,0,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19506 : Forces 16 158 14 [1,3,0,12,0,10,0,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19507 : Forces 16 158 14 [1,3,13,12,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19508 : Forces 16 158 14 [1,3,0,12,13,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19509 : Forces 16 158 14 [1,3,0,12,0,10,13,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19510 : Forces 16 158 14 [1,3,0,12,0,10,0,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step19511 : Forces 16 158 14 [1,3,0,12,0,10,0,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step15793 : Forces 16 158 13 [1,3,0,12,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19507⟩, True.intro⟩, step19508⟩, True.intro⟩, step19509⟩, True.intro⟩, True.intro⟩, step19510⟩, True.intro⟩, step19511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15794 : Forces 16 158 13 [1,3,0,0,12,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(444,p 0xf9ec59f314916a41728e612728f34618830c2),(445,p 0xf9ec5992d4916a41324e610728d2c518828c2),(222,p 0x63185ca52488e73091c318818c2)] ?_
  decide +kernel

theorem step15795 : Forces 16 158 13 [1,3,0,0,0,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(148,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(445,p 0x7cf62cc96a48b520528e44f2c518828c2),(296,p 0x3e7b165cb5245a903cd24418820c2),(222,p 0x3e6b165cb5245a903cd24418820c2),(370,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step15796 : Forces 16 158 13 [1,3,0,0,0,10,0,11,8,12,6,0,9,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15797 : Forces 16 158 13 [1,3,0,0,0,10,0,11,8,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9863 : Forces 16 158 12 [1,3,0,0,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15792⟩, step15793⟩, step15794⟩, True.intro⟩, step15795⟩, True.intro⟩, True.intro⟩, step15796⟩, True.intro⟩, step15797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9864 : Forces 16 158 12 [1,3,0,0,0,10,0,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(256,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(385,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(128,p 0xc63099e39cc2c91c318818c2),(513,p 0x318c2239ce2c91c318818c2),(128,p 0x2239ce2c91c318818c2),(257,p 0x739c2108)] ?_
  decide +kernel

theorem step9865 : Forces 16 158 12 [1,3,0,0,0,10,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4528 : Forces 16 158 11 [1,3,0,0,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9859⟩, step9860⟩, step9861⟩, True.intro⟩, step9862⟩, step9863⟩, True.intro⟩, step9864⟩, True.intro⟩, step9865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
