import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9866 : Forces 16 158 12 [1,3,0,0,0,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step9867 : Forces 16 158 12 [1,3,11,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step15798 : Forces 16 158 13 [1,3,0,11,0,0,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step15799 : Forces 16 158 13 [1,3,12,11,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15800 : Forces 16 158 13 [1,3,0,11,12,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d492e520e4c731439882c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step19512 : Forces 16 158 14 [1,3,0,11,0,12,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19513 : Forces 16 158 14 [1,3,13,11,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19514 : Forces 16 158 14 [1,3,0,11,13,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19515 : Forces 16 158 14 [1,3,0,11,0,12,10,13,8,0,6,0,9,5,2] [] Required := by
  refine priced 51 [(3,p 0x3e7b1664c5245a902d472239482c518828c2),(2,p 0x3e7b1664b5245a9029471e39482c518828c2),(1,p 0x1b318b2e5a9229481a294824418820c2)] ?_
  decide +kernel

theorem step19516 : Forces 16 158 14 [1,3,0,11,0,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(247,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(370,p 0x7cf62c731431892e5a0e25062239482c518828c2),(124,p 0x7cf62c6b1431892e5a0e25062239482c518828c2),(617,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step19517 : Forces 16 158 14 [1,3,0,11,0,12,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step15801 : Forces 16 158 13 [1,3,0,11,0,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19513⟩, True.intro⟩, step19514⟩, True.intro⟩, True.intro⟩, step19515⟩, True.intro⟩, step19516⟩, True.intro⟩, step19517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15802 : Forces 16 158 13 [1,3,0,11,0,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(39,p 0xf9ec59f354918a40b51caa2394834518828c2),(39,p 0xf9ec59b314916a40b51c9a239482c518828c2),(742,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(39,p 0xf9ec5992d4916a40a51c99e314824418820c2),(391,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step15803 : Forces 16 158 13 [1,3,0,11,0,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 10000 [(70,p 0xf9ec58f6286b125cb41cba641483c618830c2),(699,p 0xf9ec58e62863125cb41c9a2394834518828c2),(70,p 0x7cf62c63145cb41c9a239482c518828c2),(490,p 0x21081e294a1c318818c2)] ?_
  decide +kernel

theorem step15804 : Forces 16 158 13 [1,3,0,11,0,0,10,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step9868 : Forces 16 158 12 [1,3,0,11,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15799⟩, True.intro⟩, step15800⟩, step15801⟩, True.intro⟩, step15802⟩, True.intro⟩, step15803⟩, True.intro⟩, step15804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15805 : Forces 16 158 13 [1,3,0,0,11,0,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step15806 : Forces 16 158 13 [1,3,12,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step15807 : Forces 16 158 13 [1,3,0,12,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xf9ec5992d492e520e4c731439882c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step19518 : Forces 16 158 14 [1,3,0,0,11,12,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19519 : Forces 16 158 14 [1,3,13,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19520 : Forces 16 158 14 [1,3,0,13,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19521 : Forces 16 158 14 [1,3,0,0,11,12,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step19522 : Forces 16 158 14 [1,3,0,0,11,12,10,0,8,13,6,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step19523 : Forces 16 158 14 [1,3,0,0,11,12,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step15808 : Forces 16 158 13 [1,3,0,0,11,12,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19519⟩, step19520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19521⟩, True.intro⟩, step19522⟩, True.intro⟩, step19523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15809 : Forces 16 158 13 [1,3,0,0,11,0,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 9999 [(196,p 0xf9ec59b314916a40b51c992628f2c518828c2),(588,p 0xf9ec5992d4916a40b51c990628f2c518828c2),(196,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(196,p 0x3663165ca52478c62891c318818c2),(197,p 0x18c60b52878c62891c318818c2)] ?_
  decide +kernel

theorem step15810 : Forces 16 158 13 [1,3,0,0,11,0,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(513,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(256,p 0xf9ec58d62863125cb41c990628f2c518828c2),(513,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step15811 : Forces 16 158 13 [1,3,0,0,11,0,10,0,8,0,6,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step9869 : Forces 16 158 12 [1,3,0,0,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15806⟩, step15807⟩, True.intro⟩, step15808⟩, True.intro⟩, step15809⟩, True.intro⟩, step15810⟩, True.intro⟩, step15811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15812 : Forces 16 158 13 [1,3,0,0,0,11,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15813 : Forces 16 158 13 [1,3,12,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step19524 : Forces 16 158 14 [1,3,0,12,0,11,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19525 : Forces 16 158 14 [1,3,13,12,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19526 : Forces 16 158 14 [1,3,0,12,13,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19527 : Forces 16 158 14 [1,3,0,12,0,11,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19528 : Forces 16 158 14 [1,3,0,12,0,11,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19529 : Forces 16 158 14 [1,3,0,12,0,11,10,0,8,0,6,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15814 : Forces 16 158 13 [1,3,0,12,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19525⟩, True.intro⟩, step19526⟩, True.intro⟩, True.intro⟩, step19527⟩, True.intro⟩, step19528⟩, True.intro⟩, step19529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19530 : Forces 16 158 14 [1,3,0,0,12,11,10,0,8,0,6,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19531 : Forces 16 158 14 [1,3,13,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step19532 : Forces 16 158 14 [1,3,0,13,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19533 : Forces 16 158 14 [1,3,0,0,12,11,10,13,8,0,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19534 : Forces 16 158 14 [1,3,0,0,12,11,10,0,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19535 : Forces 16 158 14 [1,3,0,0,12,11,10,0,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step15815 : Forces 16 158 13 [1,3,0,0,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step19530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19531⟩, step19532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19533⟩, True.intro⟩, step19534⟩, True.intro⟩, step19535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15816 : Forces 16 158 13 [1,3,0,0,0,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(148,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(445,p 0x7cf62cc96a48b520528e44f2c518828c2),(296,p 0x3e7b165cb5245a903cd24418820c2),(222,p 0x3e6b165cb5245a903cd24418820c2),(370,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step15817 : Forces 16 158 13 [1,3,0,0,0,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine priced 9999 [(215,p 0xf9ec58f6287b1264b41c5a0c4d134618830c2),(430,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(108,p 0x318c26420e2c91c318818c2),(645,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step15818 : Forces 16 158 13 [1,3,0,0,0,11,10,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step9870 : Forces 16 158 12 [1,3,0,0,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step15812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15813⟩, step15814⟩, step15815⟩, True.intro⟩, True.intro⟩, step15816⟩, True.intro⟩, step15817⟩, True.intro⟩, step15818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9871 : Forces 16 158 12 [1,3,0,0,0,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine priced 10000 [(844,p 0x1f3d8b325a922d4816a39344f2c518828c2),(253,p 0xf9ec5992d4916a41344b24418820c2),(127,p 0xc630b94a48d2c91c318818c2),(42,p 0xb94a48d2c91c318818c2),(126,p 0x14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step9872 : Forces 16 158 12 [1,3,0,0,0,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine priced 9999 [(147,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(637,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(49,p 0xc630990838f2c91c318818c2),(442,p 0x318c10840f2c91c318818c2),(49,p 0x10840d2c91c318818c2),(441,p 0x1a59218c6)] ?_
  decide +kernel

theorem step9873 : Forces 16 158 12 [1,3,0,0,0,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4529 : Forces 16 158 11 [1,3,0,0,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step9866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9867⟩, step9868⟩, step9869⟩, step9870⟩, True.intro⟩, step9871⟩, True.intro⟩, step9872⟩, True.intro⟩, step9873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4530 : Forces 16 158 11 [1,3,0,0,0,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine priced 51 [(1,p 0x3e7b167cd52462905d74d134618830c2),(3,p 0x3e7b1664b5245a9055344d2c518828c2),(1,p 0x3e7b1664b5245a905533cd2c518828c2),(1,p 0x5a943cd2c91c318818c2)] ?_
  decide +kernel

theorem step4531 : Forces 16 158 11 [1,3,0,0,0,0,0,0,8,10,6,0,9,5,2] [] Required := by
  refine collision 9 11 12 15 16 ?_
  decide +kernel

theorem step4532 : Forces 16 158 11 [1,3,0,0,0,0,0,0,8,0,6,10,9,5,2] [] Required := by
  refine collision 10 12 12 15 16 ?_
  decide +kernel

theorem step819 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f7cf62c7b146575d544f34618830c2),(185,p 0x3e63185d544d2c91c318818c2),(185,p 0x3e63184d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step820 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,0,6,8,0,5,2] [] Required := by
  refine priced 10000 [(76,p 0x1f3dac1ed59f6575534cf34518828c2),(764,p 0x1f3dac1ed59b65755344f34518828c2),(76,p 0x1f3dac1ed59b65755344b24418820c2),(76,p 0x1f3dac1ed5996574d33cb24418820c2),(77,p 0x1525291e318c1c318818c2)] ?_
  decide +kernel

theorem step1719 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,0,6,0,8,5,2] [9] Required := by
  refine priced 118 [(4,p 0xf9ec59f6575d54cf34618830c2),(4,p 0xf9ec59b65755344f34518828c2),(4,p 0xf98c5975d54d13cb24418820c2),(2,p 0x18c6154d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step1720 : Forces 16 158 10 [1,3,9,0,0,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 14 13 ?_
  decide +kernel

theorem step1721 : Forces 16 158 10 [1,3,0,9,0,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10006 [(313,p 0x7cf62cfb2baeaa2394834618830c2),(625,p 0x7cf62ccaebaa99e39482c518828c2),(104,p 0x6cc62cbae9a289a294824418820c2),(208,p 0xaa689e318c)] ?_
  decide +kernel

theorem step1722 : Forces 16 158 10 [1,3,0,0,9,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(567,p 0x7cf62cfb2bae992628f34618830c2),(284,p 0x7cf62ccaebaa990628d2c518828c2),(71,p 0xc630baa9a278c62891c318818c2),(142,p 0xaa689e318c1c318818c2),(284,p 0x94a439ce)] ?_
  decide +kernel

theorem step4533 : Forces 16 158 11 [1,3,0,0,0,9,0,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cfb2bae51cc4cf34618830c2),(4,p 0x7cf62cdb2baa49cc44f34518828c2),(4,p 0x7cc62cbaeaa641cc3cb24418820c2),(2,p 0x318c2a9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4534 : Forces 16 158 11 [1,3,10,0,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step9874 : Forces 16 158 12 [1,3,0,10,0,9,0,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95d728e626394834618830c2),(4,p 0x3e7b166d95d524e622394834518828c2),(4,p 0x3e63165d755320e61e294824418820c2),(2,p 0x631855344739c294a1c318818c2)] ?_
  decide +kernel

theorem step9875 : Forces 16 158 12 [1,3,11,10,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9876 : Forces 16 158 12 [1,3,0,10,11,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(31,p 0x1f3d8b3ecaeb94730939441c83c718838c2),(290,p 0x1f3d8b3ecaeb94730939439c834618830c2),(31,p 0x1f3d8b36caea92730939439c834618830c2),(474,p 0x1f3d8b36caea92730839439c834518828c2),(30,p 0x1f3d8b32baea92730839439c834518828c2),(107,p 0xba69a239cc24418820c2)] ?_
  decide +kernel

theorem step15819 : Forces 16 158 13 [1,3,0,10,0,9,11,0,0,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ecae5a0e290626394834618830c2),(4,p 0x1f3d8b36cae520e250622394834518828c2),(4,p 0x1f318b2ebaa4a0e21061e294824418820c2),(2,p 0x18c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step15820 : Forces 16 158 13 [1,3,12,10,0,9,11,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15821 : Forces 16 158 13 [1,3,0,10,12,9,11,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10006 [(149,p 0xf9ec59f6572d0714830941442083c718838c2),(150,p 0x7cf62cdb2b96838a4184a0a34618830c2),(447,p 0x7cf62cdb2b948389418420a34518828c2),(150,p 0x7cf62cdaeb948389418420a34518828c2)] ?_
  decide +kernel

theorem step15822 : Forces 16 158 13 [1,3,0,10,0,9,11,12,0,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59b5cb4a0524e25262239482c518828c2),(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step21174 : Forces 16 158 15 [1,3,0,10,0,9,11,0,12,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21175 : Forces 16 158 15 [1,3,14,10,0,9,11,0,12,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cf62cc96a497250712830f18a40a51852882942),(834,p 0x19318b2e52924c841c314a),(833,p 0x318c16a508420294a)] ?_
  decide +kernel

theorem step21176 : Forces 16 158 15 [1,3,0,10,14,9,11,0,12,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step21177 : Forces 16 158 15 [1,3,0,10,0,9,11,14,12,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a922d481e39482c518828c2),(2,p 0x5294)] ?_
  decide +kernel

theorem step21178 : Forces 16 158 15 [1,3,0,10,0,9,11,0,12,14,6,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step21179 : Forces 16 158 15 [1,3,0,10,0,9,11,0,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step19536 : Forces 16 158 14 [1,3,0,10,0,9,11,0,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21175⟩, True.intro⟩, step21176⟩, True.intro⟩, True.intro⟩, step21177⟩, True.intro⟩, step21178⟩, True.intro⟩, step21179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15823 : Forces 16 158 13 [1,3,0,10,0,9,11,0,12,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19536
  decide +kernel

theorem step15824 : Forces 16 158 13 [1,3,0,10,0,9,11,0,0,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(577,p 0xf9ec58f628cae5a0e290622394834618830c2),(192,p 0xf9ec58f628cae5a0e250622394834518828c2),(385,p 0x4c8420294a1c318818c2),(577,p 0x264210)] ?_
  decide +kernel

theorem step15825 : Forces 16 158 13 [1,3,0,10,0,9,11,0,0,0,6,12,8,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step9877 : Forces 16 158 12 [1,3,0,10,0,9,11,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15820⟩, True.intro⟩, step15821⟩, True.intro⟩, True.intro⟩, step15822⟩, step15823⟩, step15824⟩, True.intro⟩, step15825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9878 : Forces 16 158 12 [1,3,0,10,0,9,0,11,0,0,6,0,8,5,2] [] Required := by
  refine priced 10004 [(244,p 0x1f3d8b3ec96941728e622414834618830c2),(244,p 0x1f3d8b36b96941524e622394834518828c2),(488,p 0x1f3d8b32b96941324e61e31482c518828c2),(244,p 0xa92948739c18c6),(731,p 0x5494a439ce)] ?_
  decide +kernel

theorem step15826 : Forces 16 158 13 [1,3,0,10,0,9,0,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15827 : Forces 16 158 13 [1,3,12,10,0,9,0,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15828 : Forces 16 158 13 [1,3,0,10,12,9,0,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step21180 : Forces 16 158 15 [1,3,0,10,0,9,12,0,11,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21181 : Forces 16 158 15 [1,3,14,10,0,9,12,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cf62cc96a497250712830f18a40a51852882942),(834,p 0x19318b2e52924c841c314a),(833,p 0x318c16a508420294a)] ?_
  decide +kernel

theorem step21182 : Forces 16 158 15 [1,3,0,10,14,9,12,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step21183 : Forces 16 158 15 [1,3,0,10,0,9,12,14,11,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a922d481e39482c518828c2),(2,p 0x5294)] ?_
  decide +kernel

theorem step21184 : Forces 16 158 15 [1,3,0,10,0,9,12,0,11,14,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step21185 : Forces 16 158 15 [1,3,0,10,0,9,12,0,11,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19537 : Forces 16 158 14 [1,3,0,10,0,9,12,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21181⟩, True.intro⟩, step21182⟩, True.intro⟩, True.intro⟩, step21183⟩, True.intro⟩, step21184⟩, True.intro⟩, step21185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15829 : Forces 16 158 13 [1,3,0,10,0,9,12,0,11,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19537
  decide +kernel

theorem step21186 : Forces 16 158 15 [1,3,0,10,0,9,0,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step21187 : Forces 16 158 15 [1,3,14,10,0,9,0,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62cc96a48b520a9273111ca40c51862883142),(1111,p 0xf9ac5972d4914a41320e61a3148),(741,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step21188 : Forces 16 158 15 [1,3,0,10,14,9,0,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step21189 : Forces 16 158 15 [1,3,0,10,0,9,14,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step21190 : Forces 16 158 15 [1,3,0,10,0,9,0,12,11,14,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0x3e7b163d8a18c49728e622394834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step21191 : Forces 16 158 15 [1,3,0,10,0,9,0,12,11,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19538 : Forces 16 158 14 [1,3,0,10,0,9,0,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21187⟩, True.intro⟩, step21188⟩, True.intro⟩, step21189⟩, True.intro⟩, True.intro⟩, step21190⟩, True.intro⟩, step21191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15830 : Forces 16 158 13 [1,3,0,10,0,9,0,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19538
  decide +kernel

theorem step15831 : Forces 16 158 13 [1,3,0,10,0,9,0,0,11,12,6,0,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15832 : Forces 16 158 13 [1,3,0,10,0,9,0,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9879 : Forces 16 158 12 [1,3,0,10,0,9,0,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15827⟩, True.intro⟩, step15828⟩, True.intro⟩, step15829⟩, step15830⟩, True.intro⟩, step15831⟩, True.intro⟩, step15832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9880 : Forces 16 158 12 [1,3,0,10,0,9,0,0,0,11,6,0,8,5,2] [] Required := by
  refine priced 9999 [(769,p 0x1f3d8b1ec5195d728e622394834618830c2),(257,p 0x9a239ce1c318818c2),(512,p 0x94a439ce)] ?_
  decide +kernel

theorem step9881 : Forces 16 158 12 [1,3,0,10,0,9,0,0,0,0,6,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95d728e626394834618830c2),(4,p 0x6d95d524e622394834518828c2),(4,p 0x5d755320e61e294824418820c2),(2,p 0x55344739c294a1c318818c2)] ?_
  decide +kernel

theorem step4535 : Forces 16 158 11 [1,3,0,10,0,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step9874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9875⟩, True.intro⟩, step9876⟩, True.intro⟩, step9877⟩, step9878⟩, step9879⟩, step9880⟩, True.intro⟩, step9881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4536 : Forces 16 158 11 [1,3,0,0,10,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9998 [(385,p 0x3e7b167d95d728e612728f34618830c2),(384,p 0x3e7b167d95d524e612728f34618830c2),(769,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step9882 : Forces 16 158 12 [1,3,0,0,0,9,10,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41c520c4cf34618830c2),(4,p 0x3e7b166d95ca41c4a0c44f34518828c2),(4,p 0x3e63165d754941c420c3cb24418820c2),(2,p 0xc630aa642102c91c318818c2)] ?_
  decide +kernel

theorem step9883 : Forces 16 158 12 [1,3,11,0,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step15833 : Forces 16 158 13 [1,3,0,11,0,9,10,0,0,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ecae5a0e290626394834618830c2),(4,p 0x1f3d8b36cae520e250622394834518828c2),(4,p 0x1f318b2ebaa4a0e21061e294824418820c2),(2,p 0x18c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step15834 : Forces 16 158 13 [1,3,12,11,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15835 : Forces 16 158 13 [1,3,0,11,12,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10006 [(149,p 0xf9ec59f6572d0714830941442083c718838c2),(150,p 0x7cf62cdb2b96838a4184a0a34618830c2),(447,p 0x7cf62cdb2b948389418420a34518828c2),(150,p 0x7cf62cdaeb948389418420a34518828c2)] ?_
  decide +kernel

theorem step15836 : Forces 16 158 13 [1,3,0,11,0,9,10,12,0,0,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59b5cb4a0524e25262239482c518828c2),(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step21192 : Forces 16 158 15 [1,3,0,11,0,9,10,0,12,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21193 : Forces 16 158 15 [1,3,14,11,0,9,10,0,12,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step21194 : Forces 16 158 15 [1,3,0,11,14,9,10,0,12,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24918 : Forces 16 158 17 [1,3,0,11,0,9,10,14,12,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step24919 : Forces 16 158 17 [1,3,16,11,0,9,10,14,12,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step24920 : Forces 16 158 17 [1,3,0,11,16,9,10,14,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step25880 : Forces 16 158 18 [1,3,0,11,0,9,10,14,12,16,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25881 : Forces 16 158 18 [1,3,17,11,0,9,10,14,12,16,6,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 28 ?_
  decide +kernel

theorem step25882 : Forces 16 158 18 [1,3,0,11,17,9,10,14,12,16,6,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 28 ?_
  decide +kernel

theorem step25883 : Forces 16 158 18 [1,3,0,11,0,9,10,14,12,16,6,17,8,5,2] [] Required := by
  refine collision 6 9 10 14 36 ?_
  decide +kernel

theorem step24921 : Forces 16 158 17 [1,3,0,11,0,9,10,14,12,16,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25881⟩, True.intro⟩, step25882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24922 : Forces 16 158 17 [1,3,0,11,0,9,10,14,12,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step23122 : Forces 16 158 16 [1,3,0,11,0,9,10,14,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24919⟩, True.intro⟩, step24920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24921⟩, True.intro⟩, step24922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21195 : Forces 16 158 15 [1,3,0,11,0,9,10,14,12,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23122
  decide +kernel

theorem step21196 : Forces 16 158 15 [1,3,0,11,0,9,10,0,12,14,6,0,8,5,2] [] Required := by
  refine priced 10002 [(714,p 0x7cf62c7b1431892e5a0e290622394834618830c2),(80,p 0x3e7b16318a2a4a0e21061e314824418820c2),(317,p 0x8420294a1c318818c2),(635,p 0x4210)] ?_
  decide +kernel

theorem step21197 : Forces 16 158 15 [1,3,0,11,0,9,10,0,12,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19539 : Forces 16 158 14 [1,3,0,11,0,9,10,0,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21193⟩, True.intro⟩, step21194⟩, True.intro⟩, True.intro⟩, step21195⟩, True.intro⟩, step21196⟩, True.intro⟩, step21197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15837 : Forces 16 158 13 [1,3,0,11,0,9,10,0,12,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19539
  decide +kernel

theorem step15838 : Forces 16 158 13 [1,3,0,11,0,9,10,0,0,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(577,p 0xf9ec58f628cae5a0e290622394834618830c2),(192,p 0xf9ec58f628cae5a0e250622394834518828c2),(385,p 0x4c8420294a1c318818c2),(577,p 0x264210)] ?_
  decide +kernel

theorem step15839 : Forces 16 158 13 [1,3,0,11,0,9,10,0,0,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ecae5a0e290626394834618830c2),(4,p 0x36cae520e250622394834518828c2),(4,p 0x2ebaa4a0e21061e294824418820c2),(2,p 0x154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step9884 : Forces 16 158 12 [1,3,0,11,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15834⟩, True.intro⟩, step15835⟩, True.intro⟩, True.intro⟩, step15836⟩, step15837⟩, step15838⟩, True.intro⟩, step15839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9885 : Forces 16 158 12 [1,3,0,0,11,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(606,p 0x1f3d8b3ecae5a0e250612828f34618830c2),(152,p 0x1f3d8b32bae4a0e250610828f2c518828c2),(151,p 0xd98c597553250710830b1c318818c2),(303,p 0xc630ba689083891c318818c2)] ?_
  decide +kernel

theorem step9886 : Forces 16 158 12 [1,3,0,0,0,9,10,11,0,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(122,p 0x1f3d8b3ec96940b49c5a4c4d134618830c2),(122,p 0x1f3d8b36b96940a49c4a4c44f2c518828c2),(244,p 0x1f3d8b32b96940a49c4a4c44f2c518828c2),(488,p 0x1f3d8b32b96940a49c4a4c44f2c418820c2),(609,p 0x318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step15840 : Forces 16 158 13 [1,3,0,0,0,9,10,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15841 : Forces 16 158 13 [1,3,12,0,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step21198 : Forces 16 158 15 [1,3,0,12,0,9,10,0,11,0,6,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step21199 : Forces 16 158 15 [1,3,14,12,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a508420294a)] ?_
  decide +kernel

theorem step21200 : Forces 16 158 15 [1,3,0,12,14,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7cf62cf9ea4972d0714830941442083c718838c2),(209,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(416,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step24923 : Forces 16 158 17 [1,3,0,12,0,9,10,14,11,0,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step24924 : Forces 16 158 17 [1,3,16,12,0,9,10,14,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step24925 : Forces 16 158 17 [1,3,0,12,16,9,10,14,11,0,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step24926 : Forces 16 158 17 [1,3,0,12,0,9,10,14,11,16,6,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step24927 : Forces 16 158 17 [1,3,0,12,0,9,10,14,11,0,6,16,8,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step23123 : Forces 16 158 16 [1,3,0,12,0,9,10,14,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24924⟩, True.intro⟩, step24925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24926⟩, True.intro⟩, step24927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21201 : Forces 16 158 15 [1,3,0,12,0,9,10,14,11,0,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23123
  decide +kernel

theorem step24928 : Forces 16 158 17 [1,3,0,12,0,9,10,0,11,14,6,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24929 : Forces 16 158 17 [1,3,16,12,0,9,10,0,11,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step24930 : Forces 16 158 17 [1,3,0,12,16,9,10,0,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step25884 : Forces 16 158 18 [1,3,0,12,0,9,10,16,11,14,6,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step25885 : Forces 16 158 18 [1,3,17,12,0,9,10,16,11,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step25886 : Forces 16 158 18 [1,3,0,12,17,9,10,16,11,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step25887 : Forces 16 158 18 [1,3,0,12,0,9,10,16,11,14,6,17,8,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step24931 : Forces 16 158 17 [1,3,0,12,0,9,10,16,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step25884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25885⟩, True.intro⟩, step25886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24932 : Forces 16 158 17 [1,3,0,12,0,9,10,0,11,14,6,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step23124 : Forces 16 158 16 [1,3,0,12,0,9,10,0,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step24928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24929⟩, True.intro⟩, step24930⟩, True.intro⟩, True.intro⟩, step24931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21202 : Forces 16 158 15 [1,3,0,12,0,9,10,0,11,14,6,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step23124
  decide +kernel

theorem step21203 : Forces 16 158 15 [1,3,0,12,0,9,10,0,11,0,6,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19540 : Forces 16 158 14 [1,3,0,12,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step21198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21199⟩, True.intro⟩, step21200⟩, True.intro⟩, True.intro⟩, step21201⟩, True.intro⟩, step21202⟩, True.intro⟩, step21203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15842 : Forces 16 158 13 [1,3,0,12,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step19540
  decide +kernel

theorem step15843 : Forces 16 158 13 [1,3,0,0,12,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(222,p 0xf9ec59f31492e5a0e290612828f34618830c2),(667,p 0xf9ec59b2d492e520e250610828f2c518828c2),(444,p 0x63182d4a1084091c318818c2)] ?_
  decide +kernel

theorem step15844 : Forces 16 158 13 [1,3,0,0,0,9,10,12,11,0,6,0,8,5,2] [] Required := by
  refine priced 9999 [(211,p 0xf9ec59f354916a40b51c5a8c4d134618830c2),(540,p 0x7cf62cc96a48b520528e44f2c518828c2),(188,p 0x3e7b1664b5245a903cd24418820c2),(493,p 0xc6305a942c91c318818c2),(23,p 0x2108)] ?_
  decide +kernel

theorem step15845 : Forces 16 158 13 [1,3,0,0,0,9,10,0,11,12,6,0,8,5,2] [] Required := by
  refine priced 9999 [(215,p 0xf9ec58f6287b1264b41c5a0c4d134618830c2),(430,p 0xf9ec58f62863125cb41c520c4cf34618830c2),(108,p 0x318c26420e2c91c318818c2),(645,p 0xc63042102c91c318818c2)] ?_
  decide +kernel

theorem step15846 : Forces 16 158 13 [1,3,0,0,0,9,10,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step9887 : Forces 16 158 12 [1,3,0,0,0,9,10,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step15840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15841⟩, step15842⟩, step15843⟩, True.intro⟩, True.intro⟩, step15844⟩, True.intro⟩, step15845⟩, True.intro⟩, step15846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9888 : Forces 16 158 12 [1,3,0,0,0,9,10,0,0,11,6,0,8,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec5195cb41c520c4cf34618830c2),(180,p 0x1f3d8b1ec5195cb41c520c44f2c518828c2),(180,p 0xc630aa2420e2c91c318818c2),(450,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step9889 : Forces 16 158 12 [1,3,0,0,0,9,10,0,0,0,6,11,8,5,2] [] Required := by
  refine collision 5 7 11 13 19 ?_
  decide +kernel

theorem step4537 : Forces 16 158 11 [1,3,0,0,0,9,10,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step9882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9883⟩, step9884⟩, step9885⟩, True.intro⟩, True.intro⟩, step9886⟩, step9887⟩, step9888⟩, True.intro⟩, step9889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
