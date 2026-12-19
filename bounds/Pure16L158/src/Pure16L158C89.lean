import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7687 : Forces 16 158 12 [1,3,0,0,0,0,6,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7688 : Forces 16 158 12 [1,3,11,0,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step13293 : Forces 16 158 13 [1,3,0,11,0,0,6,0,9,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step13294 : Forces 16 158 13 [1,3,12,11,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step13295 : Forces 16 158 13 [1,3,0,11,12,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18048 : Forces 16 158 14 [1,3,0,11,0,12,6,0,9,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18049 : Forces 16 158 14 [1,3,13,11,0,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18050 : Forces 16 158 14 [1,3,0,11,13,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18051 : Forces 16 158 14 [1,3,0,11,0,12,6,13,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step20250 : Forces 16 158 15 [1,3,0,11,0,12,6,0,9,13,8,0,10,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step20251 : Forces 16 158 15 [1,3,14,11,0,12,6,0,9,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step20252 : Forces 16 158 15 [1,3,0,11,14,12,6,0,9,13,8,0,10,5,2] [] Required := by
  refine priced 10006 [(253,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(50,p 0x1f3d8b1ac50c624b96838a4184a0a34618830c2),(202,p 0x1f3d8b1ac50c624b948389418420a34618830c2),(354,p 0xf9ec58c628b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20253 : Forces 16 158 15 [1,3,0,11,0,12,6,14,9,13,8,0,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62c7b14318926394834618830c2),(4,p 0x7cf62c6b14318922394834518828c2),(4,p 0x1f318b1e294824418820c2),(2,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step20254 : Forces 16 158 15 [1,3,0,11,0,12,6,0,9,13,8,14,10,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step18052 : Forces 16 158 14 [1,3,0,11,0,12,6,0,9,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step20250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20251⟩, True.intro⟩, step20252⟩, True.intro⟩, True.intro⟩, step20253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18053 : Forces 16 158 14 [1,3,0,11,0,12,6,0,9,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13296 : Forces 16 158 13 [1,3,0,11,0,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18049⟩, True.intro⟩, step18050⟩, True.intro⟩, True.intro⟩, step18051⟩, True.intro⟩, step18052⟩, True.intro⟩, step18053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13297 : Forces 16 158 13 [1,3,0,11,0,0,6,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(417,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step13298 : Forces 16 158 13 [1,3,0,11,0,0,6,0,9,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(252,p 0xf9ec58f6287b125cb41cba641483c718838c2),(377,p 0xf9ec58d62863125cb41c9a239482c518828c2),(63,p 0xf9ec58d62863125ca41c99e39482c518828c2),(377,p 0x3663164c941c79a294824418820c2)] ?_
  decide +kernel

theorem step13299 : Forces 16 158 13 [1,3,0,11,0,0,6,0,9,0,8,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7689 : Forces 16 158 12 [1,3,0,11,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step13293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13294⟩, True.intro⟩, step13295⟩, step13296⟩, True.intro⟩, step13297⟩, True.intro⟩, step13298⟩, True.intro⟩, step13299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13300 : Forces 16 158 13 [1,3,0,0,11,0,6,0,9,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13301 : Forces 16 158 13 [1,3,12,0,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step13302 : Forces 16 158 13 [1,3,0,12,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18054 : Forces 16 158 14 [1,3,0,0,11,12,6,0,9,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18055 : Forces 16 158 14 [1,3,13,0,11,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18056 : Forces 16 158 14 [1,3,0,13,11,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18057 : Forces 16 158 14 [1,3,0,0,11,12,6,13,9,0,8,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18058 : Forces 16 158 14 [1,3,0,0,11,12,6,0,9,13,8,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18059 : Forces 16 158 14 [1,3,0,0,11,12,6,0,9,0,8,13,10,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step13303 : Forces 16 158 13 [1,3,0,0,11,12,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step18054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18055⟩, step18056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18057⟩, True.intro⟩, step18058⟩, True.intro⟩, step18059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13304 : Forces 16 158 13 [1,3,0,0,11,0,6,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(144,p 0xf9ec59b314916a40b51ca9262913c618830c2),(144,p 0xf9ec59b314916a40b51c992628f34518828c2),(431,p 0xf9ec59b314916a40b51c992628f2c518828c2),(144,p 0xf9ec59b314916a40a51c990628f2c518828c2),(504,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step13305 : Forces 16 158 13 [1,3,0,0,11,0,6,0,9,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(164,p 0xf9ec58f62873125cb41ca9262913c718838c2),(164,p 0xf9ec58d62863125cb41c990628f34518828c2),(492,p 0xf9ec58d62863125cb41c990628f2c518828c2),(328,p 0x631821080e63091c318818c2),(163,p 0x21080e63091c318818c2)] ?_
  decide +kernel

theorem step13306 : Forces 16 158 13 [1,3,0,0,11,0,6,0,9,0,8,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7690 : Forces 16 158 12 [1,3,0,0,11,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step13300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13301⟩, step13302⟩, True.intro⟩, step13303⟩, True.intro⟩, step13304⟩, True.intro⟩, step13305⟩, True.intro⟩, step13306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7691 : Forces 16 158 12 [1,3,0,0,0,11,6,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7692 : Forces 16 158 12 [1,3,0,0,0,0,6,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step7693 : Forces 16 158 12 [1,3,0,0,0,0,6,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 10001 [(135,p 0x1f3d8b1ec50f624b9683974d13c718838c2),(45,p 0x1f3d8b1ec50f624b9683954d13c718838c2),(586,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(225,p 0xc630890838f2cb1c318818c2),(450,p 0x318c10840f2c91c318818c2)] ?_
  decide +kernel

theorem step7694 : Forces 16 158 12 [1,3,0,0,0,0,6,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3470 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step7687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7688⟩, step7689⟩, step7690⟩, step7691⟩, True.intro⟩, step7692⟩, True.intro⟩, step7693⟩, True.intro⟩, step7694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1416 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 9999 [(11,p 0xfbe7b163d8a3ac9683974d13c718838c2),(12,p 0xfbe7b163d8a32b9683954d13c718838c2),(69,p 0xfbe7b163d8a32b9683954cf3c618830c2),(310,p 0xfbe7b163d8a32b9683954cf34618830c2),(69,p 0xfbe7b163d8a32b96839344f34618830c2),(275,p 0xfbe7b16398a32b96839344f2c518828c2),(23,p 0xfbe6b16318a2eb9483913cd2c518828c2),(379,p 0x1f318c2a890838f2c924318818c2)] ?_
  decide +kernel

theorem step1417 : Forces 16 158 10 [1,3,0,0,0,0,6,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 10002 [(118,p 0xf9ed60f6acfb6c9883974d13c718838c2),(568,p 0xf9ed60f6acdb2b94839344f34518828c2),(118,p 0xf9ed60f6accb2b94839344d2c418820c2),(137,p 0xf9ed60f6accb299283913cb24418820c2),(59,p 0xf9ed60d6accaa99283913c924418820c2),(78,p 0x1ad6954d121071e294a1c318818c2)] ?_
  decide +kernel

end Pure16L158
