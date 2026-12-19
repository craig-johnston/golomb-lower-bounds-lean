import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2472 : Forces 16 158 11 [1,3,0,0,0,0,0,0,5,0,9,0,7,6,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4975d54cf34618830c2),(4,p 0x7cf62cd98a49755344f34518828c2),(4,p 0x7cc62cb96a4954d13cb24418820c2),(2,p 0x318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step2473 : Forces 16 158 11 [1,3,10,0,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step2474 : Forces 16 158 11 [1,3,0,10,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(182,p 0x3e7b167cf524caeba641483c618830c2),(727,p 0x3e7b1664b524baa99e39482c518828c2),(182,p 0x6b185cb5249a279a294824418820c2)] ?_
  decide +kernel

theorem step5923 : Forces 16 158 12 [1,3,0,0,10,0,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step5924 : Forces 16 158 12 [1,3,11,0,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step5925 : Forces 16 158 12 [1,3,0,11,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(147,p 0x1f3d8b3e62925d7549314398834618830c2),(73,p 0x1f3d8b3662925d7549314398834618830c2),(586,p 0x1f3d8b3662925d54c8314398834518828c2),(73,p 0x1f3d8b3262925d54c8314398834518828c2),(110,p 0x18c6172d492a99e318a2c418820c2)] ?_
  decide +kernel

theorem step5926 : Forces 16 158 12 [1,3,0,0,10,11,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 98 [(2,p 0x1f3d8b3e6a925d728e612728f34618830c2),(1,p 0x1f3d8b3662925d524e612728f34618830c2),(3,p 0x1f3d8b3662925d524e612728f34518828c2),(2,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step11291 : Forces 16 158 13 [1,3,0,0,10,0,11,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11292 : Forces 16 158 13 [1,3,12,0,10,0,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step11293 : Forces 16 158 13 [1,3,0,12,10,0,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step11294 : Forces 16 158 13 [1,3,0,0,10,12,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0xf9ec59d35492e5a0e250612828f34618830c2),(1,p 0xf9ec59b31492e520e250612828f34518828c2),(1,p 0x18c61529491284091c318818c2)] ?_
  decide +kernel

theorem step11295 : Forces 16 158 13 [1,3,0,0,10,0,11,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec599314916a40a51c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step11296 : Forces 16 158 13 [1,3,0,0,10,0,11,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 9999 [(380,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(379,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(127,p 0x6b184c841c78c628b24318818c2),(253,p 0x6b184c841c78c628b1c318818c2),(127,p 0x63184c841c78c628b1c318818c2),(126,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11297 : Forces 16 158 13 [1,3,0,0,10,0,11,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5927 : Forces 16 158 12 [1,3,0,0,10,0,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step11291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11292⟩, step11293⟩, True.intro⟩, step11294⟩, True.intro⟩, step11295⟩, True.intro⟩, step11296⟩, True.intro⟩, step11297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5928 : Forces 16 158 12 [1,3,0,0,10,0,0,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 73 [(1,p 0x1f3d8b3662922d482ea92628f34618830c2),(1,p 0x1f3d8b3662922d482e992628f34518828c2),(1,p 0x1f3d8b3262922d482a992628d2c518828c2),(3,p 0x1f3d8b3262922d482a990628d2c518828c2),(1,p 0x1f3d8b325a922d482a990628d2c518828c2),(2,p 0x18c61729491e68c628b1c318818c2)] ?_
  decide +kernel

theorem step5929 : Forces 16 158 12 [1,3,0,0,10,0,0,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 9997 [(526,p 0x1f3d8b1ec50f624caea92628f34618830c2),(1053,p 0xc63099e68c628b1c318818c2),(526,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step5930 : Forces 16 158 12 [1,3,0,0,10,0,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step2475 : Forces 16 158 11 [1,3,0,0,10,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step5923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5924⟩, step5925⟩, True.intro⟩, step5926⟩, step5927⟩, step5928⟩, True.intro⟩, step5929⟩, True.intro⟩, step5930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5931 : Forces 16 158 12 [1,3,0,0,0,10,0,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step5932 : Forces 16 158 12 [1,3,11,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step11298 : Forces 16 158 13 [1,3,0,11,0,10,0,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step11299 : Forces 16 158 13 [1,3,12,11,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step11300 : Forces 16 158 13 [1,3,0,11,12,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10005 [(435,p 0xf9ec59f31492eb94730939439c834618830c2),(217,p 0xf9ec59b31492ea92730839439c834618830c2),(218,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step19736 : Forces 16 158 15 [1,3,0,11,0,10,12,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19737 : Forces 16 158 15 [1,3,14,11,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x7cf62cc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step19738 : Forces 16 158 15 [1,3,0,11,14,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 34 [(1,p 0x7cf62cf9ea4972d071683094144a083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2),(1,p 0x1f398b2e5a925c941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step19739 : Forces 16 158 15 [1,3,0,11,0,10,12,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf98a48b5205a8e2d4626414834618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(848,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xb528294a1c318818c2)] ?_
  decide +kernel

theorem step19740 : Forces 16 158 15 [1,3,0,11,0,10,12,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(666,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step19741 : Forces 16 158 15 [1,3,0,11,0,10,12,0,5,0,9,14,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step16931 : Forces 16 158 14 [1,3,0,11,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step19736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19737⟩, True.intro⟩, step19738⟩, True.intro⟩, True.intro⟩, step19739⟩, True.intro⟩, step19740⟩, True.intro⟩, step19741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11301 : Forces 16 158 13 [1,3,0,11,0,10,12,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step16931
  decide +kernel

theorem step11302 : Forces 16 158 13 [1,3,0,11,0,10,0,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10002 [(667,p 0xf9ec59b314916a41524e622394834518828c2),(222,p 0xf9ac5972d4916a41324e61e314824418820c2),(222,p 0xf9ac5972d4916a41320e61a314824418820c2),(667,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step11303 : Forces 16 158 13 [1,3,0,11,0,10,0,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 10005 [(167,p 0xf9ec58f6287b126572ce626394834618830c2),(500,p 0xf9ec58f62863125d728e626394834618830c2),(333,p 0x18c6133c7398294a1c318818c2),(333,p 0x631844739c294a1c318818c2),(167,p 0x39ce)] ?_
  decide +kernel

theorem step11304 : Forces 16 158 13 [1,3,0,11,0,10,0,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step5933 : Forces 16 158 12 [1,3,0,11,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step11298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11299⟩, True.intro⟩, step11300⟩, True.intro⟩, step11301⟩, step11302⟩, True.intro⟩, step11303⟩, True.intro⟩, step11304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5934 : Forces 16 158 12 [1,3,0,0,11,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 98 [(2,p 0x1f3d8b3e6a925d728e612728f34618830c2),(1,p 0x1f3d8b3662925d524e612728f34618830c2),(3,p 0x1f3d8b3662925d524e612728f34518828c2),(2,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step11305 : Forces 16 158 13 [1,3,0,0,0,10,11,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11306 : Forces 16 158 13 [1,3,12,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step19742 : Forces 16 158 15 [1,3,0,12,0,10,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19743 : Forces 16 158 15 [1,3,14,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x7cf62cc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step19744 : Forces 16 158 15 [1,3,0,12,14,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19745 : Forces 16 158 15 [1,3,0,12,0,10,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf98a48b5205a8e2d4626414834618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(848,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xb528294a1c318818c2)] ?_
  decide +kernel

theorem step19746 : Forces 16 158 15 [1,3,0,12,0,10,11,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(666,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step19747 : Forces 16 158 15 [1,3,0,12,0,10,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step16932 : Forces 16 158 14 [1,3,0,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step19742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19743⟩, True.intro⟩, step19744⟩, True.intro⟩, True.intro⟩, step19745⟩, True.intro⟩, step19746⟩, True.intro⟩, step19747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11307 : Forces 16 158 13 [1,3,0,12,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step16932
  decide +kernel

theorem step19748 : Forces 16 158 15 [1,3,0,0,12,10,11,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19749 : Forces 16 158 15 [1,3,14,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x3e7b1664b524a92838941878a41852082902),(1,p 0x1f358b2e5a924c941c58841842082102),(4,p 0xc630a94a4894202108),(1,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step19750 : Forces 16 158 15 [1,3,0,14,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19751 : Forces 16 158 15 [1,3,0,0,12,10,11,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(152,p 0x7cf62cf9ea48c5205a8e2d4614a2933c718838c2),(75,p 0x3e7b167cf52462902d4716a3113c618830c2),(76,p 0x1f3d8b3662922d4814a38f34518828c2),(530,p 0x1f3d8b3262922d4814a38f2c518828c2),(1212,p 0x18c6)] ?_
  decide +kernel

theorem step19752 : Forces 16 158 15 [1,3,0,0,12,10,11,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10007 [(417,p 0x7cf62c7b143d89325a0e2d061482933c718838c2),(139,p 0x7cf62c7b143d892e5a0e290612828f34618830c2),(694,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step19753 : Forces 16 158 15 [1,3,0,0,12,10,11,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step16933 : Forces 16 158 14 [1,3,0,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step19748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19749⟩, step19750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19751⟩, True.intro⟩, step19752⟩, True.intro⟩, step19753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11308 : Forces 16 158 13 [1,3,0,0,12,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step16933
  decide +kernel

theorem step11309 : Forces 16 158 13 [1,3,0,0,0,10,11,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(250,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(250,p 0x3e7b165cb5245a9044d2c418820c2),(250,p 0x3e6b165cb52452903cd24418820c2),(417,p 0x3e63165cb52452903cb24418820c2),(166,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step11310 : Forces 16 158 13 [1,3,0,0,0,10,11,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step11311 : Forces 16 158 13 [1,3,0,0,0,10,11,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step5935 : Forces 16 158 12 [1,3,0,0,0,10,11,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step11305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11306⟩, step11307⟩, step11308⟩, True.intro⟩, True.intro⟩, step11309⟩, True.intro⟩, step11310⟩, True.intro⟩, step11311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5936 : Forces 16 158 12 [1,3,0,0,0,10,0,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 10000 [(154,p 0x1f3d8b3e6a9231482e51cc4cf34618830c2),(155,p 0x1f3d8b3662922d482e51cc4cf34618830c2),(185,p 0x1f3d8b3662922d482a49cc44f34518828c2),(185,p 0x1f3d8b2e5a922d482649cc3cd2c418820c2),(185,p 0x1f358b2e5a922d482649cc3cd2c418820c2),(185,p 0x1f358b2e5a922d482649cc3cd24418820c2),(247,p 0x631854a52439ce3491c318818c2)] ?_
  decide +kernel

theorem step5937 : Forces 16 158 12 [1,3,0,0,0,10,0,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 10002 [(351,p 0x1f3d8b1ec50d624bae59cc4cf34618830c2),(351,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(87,p 0x6cc62caa641cc34b24418820c2),(88,p 0xc63089e39cc2c91c318818c2),(176,p 0x318c2239ce2c91c318818c2),(87,p 0x88e73891c318818c2)] ?_
  decide +kernel

theorem step5938 : Forces 16 158 12 [1,3,0,0,0,10,0,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step2476 : Forces 16 158 11 [1,3,0,0,0,10,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step5931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5932⟩, step5933⟩, step5934⟩, True.intro⟩, step5935⟩, step5936⟩, True.intro⟩, step5937⟩, True.intro⟩, step5938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5939 : Forces 16 158 12 [1,3,0,0,0,0,10,0,5,0,9,0,7,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5940 : Forces 16 158 12 [1,3,11,0,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step5941 : Forces 16 158 12 [1,3,0,11,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step11312 : Forces 16 158 13 [1,3,0,0,11,0,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step11313 : Forces 16 158 13 [1,3,12,0,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step11314 : Forces 16 158 13 [1,3,0,12,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step19754 : Forces 16 158 15 [1,3,0,0,11,12,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19755 : Forces 16 158 15 [1,3,14,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x3e7b1664b524a92838941878a41852082902),(1,p 0x1f358b2e5a924c941c58841842082102),(4,p 0xc630a94a4894202108),(1,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step19756 : Forces 16 158 15 [1,3,0,14,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19757 : Forces 16 158 15 [1,3,0,0,11,12,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(152,p 0x7cf62cf9ea48c5205a8e2d4614a2933c718838c2),(75,p 0x3e7b167cf52462902d4716a3113c618830c2),(76,p 0x1f3d8b3662922d4814a38f34518828c2),(530,p 0x1f3d8b3262922d4814a38f2c518828c2),(1212,p 0x18c6)] ?_
  decide +kernel

theorem step19758 : Forces 16 158 15 [1,3,0,0,11,12,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step19759 : Forces 16 158 15 [1,3,0,0,11,12,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step16934 : Forces 16 158 14 [1,3,0,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step19754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19755⟩, step19756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19757⟩, True.intro⟩, step19758⟩, True.intro⟩, step19759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11315 : Forces 16 158 13 [1,3,0,0,11,12,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step16934
  decide +kernel

theorem step11316 : Forces 16 158 13 [1,3,0,0,11,0,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec599314916a40a51c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step11317 : Forces 16 158 13 [1,3,0,0,11,0,10,0,5,12,9,0,7,6,2] [] Required := by
  refine priced 9999 [(380,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(379,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(127,p 0x6b184c841c78c628b24318818c2),(253,p 0x6b184c841c78c628b1c318818c2),(127,p 0x63184c841c78c628b1c318818c2),(126,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step11318 : Forces 16 158 13 [1,3,0,0,11,0,10,0,5,0,9,12,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step5942 : Forces 16 158 12 [1,3,0,0,11,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step11312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11313⟩, step11314⟩, True.intro⟩, step11315⟩, True.intro⟩, step11316⟩, True.intro⟩, step11317⟩, True.intro⟩, step11318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11319 : Forces 16 158 13 [1,3,0,0,0,11,10,0,5,0,9,0,7,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11320 : Forces 16 158 13 [1,3,12,0,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step19760 : Forces 16 158 15 [1,3,0,12,0,11,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19761 : Forces 16 158 15 [1,3,14,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x7cf62cc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step19762 : Forces 16 158 15 [1,3,0,12,14,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19763 : Forces 16 158 15 [1,3,0,12,0,11,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf98a48b5205a8e2d4626414834618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(848,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xb528294a1c318818c2)] ?_
  decide +kernel

theorem step19764 : Forces 16 158 15 [1,3,0,12,0,11,10,0,5,14,9,0,7,6,2] [] Required := by
  refine priced 10004 [(667,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(666,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step19765 : Forces 16 158 15 [1,3,0,12,0,11,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step16935 : Forces 16 158 14 [1,3,0,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step19760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19761⟩, True.intro⟩, step19762⟩, True.intro⟩, True.intro⟩, step19763⟩, True.intro⟩, step19764⟩, True.intro⟩, step19765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11321 : Forces 16 158 13 [1,3,0,12,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step16935
  decide +kernel

theorem step19766 : Forces 16 158 15 [1,3,0,0,12,11,10,0,5,0,9,0,7,6,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19767 : Forces 16 158 15 [1,3,14,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x3e7b1664b524a92838941878a41852082902),(1,p 0x1f358b2e5a924c941c58841842082102),(4,p 0xc630a94a4894202108),(1,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step19768 : Forces 16 158 15 [1,3,0,14,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19769 : Forces 16 158 15 [1,3,0,0,12,11,10,14,5,0,9,0,7,6,2] [] Required := by
  refine priced 9997 [(152,p 0x7cf62cf9ea48c5205a8e2d4614a2933c718838c2),(75,p 0x3e7b167cf52462902d4716a3113c618830c2),(76,p 0x1f3d8b3662922d4814a38f34518828c2),(530,p 0x1f3d8b3262922d4814a38f2c518828c2),(1212,p 0x18c6)] ?_
  decide +kernel

theorem step19770 : Forces 16 158 15 [1,3,0,0,12,11,10,0,5,14,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step19771 : Forces 16 158 15 [1,3,0,0,12,11,10,0,5,0,9,14,7,6,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step16936 : Forces 16 158 14 [1,3,0,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step19766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19767⟩, step19768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19769⟩, True.intro⟩, step19770⟩, True.intro⟩, step19771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11322 : Forces 16 158 13 [1,3,0,0,12,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine advance 12 14 ?_ step16936
  decide +kernel

theorem step11323 : Forces 16 158 13 [1,3,0,0,0,11,10,12,5,0,9,0,7,6,2] [] Required := by
  refine priced 10001 [(250,p 0xf9ec59f3d4918a40b51c5a8c5533c718838c2),(250,p 0x3e7b165cb5245a9044d2c418820c2),(250,p 0x3e6b165cb52452903cd24418820c2),(417,p 0x3e63165cb52452903cb24418820c2),(166,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step11324 : Forces 16 158 13 [1,3,0,0,0,11,10,0,5,12,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step11325 : Forces 16 158 13 [1,3,0,0,0,11,10,0,5,0,9,12,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step5943 : Forces 16 158 12 [1,3,0,0,0,11,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step11319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11320⟩, step11321⟩, step11322⟩, True.intro⟩, True.intro⟩, step11323⟩, True.intro⟩, step11324⟩, True.intro⟩, step11325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5944 : Forces 16 158 12 [1,3,0,0,0,0,10,11,5,0,9,0,7,6,2] [] Required := by
  refine priced 9999 [(392,p 0x1f3d8b365a922d4816a3954cf2c518828c2),(392,p 0x1f3d8b325a922d4816a39344f2c518828c2),(392,p 0xf98c5972d4914a4113cb24418820c2),(197,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step5945 : Forces 16 158 12 [1,3,0,0,0,0,10,0,5,11,9,0,7,6,2] [] Required := by
  refine priced 10008 [(50,p 0x1f3d8b1ec50f624c9683975533c718838c2),(249,p 0x1f3d8b1ec50f624b9683954cf3c718838c2),(398,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(149,p 0x6cc62c990838f34b24418820c2),(348,p 0xc630990838f2c91c318818c2)] ?_
  decide +kernel

theorem step5946 : Forces 16 158 12 [1,3,0,0,0,0,10,0,5,0,9,11,7,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2477 : Forces 16 158 11 [1,3,0,0,0,0,10,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step5939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5940⟩, step5941⟩, step5942⟩, step5943⟩, True.intro⟩, step5944⟩, True.intro⟩, step5945⟩, True.intro⟩, step5946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2478 : Forces 16 158 11 [1,3,0,0,0,0,0,10,5,0,9,0,7,6,2] [] Required := by
  refine collision 7 9 12 15 15 ?_
  decide +kernel

theorem step2479 : Forces 16 158 11 [1,3,0,0,0,0,0,0,5,10,9,0,7,6,2] [] Required := by
  refine collision 8 10 12 15 15 ?_
  decide +kernel

theorem step2480 : Forces 16 158 11 [1,3,0,0,0,0,0,0,5,0,9,10,7,6,2] [] Required := by
  refine priced 118 [(4,p 0xf98a4975d54cf34618830c2),(4,p 0xd98a49755344f34518828c2),(4,p 0xb96a4954d13cb24418820c2),(2,p 0x14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1102 : Forces 16 158 10 [1,3,0,0,0,0,0,0,5,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step2472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2473⟩, step2474⟩, step2475⟩, step2476⟩, step2477⟩, step2478⟩, True.intro⟩, step2479⟩, True.intro⟩, step2480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1103 : Forces 16 158 10 [1,3,0,0,0,0,0,0,5,0,0,9,7,6,2] [] Required := by
  refine priced 10001 [(290,p 0x3ee9aa4975d54cf34618830c2),(145,p 0x3ec98a49755344f2c518828c2),(290,p 0x3ec98a4975533cf2c518828c2),(145,p 0x36b96a4954d13cd24418820c2),(144,p 0x32b96a4954cf3cb24418820c2),(290,p 0x2ea94a4933cf3491c318818c2)] ?_
  decide +kernel

theorem step212 : Forces 16 158 7 [1,3,0,0,0,0,0,0,0,5,0,0,0,0,2] [6] Required := by
  refine priced 118 [(4,p 0xfbefbe7ad46575d54cf34618830c2),(4,p 0xfbefbe6ad465755344f34518828c2),(4,p 0xfbefb25ad45d54d13cb24418820c2),(2,p 0x3efb25ad64d13cd2c91c318818c2),(7,p 0x7b9c)] ?_
  decide +kernel

theorem step213 : Forces 16 158 7 [1,3,6,0,0,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(27,p 0x7df7df3d6a36caeaa688e41872083902),(28,p 0x7df7df3d6a32caeaa678e41872083902),(15,p 0x7df7df3d6a32baeaa678e41872083902),(36,p 0x7df7df3d6a32baeaa678c41862083102),(12,p 0x7df7df3d6a32baeaa278c41862083102),(43,p 0x7df7df356a32baeaa278c41862083102),(130,p 0x7df7df356a32baa9a278c41862083102),(24,p 0x7df7df356a32baa9a268c41862083102),(131,p 0x7df7df356a32baa9a268c41852082902),(185,p 0x7df7db316a2eaa689e58a41852082902),(130,p 0x7df7d9316a2eaa689e58841842082102),(24,p 0x7df6d9316a2eaa689e58841842082102),(131,p 0x7df6d92d6a2eaa689e58841842082102),(370,p 0x7df6d92d6a2a9a279a48841842082102),(1103,p 0x7db64b5ac9a279a294a)] ?_
  decide +kernel

theorem step214 : Forces 16 158 7 [1,3,0,6,0,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(233,p 0x7df7df3d6a32baeaa2394834618830c2),(232,p 0x7df7df356a32baa9a2394834518828c2),(233,p 0x7df7df356a2ebaa99e39482c518828c2),(232,p 0x7df7d92d6a2eaa689e314824418820c2),(233,p 0x7df7592d6a2eaa689e314824418820c2)] ?_
  decide +kernel

theorem step215 : Forces 16 158 7 [1,3,0,0,6,0,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(3,p 0x7df7df3d6a36caea94628f34618830c2),(352,p 0x7df7df3d6a36baea92628f34618830c2),(129,p 0x7df7df3d6a32baea92628f34618830c2),(24,p 0x7df7df3d6a32baa990628d2c518828c2),(355,p 0x7df7db316a2eaaa890628d2c518828c2),(11,p 0x7df7d92d6a2a9a278e628b1c318818c2),(53,p 0x7df6d72d6a2a9a278e628b1c318818c2),(38,p 0x7df6d72d6a2a9a268c628b1c318818c2),(41,p 0x7df6d72d6a2a8a268c628b1c318818c2),(12,p 0x7df6d72d6a2a8a268c62891c318818c2),(106,p 0x1f7db2d6b2a8a2318c1c318818c2)] ?_
  decide +kernel

theorem step216 : Forces 16 158 7 [1,3,0,0,0,6,0,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 99 [(4,p 0x7df7df3d6a32bae51cc4cf34618830c2),(2,p 0x7df7df3d6a32baa51cc44f34618830c2),(4,p 0x7df7d92d6a2eaa641cc3cb24418820c2),(1,p 0x7df64b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step478 : Forces 16 158 8 [1,3,0,0,0,0,6,0,0,5,0,0,0,0,2] [7] Required := by
  refine priced 118 [(4,p 0x7df7df3d6a32b9683954cf34618830c2),(4,p 0x7df7df356a32b94839344f34518828c2),(4,p 0x7df7d92d6a2ea9283913cb24418820c2),(2,p 0x7df64b5ac990840d2c91c318818c2),(7,p 0x7b9c)] ?_
  decide +kernel

theorem step479 : Forces 16 158 8 [1,3,7,0,0,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10005 [(50,p 0x3efbef9eb5195cb41caa678e41872083902),(448,p 0x3efbef9eb5195cb41caa678c41862083102),(149,p 0x3efbed98b51754a41c89e58a41852082902),(99,p 0x3efbed98b51754941c89e58a41842082102),(150,p 0x3efbec98b51754941c89e58a41842082102),(99,p 0x3efbec96b51754941c89e58841842082102),(199,p 0x3efb6b96b51544841c7962108)] ?_
  decide +kernel

theorem step480 : Forces 16 158 8 [1,3,0,7,0,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(233,p 0x3efbef9eb5195cb41caa2394834618830c2),(232,p 0x3efbef9ab5195ca41c9a2394834518828c2),(233,p 0x3efbef9ab5175ca41c99e39482c518828c2),(232,p 0x3efbec96b51754941c89e314824418820c2),(233,p 0x3efbac96b51754941c89e314824418820c2)] ?_
  decide +kernel

theorem step481 : Forces 16 158 8 [1,3,0,0,7,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(186,p 0x3efbef9eb51b5cb41ca94628f3c718838c2),(490,p 0x3efbef9ab5195ca41c990628f2c518828c2),(72,p 0x3efbef98b51754a41c990628f2c518828c2),(127,p 0x3efbed98b51754a41c890628b2c518828c2),(136,p 0x3efb6b96b5154c841c78c628b1c318818c2),(14,p 0x3efb2b96b5154c841c78c62891c318818c2),(100,p 0xfbec96b5954c841c78c62891c318818c2),(81,p 0x3efb25ad64c8420318c1c318818c2),(14,p 0xf9ad6894a418c6)] ?_
  decide +kernel

theorem step482 : Forces 16 158 8 [1,3,0,0,0,7,6,0,0,5,0,0,0,0,2] [] Required := by
  refine priced 10001 [(9,p 0x3efbef9eb51f5cb41c520c5513c718838c2),(244,p 0x3efbef9eb51b5cb41c520c5513c718838c2),(53,p 0x3efbef9eb51b5cb41c520c4513c718838c2),(10,p 0x3efbef9eb51b5cb41c520c44f3c718838c2),(103,p 0x3efbef9eb51b5cb41c520c44f2c518828c2),(44,p 0x3efbef9ab51754a41c420c44f2c518828c2),(506,p 0x3efbed98b51754a41c420c3cb2c418820c2),(44,p 0x1f7d95cb5a8aa2420e2c91c318818c2),(88,p 0x1f7d95cb5a89a2420e2c91c318818c2)] ?_
  decide +kernel

theorem step483 : Forces 16 158 8 [1,3,0,0,0,0,6,7,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(449,p 0x3efbef9eb5192d281693954cf34618830c2),(277,p 0x3efbee9ab5172d2814939344d2c518828c2),(11,p 0x3efbed98b5172d2814939144d2c518828c2),(118,p 0x3efbec96b51729281293913cb24418820c2),(181,p 0x1f7df64b5a8a94941134b24418820c2),(11,p 0x1f7db5cb5a8a94940d3491c318818c2),(11,p 0x1f7db5cb5a8a92940d3491c318818c2),(10,p 0x1f7d95cb5a8a92940d3491c318818c2),(22,p 0x7df6572d6a12948d2c91c318818c2),(21,p 0x1f7d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step484 : Forces 16 158 8 [1,3,0,0,0,0,6,0,7,5,0,0,0,0,2] [] Required := by
  refine priced 10001 [(9,p 0x3efbef9eb50f5a4b9683955513c718838c2),(244,p 0x3efbef9eb50d5a4b9683955513c718838c2),(53,p 0x3efbef9eb50d5a4b9683954513c718838c2),(10,p 0x3efbef9eb50d5a4b96839544f3c718838c2),(103,p 0x3efbef9eb50d5a4b96839544f2c518828c2),(44,p 0x3efbef9ab50b5a4a94839144f2c518828c2),(506,p 0x3efbed98b50b5a4a9483913cb2c418820c2),(88,p 0x1f7d95cb5a8890838f2c91c318818c2),(44,p 0x1f7d95cb5a8890838d2c91c318818c2)] ?_
  decide +kernel

theorem step485 : Forces 16 158 8 [1,3,0,0,0,0,6,0,0,5,7,0,0,0,2] [] Required := by
  refine priced 10004 [(90,p 0x3efbe7b163d8a32c9683974cf34618830c2),(451,p 0x3efbe7b163d8a32b9683954cf34618830c2),(90,p 0x3efbe7b163d8a32b96839544f34618830c2),(90,p 0x3efbe7b163d8a2eb9483933cd2c518828c2),(90,p 0x3efb26316318a2eb90838f2cb24418820c2),(360,p 0x1f7cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step486 : Forces 16 158 8 [1,3,0,0,0,0,6,0,0,5,0,7,0,0,2] [] Required := by
  refine priced 84 [(1,p 0x3ef9ed61f3d6a3ac9483954cf3c718838c2),(1,p 0x3ef9ed61f3d6a36c9483954cf34618830c2),(1,p 0x3ef9ed61f3d6a32c9483954cf34618830c2),(3,p 0x3ef9ed61f316a32a94839344d2c518828c2),(3,p 0x3ef9ed619316a2aa9283913cb24418820c2)] ?_
  decide +kernel

theorem step487 : Forces 16 158 8 [1,3,0,0,0,0,6,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 10001 [(83,p 0x3e7b9a7df3d6a36b9683955513c718838c2),(125,p 0x3e7b9a7df3d6a36b9683954d13c718838c2),(125,p 0x3e7b9a7df3d6a36b9683954cf3c618830c2),(84,p 0x3e7b9a7df356a32b96839344f2c518828c2),(125,p 0x3e7b9a7df356a2eb94839344f2c518828c2),(375,p 0x3e7b9a7db316a2ea9483913cb2c418820c2),(41,p 0x3e7b9a7d92d6a2ea9283913cb24418820c2),(167,p 0x3e7b9a6d72d6a2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step683 : Forces 16 158 9 [1,3,0,0,0,0,6,0,0,5,0,0,0,7,2] [8] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a32b9683954cf34618830c2),(4,p 0x1f7df356a32b94839344f34518828c2),(4,p 0x1f7d92d6a2ea9283913cb24418820c2),(2,p 0x1f64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step684 : Forces 16 158 9 [1,3,8,0,0,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 10005 [(50,p 0xfbef9eb5195cb41caa678e41872083902),(448,p 0xfbef9eb5195cb41caa678c41862083102),(149,p 0xfbed98b51754a41c89e58a41852082902),(99,p 0xfbed98b51754941c89e58a41842082102),(150,p 0xfbec98b51754941c89e58a41842082102),(99,p 0xfbec96b51754941c89e58841842082102),(199,p 0xfb6b96b51544841c7962108)] ?_
  decide +kernel

theorem step685 : Forces 16 158 9 [1,3,0,8,0,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xfbef9eb5195cb41caa2394834618830c2),(371,p 0xfbef98b5175ca41c99e39482c518828c2),(370,p 0xfbec96b51754941c89e314824418820c2)] ?_
  decide +kernel

theorem step686 : Forces 16 158 9 [1,3,0,0,8,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 10002 [(313,p 0xfbef9eb51b5cb41ca92628f3c618830c2),(156,p 0xfbef9eb5195cb41ca92628f34518828c2),(312,p 0xfbed98b51754a41c890628d2c518828c2),(156,p 0xfbed98b51754a41c88e628b2c418820c2),(157,p 0xfb6b96b51544841c78c62891c318818c2),(156,p 0x6b5a)] ?_
  decide +kernel

theorem step687 : Forces 16 158 9 [1,3,0,0,0,8,6,0,0,5,0,0,0,7,2] [] Required := by
  refine priced 10003 [(330,p 0xfbef9eb5195cb41c520c4cf34618830c2),(271,p 0xfbef9eb5195ca41c520c44f34618830c2),(420,p 0xfbec96b51754941c420c3cb24418820c2),(30,p 0x7d95cb5a8aa6420e3491c318818c2),(30,p 0x1f6572d6a2a4a103491c318818c2),(30,p 0x1f6572d6a2642103491c318818c2)] ?_
  decide +kernel

theorem step688 : Forces 16 158 9 [1,3,0,0,0,0,6,8,0,5,0,0,0,7,2] [] Required := by
  refine priced 9999 [(38,p 0xfbef9eb51931281693954d13c718838c2),(294,p 0xfbef9eb5192d281693954cf34618830c2),(165,p 0xfbef9eb5192d2816939544f34518828c2),(51,p 0xfbed9ab5172d2814939144d2c518828c2),(115,p 0xfbed9ab517292814939144d2c518828c2),(51,p 0xfbec98b517292814939144d2c518828c2),(332,p 0xfbec96b51729281293913cb24418820c2),(102,p 0x1f6d72d6a12948f2c91c318818c2)] ?_
  decide +kernel

theorem step689 : Forces 16 158 9 [1,3,0,0,0,0,6,0,8,5,0,0,0,7,2] [] Required := by
  refine priced 10002 [(326,p 0xfbef9eb50f5a4c98839754f3c718838c2),(16,p 0xfbef9eb50f5a4b9683954cf3c718838c2),(81,p 0xfbed98b50c5a4a9483913cf2c518828c2),(163,p 0xfbec98b50b5a4a9483913cd2c518828c2),(131,p 0xfbec98b50b5a4a9483913cb2c418820c2),(162,p 0xfbec96b50b5a4a9283913cb24418820c2),(131,p 0xfbec96b50b5a4a92838f3cb24418820c2),(782,p 0x6b5a)] ?_
  decide +kernel

theorem step690 : Forces 16 158 9 [1,3,0,0,0,0,6,0,0,5,8,0,0,7,2] [] Required := by
  refine priced 10000 [(16,p 0xfbe7b163d8a32b9683974d13c718838c2),(524,p 0xfbe7b163d8a32b9683954cf34618830c2),(16,p 0xfbe7b163d8a32b96839544f34618830c2),(15,p 0xfbe7b163d8a32b96839544f34518828c2),(159,p 0xfbe7b163d8a32b9683953cf2c518828c2),(16,p 0xfbe7b16358a32b9483933cf2c518828c2),(95,p 0x1f318c2a990838f2cb24418820c2),(80,p 0x1f318c26890838d2c91c318818c2),(158,p 0x7cc630990840d2c91c318818c2),(80,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step691 : Forces 16 158 9 [1,3,0,0,0,0,6,0,0,5,0,8,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0xf9ed61f3d6a32b9483954cf34618830c2),(371,p 0xf9ed61f316a32a94839344d2c518828c2),(370,p 0xf9ed619316a2ea9283913cb24418820c2)] ?_
  decide +kernel

theorem step692 : Forces 16 158 9 [1,3,0,0,0,0,6,0,0,5,0,0,8,7,2] [] Required := by
  refine priced 9998 [(225,p 0x7df3d6a36b9683954d13c618830c2),(180,p 0x7df3d6a32b96839544f34518828c2),(68,p 0x7db316a2ea9483913cd2c518828c2),(428,p 0x7db316a2ea9483913cd2c418820c2),(45,p 0x7d9316a2ea9483913cb2c418820c2),(315,p 0x6d72d6a2a890838f34b1c318818c2),(135,p 0x6572d6a2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step488 : Forces 16 158 8 [1,3,0,0,0,0,6,0,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step684⟩, step685⟩, step686⟩, step687⟩, True.intro⟩, step688⟩, step689⟩, True.intro⟩, step690⟩, step691⟩, step692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217 : Forces 16 158 7 [1,3,0,0,0,0,6,0,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step479⟩, step480⟩, step481⟩, step482⟩, True.intro⟩, step483⟩, step484⟩, True.intro⟩, step485⟩, step486⟩, step487⟩, step488⟩, True.intro⟩
  decide +kernel

theorem step218 : Forces 16 158 7 [1,3,0,0,0,0,0,6,0,5,0,0,0,0,2] [] Required := by
  refine priced 10000 [(449,p 0x7df7df3d6a325a505d54cf34618830c2),(277,p 0x7df7dd356a2e5a5055344d2c518828c2),(11,p 0x7df7db316a2e5a5055144d2c518828c2),(118,p 0x7df7d92d6a2e52504d13cb24418820c2),(181,p 0x7df7d92d6a2a525045134b24418820c2),(11,p 0x7df6d72d6a2a525044d3491c318818c2),(11,p 0x7df6d72d6a2a4a5044d3491c318818c2),(10,p 0x7df6572d6a2a4a5044d3491c318818c2),(22,p 0x1f7d95cb5a84a5244d2c91c318818c2),(21,p 0x7df64b5ac4a5244d2c91c318818c2)] ?_
  decide +kernel

theorem step219 : Forces 16 158 7 [1,3,0,0,0,0,0,0,6,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(32,p 0x7df7df3d6a1eb4995d55533c718838c2),(111,p 0x7df7df3d6a1eb4995d55513c718838c2),(127,p 0x7df7df3d6a1eb4995d55513c618830c2),(111,p 0x7df7df3d6a1eb4995d554f3c618830c2),(127,p 0x7df7db316a18b4975533cd2c518828c2),(63,p 0x7df7db316a18b4955513cd2c518828c2),(112,p 0x7df7d92d6a16b4954d13cd24418820c2),(142,p 0x7df7d92d6a16b4954d13cb24418820c2),(48,p 0x7df7d72d6a16b4954cf34b24418820c2),(64,p 0x7df7d72d6a16b49544f34b24418820c2),(47,p 0x7df6d72d6a16b49544f34b24418820c2),(191,p 0xfbec96b5913cd2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
