import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8645 : Forces 16 158 12 [1,3,0,0,0,10,0,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8646 : Forces 16 158 12 [1,3,11,0,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step14362 : Forces 16 158 13 [1,3,0,11,0,10,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14363 : Forces 16 158 13 [1,3,12,11,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14364 : Forces 16 158 13 [1,3,0,11,12,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18705 : Forces 16 158 14 [1,3,0,11,0,10,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18706 : Forces 16 158 14 [1,3,13,11,0,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18707 : Forces 16 158 14 [1,3,0,11,13,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18708 : Forces 16 158 14 [1,3,0,11,0,10,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step18709 : Forces 16 158 14 [1,3,0,11,0,10,12,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(666,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step18710 : Forces 16 158 14 [1,3,0,11,0,10,12,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step14365 : Forces 16 158 13 [1,3,0,11,0,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18706⟩, True.intro⟩, step18707⟩, True.intro⟩, True.intro⟩, step18708⟩, True.intro⟩, step18709⟩, True.intro⟩, step18710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18711 : Forces 16 158 14 [1,3,0,11,0,10,0,12,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step18712 : Forces 16 158 14 [1,3,13,11,0,10,0,12,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18713 : Forces 16 158 14 [1,3,0,11,13,10,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step18714 : Forces 16 158 14 [1,3,0,11,0,10,13,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step18715 : Forces 16 158 14 [1,3,0,11,0,10,0,12,6,13,8,0,9,5,2] [] Required := by
  refine priced 9999 [(476,p 0x7cf62c7b14358918c41728e626414834618830c2),(476,p 0xf98c59320e61a314824418820c2),(477,p 0x63183c7398314a1c318818c2)] ?_
  decide +kernel

theorem step18716 : Forces 16 158 14 [1,3,0,11,0,10,0,12,6,0,8,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step14366 : Forces 16 158 13 [1,3,0,11,0,10,0,12,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18712⟩, True.intro⟩, step18713⟩, True.intro⟩, step18714⟩, True.intro⟩, True.intro⟩, step18715⟩, True.intro⟩, step18716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14367 : Forces 16 158 13 [1,3,0,11,0,10,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0xf9ec58f6286b125d728e626394834618830c2),(666,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step14368 : Forces 16 158 13 [1,3,0,11,0,10,0,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8647 : Forces 16 158 12 [1,3,0,11,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14363⟩, True.intro⟩, step14364⟩, True.intro⟩, step14365⟩, step14366⟩, True.intro⟩, step14367⟩, True.intro⟩, step14368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14369 : Forces 16 158 13 [1,3,0,0,11,10,0,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14370 : Forces 16 158 13 [1,3,12,0,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14371 : Forces 16 158 13 [1,3,0,12,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step18717 : Forces 16 158 14 [1,3,0,0,11,10,12,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18718 : Forces 16 158 14 [1,3,13,0,11,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18719 : Forces 16 158 14 [1,3,0,13,11,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18720 : Forces 16 158 14 [1,3,0,0,11,10,12,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f34518828c2),(217,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step18721 : Forces 16 158 14 [1,3,0,0,11,10,12,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step18722 : Forces 16 158 14 [1,3,0,0,11,10,12,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step14372 : Forces 16 158 13 [1,3,0,0,11,10,12,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18718⟩, step18719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18720⟩, True.intro⟩, step18721⟩, True.intro⟩, step18722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14373 : Forces 16 158 13 [1,3,0,0,11,10,0,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(247,p 0xf9ec59f354916a41728e612728f34618830c2),(123,p 0xf9ec59b314916a41728e612728f34618830c2),(556,p 0xf9ec5992d4916a41524e610728d2c518828c2),(185,p 0x18c61529490e73891c318818c2)] ?_
  decide +kernel

theorem step14374 : Forces 16 158 13 [1,3,0,0,11,10,0,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f62863125d728e612728f34618830c2),(370,p 0xc63088e73891c318818c2)] ?_
  decide +kernel

theorem step14375 : Forces 16 158 13 [1,3,0,0,11,10,0,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step8648 : Forces 16 158 12 [1,3,0,0,11,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14370⟩, step14371⟩, True.intro⟩, True.intro⟩, step14372⟩, step14373⟩, True.intro⟩, step14374⟩, True.intro⟩, step14375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14376 : Forces 16 158 13 [1,3,0,0,0,10,11,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14377 : Forces 16 158 13 [1,3,12,0,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step18723 : Forces 16 158 14 [1,3,0,12,0,10,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18724 : Forces 16 158 14 [1,3,13,12,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18725 : Forces 16 158 14 [1,3,0,12,13,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18726 : Forces 16 158 14 [1,3,0,12,0,10,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step18727 : Forces 16 158 14 [1,3,0,12,0,10,11,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18728 : Forces 16 158 14 [1,3,0,12,0,10,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14378 : Forces 16 158 13 [1,3,0,12,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18724⟩, True.intro⟩, step18725⟩, True.intro⟩, True.intro⟩, step18726⟩, True.intro⟩, step18727⟩, True.intro⟩, step18728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18729 : Forces 16 158 14 [1,3,0,0,12,10,11,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18730 : Forces 16 158 14 [1,3,13,0,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18731 : Forces 16 158 14 [1,3,0,13,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18732 : Forces 16 158 14 [1,3,0,0,12,10,11,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 5002 [(435,p 0x1f3d8b3662922d4814a38f34518828c2),(217,p 0xc630b94a4891c318818c2)] ?_
  decide +kernel

theorem step18733 : Forces 16 158 14 [1,3,0,0,12,10,11,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18734 : Forces 16 158 14 [1,3,0,0,12,10,11,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step14379 : Forces 16 158 13 [1,3,0,0,12,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18730⟩, step18731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18732⟩, True.intro⟩, step18733⟩, True.intro⟩, step18734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14380 : Forces 16 158 13 [1,3,0,0,0,10,11,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14381 : Forces 16 158 13 [1,3,0,0,0,10,11,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14382 : Forces 16 158 13 [1,3,0,0,0,10,11,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step8649 : Forces 16 158 12 [1,3,0,0,0,10,11,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14377⟩, step14378⟩, step14379⟩, True.intro⟩, True.intro⟩, step14380⟩, True.intro⟩, step14381⟩, True.intro⟩, step14382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14383 : Forces 16 158 13 [1,3,0,0,0,10,0,11,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step14384 : Forces 16 158 13 [1,3,12,0,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14385 : Forces 16 158 13 [1,3,0,12,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(127,p 0xf9ec59f354918a4172ce626414834618830c2),(170,p 0xf9ec59b314916a41728e626394834618830c2),(635,p 0xf9ec5992d4916a41524e61e31482c518828c2),(85,p 0xf9ac5972d4916a41324e61e314824418820c2),(212,p 0x294a0e738529418c6)] ?_
  decide +kernel

theorem step14386 : Forces 16 158 13 [1,3,0,0,12,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(247,p 0xf9ec59f354916a41728e612728f34618830c2),(123,p 0xf9ec59b314916a41728e612728f34618830c2),(556,p 0xf9ec5992d4916a41524e610728d2c518828c2),(185,p 0x18c61529490e73891c318818c2)] ?_
  decide +kernel

theorem step14387 : Forces 16 158 13 [1,3,0,0,0,10,12,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14388 : Forces 16 158 13 [1,3,0,0,0,10,0,11,6,12,8,0,9,5,2] [] Required := by
  refine priced 33 [(2,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(3,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step14389 : Forces 16 158 13 [1,3,0,0,0,10,0,11,6,0,8,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step8650 : Forces 16 158 12 [1,3,0,0,0,10,0,11,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14384⟩, step14385⟩, step14386⟩, True.intro⟩, step14387⟩, True.intro⟩, True.intro⟩, step14388⟩, True.intro⟩, step14389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8651 : Forces 16 158 12 [1,3,0,0,0,10,0,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 9999 [(37,p 0x1f3d8b1ec50f624cae59cc4d134618830c2),(113,p 0x1f3d8b1ec50f624cae51cc4cf34618830c2),(412,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(112,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(487,p 0xc63099e39cc2c91c318818c2),(150,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step8652 : Forces 16 158 12 [1,3,0,0,0,10,0,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3961 : Forces 16 158 11 [1,3,0,0,0,10,0,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step8645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8646⟩, step8647⟩, step8648⟩, True.intro⟩, step8649⟩, step8650⟩, True.intro⟩, step8651⟩, True.intro⟩, step8652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8653 : Forces 16 158 12 [1,3,0,0,0,0,10,0,6,0,8,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8654 : Forces 16 158 12 [1,3,11,0,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step14390 : Forces 16 158 13 [1,3,0,11,0,0,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step14391 : Forces 16 158 13 [1,3,12,11,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14392 : Forces 16 158 13 [1,3,0,11,12,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18735 : Forces 16 158 14 [1,3,0,11,0,12,10,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18736 : Forces 16 158 14 [1,3,13,11,0,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18737 : Forces 16 158 14 [1,3,0,11,13,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18738 : Forces 16 158 14 [1,3,0,11,0,12,10,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step22837 : Forces 16 158 16 [1,3,0,11,0,12,10,0,6,13,8,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22838 : Forces 16 158 16 [1,3,15,11,0,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step22839 : Forces 16 158 16 [1,3,0,11,15,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 11 27 ?_
  decide +kernel

theorem step22840 : Forces 16 158 16 [1,3,0,11,0,12,10,15,6,13,8,0,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step22841 : Forces 16 158 16 [1,3,0,11,0,12,10,0,6,13,8,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20680 : Forces 16 158 15 [1,3,0,11,0,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step22837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22838⟩, True.intro⟩, step22839⟩, True.intro⟩, True.intro⟩, step22840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18739 : Forces 16 158 14 [1,3,0,11,0,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20680
  decide +kernel

theorem step18740 : Forces 16 158 14 [1,3,0,11,0,12,10,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step14393 : Forces 16 158 13 [1,3,0,11,0,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18736⟩, True.intro⟩, step18737⟩, True.intro⟩, True.intro⟩, step18738⟩, True.intro⟩, step18739⟩, True.intro⟩, step18740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14394 : Forces 16 158 13 [1,3,0,11,0,0,10,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec599314916a40b51caa639482c518828c2),(513,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(513,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step14395 : Forces 16 158 13 [1,3,0,11,0,0,10,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(324,p 0xf9ec58f6287b1264b41cba641483c718838c2),(394,p 0xf9ec58d62863125cb41c99e39482c518828c2),(92,p 0x631854941c79a294824418820c2),(70,p 0x631825081e294a1c318818c2),(277,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step14396 : Forces 16 158 13 [1,3,0,11,0,0,10,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8655 : Forces 16 158 12 [1,3,0,11,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14391⟩, True.intro⟩, step14392⟩, step14393⟩, True.intro⟩, step14394⟩, True.intro⟩, step14395⟩, True.intro⟩, step14396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14397 : Forces 16 158 13 [1,3,0,0,11,0,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14398 : Forces 16 158 13 [1,3,12,0,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14399 : Forces 16 158 13 [1,3,0,12,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18741 : Forces 16 158 14 [1,3,0,0,11,12,10,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18742 : Forces 16 158 14 [1,3,13,0,11,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18743 : Forces 16 158 14 [1,3,0,13,11,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18744 : Forces 16 158 14 [1,3,0,0,11,12,10,13,6,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step18745 : Forces 16 158 14 [1,3,0,0,11,12,10,0,6,13,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18746 : Forces 16 158 14 [1,3,0,0,11,12,10,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step14400 : Forces 16 158 13 [1,3,0,0,11,12,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18742⟩, step18743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18744⟩, True.intro⟩, step18745⟩, True.intro⟩, step18746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14401 : Forces 16 158 13 [1,3,0,0,11,0,10,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14402 : Forces 16 158 13 [1,3,0,0,11,0,10,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 10000 [(481,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(161,p 0xf9ec58c62863125cb41c990628f2c518828c2),(160,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(54,p 0x63184c841c78c628b24318818c2),(374,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step14403 : Forces 16 158 13 [1,3,0,0,11,0,10,0,6,0,8,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8656 : Forces 16 158 12 [1,3,0,0,11,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14398⟩, step14399⟩, True.intro⟩, step14400⟩, True.intro⟩, step14401⟩, True.intro⟩, step14402⟩, True.intro⟩, step14403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14404 : Forces 16 158 13 [1,3,0,0,0,11,10,0,6,0,8,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14405 : Forces 16 158 13 [1,3,12,0,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step18747 : Forces 16 158 14 [1,3,0,12,0,11,10,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18748 : Forces 16 158 14 [1,3,13,12,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18749 : Forces 16 158 14 [1,3,0,12,13,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18750 : Forces 16 158 14 [1,3,0,12,0,11,10,13,6,0,8,0,9,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step18751 : Forces 16 158 14 [1,3,0,12,0,11,10,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18752 : Forces 16 158 14 [1,3,0,12,0,11,10,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14406 : Forces 16 158 13 [1,3,0,12,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18748⟩, True.intro⟩, step18749⟩, True.intro⟩, True.intro⟩, step18750⟩, True.intro⟩, step18751⟩, True.intro⟩, step18752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18753 : Forces 16 158 14 [1,3,0,0,12,11,10,0,6,0,8,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18754 : Forces 16 158 14 [1,3,13,0,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18755 : Forces 16 158 14 [1,3,0,13,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18756 : Forces 16 158 14 [1,3,0,0,12,11,10,13,6,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step18757 : Forces 16 158 14 [1,3,0,0,12,11,10,0,6,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18758 : Forces 16 158 14 [1,3,0,0,12,11,10,0,6,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step14407 : Forces 16 158 13 [1,3,0,0,12,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step18753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18754⟩, step18755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18756⟩, True.intro⟩, step18757⟩, True.intro⟩, step18758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14408 : Forces 16 158 13 [1,3,0,0,0,11,10,12,6,0,8,0,9,5,2] [] Required := by
  refine priced 10002 [(595,p 0x7cf62cc98a48b520528e4cf2c518828c2),(357,p 0x7cd62cb96a48b520528e3cd24418820c2),(358,p 0x3e63165cb52452903cb24418820c2),(119,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step14409 : Forces 16 158 13 [1,3,0,0,0,11,10,0,6,12,8,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14410 : Forces 16 158 13 [1,3,0,0,0,11,10,0,6,0,8,12,9,5,2] [] Required := by
  refine collision 5 7 11 13 21 ?_
  decide +kernel

theorem step8657 : Forces 16 158 12 [1,3,0,0,0,11,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step14404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14405⟩, step14406⟩, step14407⟩, True.intro⟩, True.intro⟩, step14408⟩, True.intro⟩, step14409⟩, True.intro⟩, step14410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8658 : Forces 16 158 12 [1,3,0,0,0,0,10,11,6,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a39344f2c518828c2),(477,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step8659 : Forces 16 158 12 [1,3,0,0,0,0,10,0,6,11,8,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(4,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(2,p 0x1f3d8b18c50c624b9483933cf2c518828c2),(1,p 0x318c10840f2c91c318818c2),(3,p 0x10840f2c91c318818c2),(1,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8660 : Forces 16 158 12 [1,3,0,0,0,0,10,0,6,0,8,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3962 : Forces 16 158 11 [1,3,0,0,0,0,10,0,6,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step8653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8654⟩, step8655⟩, step8656⟩, step8657⟩, True.intro⟩, step8658⟩, True.intro⟩, step8659⟩, True.intro⟩, step8660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3963 : Forces 16 158 11 [1,3,0,0,0,0,0,10,6,0,8,0,9,5,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step3964 : Forces 16 158 11 [1,3,0,0,0,0,0,0,6,10,8,0,9,5,2] [] Required := by
  refine collision 8 10 12 15 16 ?_
  decide +kernel

theorem step3965 : Forces 16 158 11 [1,3,0,0,0,0,0,0,6,0,8,10,9,5,2] [] Required := by
  refine priced 118 [(4,p 0xf98a4975d54cf34618830c2),(4,p 0xd98a49755344f34518828c2),(4,p 0xb96a4954d13cb24418820c2),(2,p 0x14a5113cd2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
