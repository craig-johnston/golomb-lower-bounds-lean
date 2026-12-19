import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9794 : Forces 16 158 12 [1,3,0,0,0,9,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9795 : Forces 16 158 12 [1,3,11,0,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(278,p 0x1f64c62cb94a4911ce61a48841842082102),(556,p 0x1f64c62cb94a4911ce61a2108)] ?_
  decide +kernel

theorem step9796 : Forces 16 158 12 [1,3,0,11,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f354918a4172ce626414834618830c2),(533,p 0x3ef9ec59b314916a41728e622394834618830c2),(391,p 0x3ef9ec5992d4916a41324e61e31482c418820c2),(102,p 0x3ed98c5972d4914a41320e61a314824418820c2),(41,p 0xd6b439ce)] ?_
  decide +kernel

theorem step9797 : Forces 16 158 12 [1,3,0,0,11,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(383,p 0x3ef9ec59d314918a41728e612728f34618830c2),(153,p 0x3ef9ec59b314916a41724e612728f34618830c2),(230,p 0x3ef9ec599314916a41524e612728d2c518828c2),(77,p 0x3ef9ec599314916a41324e610728d2c518828c2),(268,p 0x3e6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step9798 : Forces 16 158 12 [1,3,0,0,0,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(427,p 0x3ef9ec59b314916a40b51c528c4cf34618830c2),(86,p 0x3ef9ec59b314916a40b51c528c4cf2c518828c2),(256,p 0xfbe7b1664b5245a903cd24418820c2),(257,p 0xfbe6b165cb52452903cd24418820c2),(256,p 0x7d9318b2e529234924318818c2)] ?_
  decide +kernel

theorem step9799 : Forces 16 158 12 [1,3,0,0,0,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(57,p 0x3ef9ec58f6287b1235882e59cc4cf34618830c2),(510,p 0x1f7cf62c7b1431892e51cc4cf34618830c2),(56,p 0x1f7cf62c7b1431892e51cc44f34618830c2),(284,p 0x7df318b2641cc3cb24418820c2),(198,p 0x7cc63039ce2c91c318818c2),(226,p 0x1218c6)] ?_
  decide +kernel

theorem step9800 : Forces 16 158 12 [1,3,0,0,0,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3e7b583dab3e62922d482e51cc4cf34618830c2),(7,p 0x3e7b583dab3662922d482a49cc44f34518828c2),(2,p 0x3e7b583dab3262922d482649cc3cb24418820c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step9801 : Forces 16 158 12 [1,3,0,0,0,9,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step4511 : Forces 16 158 11 [1,3,0,0,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9795⟩, step9796⟩, step9797⟩, True.intro⟩, step9798⟩, True.intro⟩, True.intro⟩, step9799⟩, True.intro⟩, step9800⟩, step9801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4512 : Forces 16 158 11 [1,3,0,0,0,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 10008 [(100,p 0x7df3d8b1ec50f624cae59cc4cf34618830c2),(497,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(100,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(199,p 0x1f64c62c9a239cc2c924418820c2),(149,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4513 : Forces 16 158 11 [1,3,0,0,0,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(29,p 0x7cf6b07b567cf524cb259cc4cf34618830c2),(9,p 0x7cf6b07b567cf524cae51cc44f34518828c2),(778,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(9,p 0x7cf6b07b566cc524baa49cc44d2c518828c2),(163,p 0x7cf6b07b5664c524ba649cc44b24418820c2),(10,p 0x7cf6b07b5664c524ba649cc3cb24418820c2)] ?_
  decide +kernel

theorem step9802 : Forces 16 158 12 [1,3,0,0,0,9,0,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9803 : Forces 16 158 12 [1,3,11,0,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step15665 : Forces 16 158 13 [1,3,0,11,0,9,0,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15666 : Forces 16 158 13 [1,3,12,11,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step15667 : Forces 16 158 13 [1,3,0,11,12,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19372 : Forces 16 158 14 [1,3,0,11,0,9,12,0,8,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19373 : Forces 16 158 14 [1,3,13,11,0,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19374 : Forces 16 158 14 [1,3,0,11,13,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19375 : Forces 16 158 14 [1,3,0,11,0,9,12,13,8,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19376 : Forces 16 158 14 [1,3,0,11,0,9,12,0,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19377 : Forces 16 158 14 [1,3,0,11,0,9,12,0,8,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15668 : Forces 16 158 13 [1,3,0,11,0,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19373⟩, True.intro⟩, step19374⟩, True.intro⟩, True.intro⟩, step19375⟩, True.intro⟩, step19376⟩, True.intro⟩, step19377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19378 : Forces 16 158 14 [1,3,0,11,0,9,0,12,8,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19379 : Forces 16 158 14 [1,3,13,11,0,9,0,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19380 : Forces 16 158 14 [1,3,0,11,13,9,0,12,8,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19381 : Forces 16 158 14 [1,3,0,11,0,9,13,12,8,0,6,0,10,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19382 : Forces 16 158 14 [1,3,0,11,0,9,0,12,8,13,6,0,10,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19383 : Forces 16 158 14 [1,3,0,11,0,9,0,12,8,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15669 : Forces 16 158 13 [1,3,0,11,0,9,0,12,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19379⟩, True.intro⟩, step19380⟩, True.intro⟩, step19381⟩, True.intro⟩, True.intro⟩, step19382⟩, True.intro⟩, step19383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15670 : Forces 16 158 13 [1,3,0,11,0,9,0,0,8,12,6,0,10,5,2] [] Required := by
  refine priced 10002 [(175,p 0xf9ec58f6286b125d72ce626394834618830c2),(351,p 0xf9ec58f6286b125d72ce622394834618830c2),(176,p 0xf9ec58f62863125d728e622394834618830c2),(175,p 0x3263164d11ce61a294824418820c2),(176,p 0x133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step15671 : Forces 16 158 13 [1,3,0,11,0,9,0,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9804 : Forces 16 158 12 [1,3,0,11,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15666⟩, True.intro⟩, step15667⟩, True.intro⟩, step15668⟩, step15669⟩, True.intro⟩, step15670⟩, True.intro⟩, step15671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15672 : Forces 16 158 13 [1,3,0,0,11,9,0,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step15673 : Forces 16 158 13 [1,3,12,0,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step15674 : Forces 16 158 13 [1,3,0,12,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19384 : Forces 16 158 14 [1,3,0,0,11,9,12,0,8,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19385 : Forces 16 158 14 [1,3,13,0,11,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19386 : Forces 16 158 14 [1,3,0,13,11,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19387 : Forces 16 158 14 [1,3,0,0,11,9,12,13,8,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19388 : Forces 16 158 14 [1,3,0,0,11,9,12,0,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step19389 : Forces 16 158 14 [1,3,0,0,11,9,12,0,8,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290612828f34618830c2),(4,p 0x1b31492e520e250610828f34518828c2),(4,p 0xb96a495250710830b24418820c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step15675 : Forces 16 158 13 [1,3,0,0,11,9,12,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19385⟩, step19386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19387⟩, True.intro⟩, step19388⟩, True.intro⟩, step19389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15676 : Forces 16 158 13 [1,3,0,0,11,9,0,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step15677 : Forces 16 158 13 [1,3,0,0,11,9,0,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step15678 : Forces 16 158 13 [1,3,0,0,11,9,0,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e612728f34618830c2),(4,p 0x3662925d524e610728f34518828c2),(4,p 0x2e5a9255320e60e728b24418820c2),(2,p 0xa52888e73891c318818c2)] ?_
  decide +kernel

theorem step9805 : Forces 16 158 12 [1,3,0,0,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15673⟩, step15674⟩, True.intro⟩, True.intro⟩, step15675⟩, step15676⟩, True.intro⟩, step15677⟩, True.intro⟩, step15678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15679 : Forces 16 158 13 [1,3,0,0,0,9,11,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step15680 : Forces 16 158 13 [1,3,12,0,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step19390 : Forces 16 158 14 [1,3,0,12,0,9,11,0,8,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19391 : Forces 16 158 14 [1,3,13,12,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19392 : Forces 16 158 14 [1,3,0,12,13,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19393 : Forces 16 158 14 [1,3,0,12,0,9,11,13,8,0,6,0,10,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19394 : Forces 16 158 14 [1,3,0,12,0,9,11,0,8,13,6,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x7cf62c7b1435892e5a0e290626394834618830c2),(666,p 0x18c609420294a1c318818c2)] ?_
  decide +kernel

theorem step19395 : Forces 16 158 14 [1,3,0,12,0,9,11,0,8,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15681 : Forces 16 158 13 [1,3,0,12,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19391⟩, True.intro⟩, step19392⟩, True.intro⟩, True.intro⟩, step19393⟩, True.intro⟩, step19394⟩, True.intro⟩, step19395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19396 : Forces 16 158 14 [1,3,0,0,12,9,11,0,8,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step19397 : Forces 16 158 14 [1,3,13,0,12,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19398 : Forces 16 158 14 [1,3,0,13,12,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19399 : Forces 16 158 14 [1,3,0,0,12,9,11,13,8,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19400 : Forces 16 158 14 [1,3,0,0,12,9,11,0,8,13,6,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step19401 : Forces 16 158 14 [1,3,0,0,12,9,11,0,8,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290612828f34618830c2),(4,p 0x1b31492e520e250610828f34518828c2),(4,p 0xb96a495250710830b24418820c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step15682 : Forces 16 158 13 [1,3,0,0,12,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19397⟩, step19398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19399⟩, True.intro⟩, step19400⟩, True.intro⟩, step19401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15683 : Forces 16 158 13 [1,3,0,0,0,9,11,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step15684 : Forces 16 158 13 [1,3,0,0,0,9,11,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step15685 : Forces 16 158 13 [1,3,0,0,0,9,11,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step9806 : Forces 16 158 12 [1,3,0,0,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15680⟩, step15681⟩, step15682⟩, True.intro⟩, True.intro⟩, step15683⟩, True.intro⟩, step15684⟩, True.intro⟩, step15685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15686 : Forces 16 158 13 [1,3,0,0,0,9,0,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15687 : Forces 16 158 13 [1,3,12,0,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step19402 : Forces 16 158 14 [1,3,0,12,0,9,0,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19403 : Forces 16 158 14 [1,3,13,12,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19404 : Forces 16 158 14 [1,3,0,12,13,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19405 : Forces 16 158 14 [1,3,0,12,0,9,13,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19406 : Forces 16 158 14 [1,3,0,12,0,9,0,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step19407 : Forces 16 158 14 [1,3,0,12,0,9,0,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step15688 : Forces 16 158 13 [1,3,0,12,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19403⟩, True.intro⟩, step19404⟩, True.intro⟩, step19405⟩, True.intro⟩, True.intro⟩, step19406⟩, True.intro⟩, step19407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15689 : Forces 16 158 13 [1,3,0,0,12,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(444,p 0xf9ec59f314916a41728e612728f34618830c2),(445,p 0xf9ec5992d4916a41324e610728d2c518828c2),(222,p 0x63185ca52488e73091c318818c2)] ?_
  decide +kernel

theorem step15690 : Forces 16 158 13 [1,3,0,0,0,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(148,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(445,p 0x7cf62cc96a48b520528e44f2c518828c2),(296,p 0x3e7b165cb5245a903cd24418820c2),(222,p 0x3e6b165cb5245a903cd24418820c2),(370,p 0x318c2e52923491c318818c2)] ?_
  decide +kernel

theorem step15691 : Forces 16 158 13 [1,3,0,0,0,9,0,11,8,12,6,0,10,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15692 : Forces 16 158 13 [1,3,0,0,0,9,0,11,8,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9807 : Forces 16 158 12 [1,3,0,0,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15687⟩, step15688⟩, step15689⟩, True.intro⟩, step15690⟩, True.intro⟩, True.intro⟩, step15691⟩, True.intro⟩, step15692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9808 : Forces 16 158 12 [1,3,0,0,0,9,0,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step9809 : Forces 16 158 12 [1,3,0,0,0,9,0,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 10 12 12 15 17 ?_
  decide +kernel

theorem step4514 : Forces 16 158 11 [1,3,0,0,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step9802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9803⟩, step9804⟩, step9805⟩, True.intro⟩, step9806⟩, step9807⟩, True.intro⟩, step9808⟩, True.intro⟩, step9809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
