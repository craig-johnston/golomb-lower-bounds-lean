import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4002 : Forces 16 158 11 [1,3,0,0,9,0,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524baea92628f34618830c2),(4,p 0x7df6cc524baa990628f34518828c2),(4,p 0x7d95cb524aa688e628b24418820c2),(2,p 0x657294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step4003 : Forces 16 158 11 [1,3,10,0,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step4004 : Forces 16 158 11 [1,3,0,10,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(741,p 0x3efb662925d54c8314398834518828c2),(370,p 0x3ecae5a9255344731431882c418820c2),(370,p 0x1754a52489e318c)] ?_
  decide +kernel

theorem step4005 : Forces 16 158 11 [1,3,0,0,9,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(267,p 0x3efbe6a925d528e612728f34618830c2),(133,p 0x3efb662925d528e612728f34618830c2),(400,p 0x3efb662925d524e612728f34518828c2),(400,p 0x195d529492678e73091c318818c2)] ?_
  decide +kernel

theorem step8709 : Forces 16 158 12 [1,3,0,0,9,0,10,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8710 : Forces 16 158 12 [1,3,11,0,9,0,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8711 : Forces 16 158 12 [1,3,0,11,9,0,10,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(60,p 0x1f7df3d49325a0e54a31449883c718838c2),(479,p 0x1f7db31492e520e4c8314398834518828c2),(180,p 0x1f7d92d492e520e4c831439882c518828c2),(299,p 0x1f6d92d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step14453 : Forces 16 158 13 [1,3,0,0,9,11,10,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7df31492e5a0e290612828f34618830c2),(4,p 0x1f7db31492e520e250610828f34518828c2),(4,p 0xfb2b96a495250710830b24418820c2),(2,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14454 : Forces 16 158 13 [1,3,12,0,9,11,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14455 : Forces 16 158 13 [1,3,0,12,9,11,10,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step14456 : Forces 16 158 13 [1,3,0,0,9,11,10,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cc5245a902d4714a30f34618830c2),(4,p 0x3efb662922d4814a38f34518828c2),(4,p 0x1f6572d4914a40b24418820c2),(2,p 0x32b94a5091c318818c2)] ?_
  decide +kernel

theorem step14457 : Forces 16 158 13 [1,3,0,0,9,11,10,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step20693 : Forces 16 158 15 [1,3,0,0,9,11,10,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20694 : Forces 16 158 15 [1,3,14,0,9,11,10,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20695 : Forces 16 158 15 [1,3,0,14,9,11,10,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20696 : Forces 16 158 15 [1,3,0,0,9,11,10,14,6,0,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step20697 : Forces 16 158 15 [1,3,0,0,9,11,10,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step20698 : Forces 16 158 15 [1,3,0,0,9,11,10,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 10004 [(244,p 0x1f39492e5a0e290612828f34618830c2),(488,p 0x1931492e520e250610828f34518828c2),(244,p 0xb96a495250710830b24418820c2),(244,p 0x1529491284091c318818c2)] ?_
  decide +kernel

theorem step18767 : Forces 16 158 14 [1,3,0,0,9,11,10,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20694⟩, step20695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20696⟩, True.intro⟩, step20697⟩, True.intro⟩, step20698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14458 : Forces 16 158 13 [1,3,0,0,9,11,10,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18767
  decide +kernel

theorem step14459 : Forces 16 158 13 [1,3,0,0,9,11,10,0,6,0,0,12,8,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step8712 : Forces 16 158 12 [1,3,0,0,9,11,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14454⟩, step14455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14456⟩, True.intro⟩, step14457⟩, step14458⟩, step14459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8713 : Forces 16 158 12 [1,3,0,0,9,0,10,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 99 [(3,p 0x1f7db314916a40b51c992628f2c518828c2),(2,p 0x1f7d92d4916a40a51c992628f2c518828c2),(3,p 0x1f7d92d4916a40a51c992628d2c518828c2),(4,p 0xfb2b96a48a52088e628b24418820c2),(1,p 0x6575ca52468c628b1c318818c2)] ?_
  decide +kernel

theorem step14460 : Forces 16 158 13 [1,3,0,0,9,0,10,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14461 : Forces 16 158 13 [1,3,12,0,9,0,10,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14462 : Forces 16 158 13 [1,3,0,12,9,0,10,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 49 [(1,p 0xfbe7ad43d69325a0e54a31449883c718838c2),(3,p 0xfbe62d42d692e520e4c731439882c518828c2),(1,p 0xfb25ad42d692a4a0e3c731431882c418820c2)] ?_
  decide +kernel

theorem step14463 : Forces 16 158 13 [1,3,0,0,9,12,10,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14464 : Forces 16 158 13 [1,3,0,0,9,0,10,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 5001 [(263,p 0xfbe6ad4316916b40b59c992628f2c518828c2),(88,p 0x7db316a16b48b5a0990628f2c518828c2),(263,p 0x3ec96b50b5a488e628b24418820c2),(88,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step20699 : Forces 16 158 15 [1,3,0,0,9,0,10,0,6,11,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20700 : Forces 16 158 15 [1,3,14,0,9,0,10,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step20701 : Forces 16 158 15 [1,3,0,14,9,0,10,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step20702 : Forces 16 158 15 [1,3,0,0,9,14,10,0,6,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20703 : Forces 16 158 15 [1,3,0,0,9,0,10,14,6,11,12,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3d8b1ac50c624990628f2c518828c2),(769,p 0xd63078c628b1c318818c2),(770,p 0x18c61218c6)] ?_
  decide +kernel

theorem step20704 : Forces 16 158 15 [1,3,0,0,9,0,10,0,6,11,12,14,8,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step18768 : Forces 16 158 14 [1,3,0,0,9,0,10,0,6,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20700⟩, step20701⟩, True.intro⟩, step20702⟩, True.intro⟩, step20703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14465 : Forces 16 158 13 [1,3,0,0,9,0,10,0,6,11,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18768
  decide +kernel

theorem step14466 : Forces 16 158 13 [1,3,0,0,9,0,10,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x7cf5a87ad264b41ca9462913c718838c2),(1,p 0x7cd5a862d254a41c990628f2c518828c2),(2,p 0x64b5a85ad254941c78e628b24418820c2),(1,p 0x64b5a85ad254941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8714 : Forces 16 158 12 [1,3,0,0,9,0,10,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14461⟩, step14462⟩, True.intro⟩, step14463⟩, True.intro⟩, step14464⟩, True.intro⟩, True.intro⟩, step14465⟩, step14466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14467 : Forces 16 158 13 [1,3,0,0,9,0,10,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14468 : Forces 16 158 13 [1,3,12,0,9,0,10,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14469 : Forces 16 158 13 [1,3,0,12,9,0,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20705 : Forces 16 158 15 [1,3,0,0,9,12,10,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20706 : Forces 16 158 15 [1,3,14,0,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20707 : Forces 16 158 15 [1,3,0,14,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20708 : Forces 16 158 15 [1,3,0,0,9,12,10,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a38f2c518828c2),(477,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step20709 : Forces 16 158 15 [1,3,0,0,9,12,10,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step20710 : Forces 16 158 15 [1,3,0,0,9,12,10,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 5 7 11 13 22 ?_
  decide +kernel

theorem step18769 : Forces 16 158 14 [1,3,0,0,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20706⟩, step20707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20708⟩, True.intro⟩, step20709⟩, True.intro⟩, step20710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14470 : Forces 16 158 13 [1,3,0,0,9,12,10,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18769
  decide +kernel

theorem step14471 : Forces 16 158 13 [1,3,0,0,9,0,10,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20711 : Forces 16 158 15 [1,3,0,0,9,0,10,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20712 : Forces 16 158 15 [1,3,14,0,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step20713 : Forces 16 158 15 [1,3,0,14,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step20714 : Forces 16 158 15 [1,3,0,0,9,14,10,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20715 : Forces 16 158 15 [1,3,0,0,9,0,10,14,6,12,11,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3d8b1ac50c624990628f2c518828c2),(769,p 0xd63078c628b1c318818c2),(770,p 0x18c61218c6)] ?_
  decide +kernel

theorem step20716 : Forces 16 158 15 [1,3,0,0,9,0,10,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step18770 : Forces 16 158 14 [1,3,0,0,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20712⟩, step20713⟩, True.intro⟩, step20714⟩, True.intro⟩, step20715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14472 : Forces 16 158 13 [1,3,0,0,9,0,10,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18770
  decide +kernel

theorem step14473 : Forces 16 158 13 [1,3,0,0,9,0,10,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8715 : Forces 16 158 12 [1,3,0,0,9,0,10,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step14467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14468⟩, step14469⟩, True.intro⟩, step14470⟩, True.intro⟩, step14471⟩, True.intro⟩, step14472⟩, True.intro⟩, step14473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8716 : Forces 16 158 12 [1,3,0,0,9,0,10,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 10002 [(455,p 0xfb662925ca41c990628f34518828c2),(454,p 0xfb6629254a41c990628d2c518828c2),(455,p 0xbaa52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4006 : Forces 16 158 11 [1,3,0,0,9,0,10,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8710⟩, step8711⟩, True.intro⟩, step8712⟩, True.intro⟩, step8713⟩, True.intro⟩, step8714⟩, step8715⟩, step8716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4007 : Forces 16 158 11 [1,3,0,0,9,0,0,10,6,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(105,p 0x3efbe6a9231482ea94629134618830c2),(369,p 0x3efb662922d482a992628f34518828c2),(368,p 0x3efb25a922d482a990628d2c518828c2),(105,p 0x3ecae5a9229482678c628b1c318818c2),(53,p 0x36bae529229482678c628b1c318818c2),(421,p 0x195d529491e68c628b1c318818c2)] ?_
  decide +kernel

theorem step8717 : Forces 16 158 12 [1,3,0,0,9,0,0,0,6,10,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4baea92628f34618830c2),(4,p 0x3ef9ab50c5a4baa990628f34518828c2),(4,p 0x3ec96b50b5a4aa688e628b24418820c2),(2,p 0x192d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step8718 : Forces 16 158 12 [1,3,11,0,9,0,0,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8719 : Forces 16 158 12 [1,3,0,11,9,0,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(270,p 0x1f7cf5a86ad25d7549314418834618830c2),(271,p 0x1f7cd5a862d25d54c8314398834518828c2),(270,p 0x1f6cc5a85ad25d544731439882c518828c2),(270,p 0x1f64b5a85ad25533c7314318824418820c2)] ?_
  decide +kernel

theorem step8720 : Forces 16 158 12 [1,3,0,0,9,11,0,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1f7cf5a862d25d728e612728f34618830c2),(666,p 0x1b2d6b2678e730b1c318818c2)] ?_
  decide +kernel

theorem step14474 : Forces 16 158 13 [1,3,0,0,9,0,11,0,6,10,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14475 : Forces 16 158 13 [1,3,12,0,9,0,11,0,6,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14476 : Forces 16 158 13 [1,3,0,12,9,0,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(143,p 0xfbe7ad43d69325a0e54a31449883c718838c2),(428,p 0xfbe6ad431692e520e4c831439882c518828c2),(572,p 0xfb25ad42d692a4a0e3c731431882c418820c2),(428,p 0x16b588420318c)] ?_
  decide +kernel

theorem step14477 : Forces 16 158 13 [1,3,0,0,9,12,11,0,6,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0xfbe7ad43d69325a0e29061482933c718838c2),(159,p 0x3ec96b50b5a4a92838b1c318818c2),(317,p 0x1b2d6b12840b1c318818c2),(477,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14478 : Forces 16 158 13 [1,3,0,0,9,0,11,12,6,10,0,0,8,5,2] [] Required := by
  refine priced 5001 [(263,p 0xfbe6ad4316916b40b59c992628f2c518828c2),(88,p 0x7db316a16b48b5a0990628f2c518828c2),(263,p 0x3ec96b50b5a488e628b24418820c2),(88,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14479 : Forces 16 158 13 [1,3,0,0,9,0,11,0,6,10,12,0,8,5,2] [] Required := by
  refine priced 10000 [(481,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(161,p 0xf9ec58c62863125cb41c990628f2c518828c2),(160,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(54,p 0x63184c841c78c628b24318818c2),(374,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step14480 : Forces 16 158 13 [1,3,0,0,9,0,11,0,6,10,0,12,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x7cf5a87ad264b41ca9462913c718838c2),(1,p 0x7cd5a862d254a41c990628f2c518828c2),(2,p 0x64b5a85ad254941c78e628b24418820c2),(1,p 0x64b5a85ad254941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8721 : Forces 16 158 12 [1,3,0,0,9,0,11,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step14474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14475⟩, step14476⟩, True.intro⟩, step14477⟩, True.intro⟩, step14478⟩, True.intro⟩, True.intro⟩, step14479⟩, step14480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8722 : Forces 16 158 12 [1,3,0,0,9,0,0,11,6,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b58f18c61218c6)] ?_
  decide +kernel

theorem step8723 : Forces 16 158 12 [1,3,0,0,9,0,0,0,6,10,11,0,8,5,2] [] Required := by
  refine priced 10004 [(593,p 0x1f3d8b1ec50d624baea92628f34618830c2),(148,p 0xf9cc58c628baa88e628d2c518828c2),(296,p 0xc6309a268c628b1c318818c2),(222,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step8724 : Forces 16 158 12 [1,3,0,0,9,0,0,0,6,10,0,11,8,5,2] [] Required := by
  refine priced 10003 [(265,p 0xf9eb50f5a4caea94628f34618830c2),(185,p 0xf9eb50d5a4baaa92628f34618830c2),(370,p 0xd98b50b5a4aaa88e628d2c518828c2),(397,p 0xb5ac9a278c628b1c318818c2),(26,p 0x2d6b2278c63091c318818c2)] ?_
  decide +kernel

theorem step4008 : Forces 16 158 11 [1,3,0,0,9,0,0,0,6,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8718⟩, step8719⟩, True.intro⟩, step8720⟩, step8721⟩, step8722⟩, True.intro⟩, True.intro⟩, step8723⟩, step8724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8725 : Forces 16 158 12 [1,3,0,0,9,0,0,0,6,0,10,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524baea92628f34618830c2),(4,p 0x3e7b166cc524baa990628f34518828c2),(4,p 0x3e63165cb524aa688e628b24418820c2),(2,p 0x6318294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step8726 : Forces 16 158 12 [1,3,11,0,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8727 : Forces 16 158 12 [1,3,0,11,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(882,p 0x1f3d8b3662925d54c8314398834518828c2),(294,p 0x18c61729492689e318a24318818c2),(295,p 0xa52889e318c)] ?_
  decide +kernel

theorem step14481 : Forces 16 158 13 [1,3,0,0,9,11,0,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e612728f34618830c2),(4,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x1f318b2e5a9255320e60e728b24418820c2),(2,p 0x18c60a52888e73891c318818c2)] ?_
  decide +kernel

theorem step14482 : Forces 16 158 13 [1,3,12,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14483 : Forces 16 158 13 [1,3,0,12,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20717 : Forces 16 158 15 [1,3,0,0,9,11,12,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20718 : Forces 16 158 15 [1,3,14,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20719 : Forces 16 158 15 [1,3,0,14,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step20720 : Forces 16 158 15 [1,3,0,0,9,11,12,14,6,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step20721 : Forces 16 158 15 [1,3,0,0,9,11,12,0,6,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step20722 : Forces 16 158 15 [1,3,0,0,9,11,12,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 13 32 ?_
  decide +kernel

theorem step18771 : Forces 16 158 14 [1,3,0,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20718⟩, step20719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20720⟩, True.intro⟩, step20721⟩, True.intro⟩, step20722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14484 : Forces 16 158 13 [1,3,0,0,9,11,12,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18771
  decide +kernel

theorem step14485 : Forces 16 158 13 [1,3,0,0,9,11,0,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(247,p 0xf9ec59f354916a41728e612728f34618830c2),(123,p 0xf9ec59b314916a41728e612728f34618830c2),(556,p 0xf9ec5992d4916a41524e610728d2c518828c2),(185,p 0x18c61529490e73891c318818c2)] ?_
  decide +kernel

theorem step14486 : Forces 16 158 13 [1,3,0,0,9,11,0,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xf9ec58f62863125d728e612728f34618830c2),(370,p 0xc63088e73891c318818c2)] ?_
  decide +kernel

theorem step14487 : Forces 16 158 13 [1,3,0,0,9,11,0,0,6,0,10,12,8,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step8728 : Forces 16 158 12 [1,3,0,0,9,11,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14482⟩, step14483⟩, True.intro⟩, True.intro⟩, step14484⟩, step14485⟩, True.intro⟩, step14486⟩, True.intro⟩, step14487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14488 : Forces 16 158 13 [1,3,0,0,9,0,11,0,6,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14489 : Forces 16 158 13 [1,3,12,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14490 : Forces 16 158 13 [1,3,0,12,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20723 : Forces 16 158 15 [1,3,0,0,9,12,11,0,6,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20724 : Forces 16 158 15 [1,3,14,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20725 : Forces 16 158 15 [1,3,0,14,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step20726 : Forces 16 158 15 [1,3,0,0,9,12,11,14,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a38f2c518828c2),(477,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step20727 : Forces 16 158 15 [1,3,0,0,9,12,11,0,6,14,10,0,8,5,2] [] Required := by
  refine priced 10007 [(556,p 0x7cf62c7b143d89325a0e2d061482913c718838c2),(555,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step20728 : Forces 16 158 15 [1,3,0,0,9,12,11,0,6,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 10 13 32 ?_
  decide +kernel

theorem step18772 : Forces 16 158 14 [1,3,0,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20724⟩, step20725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20726⟩, True.intro⟩, step20727⟩, True.intro⟩, step20728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14491 : Forces 16 158 13 [1,3,0,0,9,12,11,0,6,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18772
  decide +kernel

theorem step14492 : Forces 16 158 13 [1,3,0,0,9,0,11,12,6,0,10,0,8,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14493 : Forces 16 158 13 [1,3,0,0,9,0,11,0,6,12,10,0,8,5,2] [] Required := by
  refine priced 10000 [(481,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(161,p 0xf9ec58c62863125cb41c990628f2c518828c2),(160,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(54,p 0x63184c841c78c628b24318818c2),(374,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step14494 : Forces 16 158 13 [1,3,0,0,9,0,11,0,6,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8729 : Forces 16 158 12 [1,3,0,0,9,0,11,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step14488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14489⟩, step14490⟩, True.intro⟩, step14491⟩, True.intro⟩, step14492⟩, True.intro⟩, step14493⟩, True.intro⟩, step14494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8730 : Forces 16 158 12 [1,3,0,0,9,0,0,11,6,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(46,p 0x1f3d8b3e6a9231482ea92628f34618830c2),(324,p 0x1f3d8b3662922d482ea92628f34618830c2),(556,p 0x1f3d8b3262922d482a990628d2c518828c2),(185,p 0x18c61529491e68c62891c318818c2)] ?_
  decide +kernel

theorem step8731 : Forces 16 158 12 [1,3,0,0,9,0,0,0,6,11,10,0,8,5,2] [] Required := by
  refine priced 10004 [(593,p 0x1f3d8b1ec50d624baea92628f34618830c2),(148,p 0xf9cc58c628baa88e628d2c518828c2),(296,p 0xc6309a268c628b1c318818c2),(222,p 0x318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step8732 : Forces 16 158 12 [1,3,0,0,9,0,0,0,6,0,10,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524baea92628f34618830c2),(4,p 0x6cc524baa990628f34518828c2),(4,p 0x5cb524aa688e628b24418820c2),(2,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step4009 : Forces 16 158 11 [1,3,0,0,9,0,0,0,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step8725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8726⟩, step8727⟩, True.intro⟩, step8728⟩, step8729⟩, step8730⟩, True.intro⟩, step8731⟩, True.intro⟩, step8732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4010 : Forces 16 158 11 [1,3,0,0,9,0,0,0,6,0,0,10,8,5,2] [] Required := by
  refine priced 10000 [(53,p 0x1f7cf524daea94628f34618830c2),(696,p 0x1f6cc524baa990628f34518828c2),(160,p 0x195cb524aa688e628b24418820c2),(107,p 0x195ca524aa278c628b1c318818c2),(267,p 0x1754a52499e78c628b1c318818c2),(107,p 0x1754a52499e78c62891c318818c2)] ?_
  decide +kernel

theorem step1572 : Forces 16 158 10 [1,3,0,0,9,0,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4003⟩, step4004⟩, True.intro⟩, step4005⟩, step4006⟩, step4007⟩, True.intro⟩, step4008⟩, step4009⟩, step4010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4011 : Forces 16 158 11 [1,3,0,0,0,9,0,0,6,0,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524bae51cc4cf34618830c2),(4,p 0x7df6cc524baa49cc44f34518828c2),(4,p 0x7d95cb524aa641cc3cb24418820c2),(2,p 0x657294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step4012 : Forces 16 158 11 [1,3,10,0,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step8733 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925d728e626394834618830c2),(4,p 0x3efb662925d524e622394834518828c2),(4,p 0x3ecae5a9255320e61e294824418820c2),(2,p 0xcae529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8734 : Forces 16 158 12 [1,3,11,10,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step8735 : Forces 16 158 12 [1,3,0,10,11,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(256,p 0x1f7df31492eb94730939439c834618830c2),(129,p 0x1f7db31492ea92730839439c834618830c2),(256,p 0x1f7db31492ea92730839439c834518828c2),(128,p 0x1f7d92d492ea92730839439c834518828c2),(257,p 0xfb2b96a4954c839839ca24418820c2)] ?_
  decide +kernel

theorem step8736 : Forces 16 158 12 [1,3,0,10,0,9,11,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7df3d492e5a0e2d062641483c718838c2),(2,p 0x1f6d72d492a4a0e21061e314824418820c2),(1,p 0x1f6572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8737 : Forces 16 158 12 [1,3,0,10,0,9,0,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 10003 [(214,p 0x1f7df354918a41728e626414834618830c2),(72,p 0x1f7db314916a41728e626414834618830c2),(95,p 0x1f7db314916a41528e622394834618830c2),(286,p 0x1f7d92d4916a41524e61e39482c518828c2),(476,p 0x1f6572d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step8738 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 10004 [(417,p 0x1f7cf5a86ad25d728e626394834618830c2),(208,p 0x1f64b5a85ad255320e61e314824418820c2),(417,p 0x1f64b5a85ad25531ce61e314824418820c2),(208,p 0x1f64b5a85ad25531ce61a314824418820c2),(208,p 0x5ad644739c294a),(209,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step14495 : Forces 16 158 13 [1,3,0,10,0,9,0,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step14496 : Forces 16 158 13 [1,3,12,10,0,9,0,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step14497 : Forces 16 158 13 [1,3,0,10,12,9,0,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0xf9ec59f31492eb94730939439c83c618830c2),(176,p 0xf9ec59f31492eb94730939439c834618830c2),(175,p 0xf9ec59b31492ea92730839439c834618830c2),(176,p 0xf9ec59b31492ea92730839439c834518828c2),(175,p 0xf9ec5992d492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step20729 : Forces 16 158 15 [1,3,0,10,0,9,12,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20730 : Forces 16 158 15 [1,3,14,10,0,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9cc5972d49264a0e21061e3148),(1,p 0x6cc62cb96a49321071a2948),(2,p 0x14a508420294a)] ?_
  decide +kernel

theorem step20731 : Forces 16 158 15 [1,3,0,10,14,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20732 : Forces 16 158 15 [1,3,0,10,0,9,12,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1f358b2e5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step24635 : Forces 16 158 17 [1,3,0,10,0,9,12,0,6,14,11,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24636 : Forces 16 158 17 [1,3,16,10,0,9,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step24637 : Forces 16 158 17 [1,3,0,10,16,9,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step24638 : Forces 16 158 17 [1,3,0,10,0,9,12,16,6,14,11,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x7cf62c7b14318926414834618830c2),(667,p 0x1f358b1e314824418820c2),(333,p 0x1f318b1e314824418820c2)] ?_
  decide +kernel

theorem step24639 : Forces 16 158 17 [1,3,0,10,0,9,12,0,6,14,11,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22844 : Forces 16 158 16 [1,3,0,10,0,9,12,0,6,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step24635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24636⟩, True.intro⟩, step24637⟩, True.intro⟩, True.intro⟩, step24638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20733 : Forces 16 158 15 [1,3,0,10,0,9,12,0,6,14,11,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22844
  decide +kernel

theorem step20734 : Forces 16 158 15 [1,3,0,10,0,9,12,0,6,0,11,14,8,5,2] [] Required := by
  refine priced 9998 [(123,p 0x1f3d49325a0e2d062649483c718838c2),(165,p 0x1f3d492e5a0e29062639483c618830c2),(329,p 0x172d492a4a0e25061e31482c418820c2),(494,p 0x172d492a4a0e25061e314824418820c2),(741,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step18773 : Forces 16 158 14 [1,3,0,10,0,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20730⟩, True.intro⟩, step20731⟩, True.intro⟩, True.intro⟩, step20732⟩, True.intro⟩, step20733⟩, True.intro⟩, step20734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14498 : Forces 16 158 13 [1,3,0,10,0,9,12,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18773
  decide +kernel

theorem step14499 : Forces 16 158 13 [1,3,0,10,0,9,0,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 9997 [(339,p 0xf9ec59f354916a41728e626414834618830c2),(85,p 0xf9ec59b314916a41524e622394834618830c2),(84,p 0xf9ec5992d4916a41524e622394834518828c2),(170,p 0xf9ac5972d4914a41320e61e314824418820c2),(508,p 0xf98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step20735 : Forces 16 158 15 [1,3,0,10,0,9,0,0,6,12,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125d728e626394834618830c2),(4,p 0xf9ec58d62863125d524e622394834518828c2),(4,p 0x3e631655320e61e294824418820c2),(2,p 0x631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step20736 : Forces 16 158 15 [1,3,14,10,0,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step20737 : Forces 16 158 15 [1,3,0,10,14,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step20738 : Forces 16 158 15 [1,3,0,10,0,9,14,0,6,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step20739 : Forces 16 158 15 [1,3,0,10,0,9,0,14,6,12,11,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0x7cf62c7b143d8918c4172ce626414834618830c2),(926,p 0xe98c5931ce61a314824418820c2),(741,p 0x739c294a)] ?_
  decide +kernel

theorem step20740 : Forces 16 158 15 [1,3,0,10,0,9,0,0,6,12,11,14,8,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step18774 : Forces 16 158 14 [1,3,0,10,0,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20736⟩, True.intro⟩, step20737⟩, True.intro⟩, step20738⟩, step20739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14500 : Forces 16 158 13 [1,3,0,10,0,9,0,0,6,12,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18774
  decide +kernel

theorem step14501 : Forces 16 158 13 [1,3,0,10,0,9,0,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step8739 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step14495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14496⟩, True.intro⟩, step14497⟩, True.intro⟩, step14498⟩, step14499⟩, True.intro⟩, step14500⟩, True.intro⟩, step14501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8740 : Forces 16 158 12 [1,3,0,10,0,9,0,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 6 [(1,p 0xdb25a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step4013 : Forces 16 158 11 [1,3,0,10,0,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step8733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8734⟩, True.intro⟩, step8735⟩, True.intro⟩, step8736⟩, step8737⟩, True.intro⟩, step8738⟩, step8739⟩, step8740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4014 : Forces 16 158 11 [1,3,0,0,10,9,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(267,p 0x3efbe6a925d528e612728f34618830c2),(133,p 0x3efb662925d528e612728f34618830c2),(400,p 0x3efb662925d524e612728f34518828c2),(400,p 0x195d529492678e73091c318818c2)] ?_
  decide +kernel

end Pure16L158
