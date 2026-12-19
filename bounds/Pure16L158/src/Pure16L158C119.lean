import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8469 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41ca92628f34618830c2),(4,p 0x3efb662925ca41c990628f34518828c2),(4,p 0x3ecae5a9254941c88e628b24418820c2),(2,p 0xcae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8470 : Forces 16 158 12 [1,3,11,0,10,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8471 : Forces 16 158 12 [1,3,0,11,10,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(60,p 0x1f7df3d49325a0e54a31449883c718838c2),(479,p 0x1f7db31492e520e4c8314398834518828c2),(180,p 0x1f7d92d492e520e4c831439882c518828c2),(299,p 0x1f6d92d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step14108 : Forces 16 158 13 [1,3,0,0,10,11,8,0,6,0,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7df31492e5a0e290612828f34618830c2),(4,p 0x1f7db31492e520e250610828f34518828c2),(4,p 0xfb2b96a495250710830b24418820c2),(2,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14109 : Forces 16 158 13 [1,3,12,0,10,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14110 : Forces 16 158 13 [1,3,0,12,10,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(169,p 0xfbef9aa4972d0714830941442083c718838c2),(170,p 0x7df7cc524b96838a4184a0a34618830c2),(339,p 0x7df6cc524b948389418420a34518828c2),(339,p 0x3ecae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step14111 : Forces 16 158 13 [1,3,0,0,10,11,8,12,6,0,0,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df7cc5245a902d4714a30f34618830c2),(4,p 0x3efb662922d4814a38f34518828c2),(4,p 0x1f6572d4914a40b24418820c2),(2,p 0x32b94a5091c318818c2)] ?_
  decide +kernel

theorem step14112 : Forces 16 158 13 [1,3,0,0,10,11,8,0,6,12,0,0,9,5,2] [] Required := by
  refine priced 10003 [(131,p 0xfbe7ad43d6932620e2d061482933c718838c2),(261,p 0xfbe7ad43d692e5a0e29061482933c718838c2),(131,p 0xfbe7ad43d692e5a0e29061482913c718838c2),(327,p 0x6cb5ac99083891c318818c2),(392,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step18483 : Forces 16 158 14 [1,3,0,0,10,11,8,0,6,0,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18484 : Forces 16 158 14 [1,3,13,0,10,11,8,0,6,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18485 : Forces 16 158 14 [1,3,0,13,10,11,8,0,6,0,12,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18486 : Forces 16 158 14 [1,3,0,0,10,11,8,13,6,0,12,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18487 : Forces 16 158 14 [1,3,0,0,10,11,8,0,6,13,12,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18488 : Forces 16 158 14 [1,3,0,0,10,11,8,0,6,0,12,13,9,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step14113 : Forces 16 158 13 [1,3,0,0,10,11,8,0,6,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step18483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18484⟩, step18485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18486⟩, True.intro⟩, step18487⟩, True.intro⟩, step18488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14114 : Forces 16 158 13 [1,3,0,0,10,11,8,0,6,0,0,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step8472 : Forces 16 158 12 [1,3,0,0,10,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step14108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14109⟩, step14110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14111⟩, True.intro⟩, step14112⟩, step14113⟩, step14114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8473 : Forces 16 158 12 [1,3,0,0,10,0,8,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 99 [(3,p 0x1f7db314916a40b51c992628f2c518828c2),(2,p 0x1f7d92d4916a40a51c992628f2c518828c2),(3,p 0x1f7d92d4916a40a51c992628d2c518828c2),(4,p 0xfb2b96a48a52088e628b24418820c2),(1,p 0x6575ca52468c628b1c318818c2)] ?_
  decide +kernel

theorem step14115 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14116 : Forces 16 158 13 [1,3,12,0,10,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14117 : Forces 16 158 13 [1,3,0,12,10,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10003 [(100,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(67,p 0xfbe7ad439692e5a0e54931441883c718838c2),(300,p 0xfbe6ad431692e520e4c831439882c518828c2),(266,p 0xfba62d42d692e520e4c731439882c518828c2),(267,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step14118 : Forces 16 158 13 [1,3,0,0,10,12,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10006 [(471,p 0xfbe7ad43d692e5a0e29061482933c718838c2),(78,p 0x7d92d6a16b495250710830b24418820c2),(235,p 0x3ec96b50b5a4a92838b1c318818c2),(79,p 0x1f64b5a8992838b1c318818c2),(510,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14119 : Forces 16 158 13 [1,3,0,0,10,0,8,12,6,11,0,0,9,5,2] [] Required := by
  refine priced 5001 [(263,p 0xfbe6ad4316916b40b59c992628f2c518828c2),(88,p 0x7db316a16b48b5a0990628f2c518828c2),(263,p 0x3ec96b50b5a488e628b24418820c2),(88,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step18489 : Forces 16 158 14 [1,3,0,0,10,0,8,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step18490 : Forces 16 158 14 [1,3,13,0,10,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18491 : Forces 16 158 14 [1,3,0,13,10,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step18492 : Forces 16 158 14 [1,3,0,0,10,13,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step18493 : Forces 16 158 14 [1,3,0,0,10,0,8,13,6,11,12,0,9,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step18494 : Forces 16 158 14 [1,3,0,0,10,0,8,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step14120 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step18489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18490⟩, step18491⟩, True.intro⟩, step18492⟩, True.intro⟩, step18493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14121 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 40 [(1,p 0x7cf5a87ad264b41ca9462913c718838c2),(1,p 0x7cd5a862d254a41c990628f2c518828c2),(2,p 0x64b5a85ad254941c78e628b24418820c2),(1,p 0x64b5a85ad254941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8474 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step14115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14116⟩, step14117⟩, True.intro⟩, step14118⟩, True.intro⟩, step14119⟩, True.intro⟩, True.intro⟩, step14120⟩, step14121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14122 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14123 : Forces 16 158 13 [1,3,12,0,10,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14124 : Forces 16 158 13 [1,3,0,12,10,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18495 : Forces 16 158 14 [1,3,0,0,10,12,8,0,6,0,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18496 : Forces 16 158 14 [1,3,13,0,10,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18497 : Forces 16 158 14 [1,3,0,13,10,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18498 : Forces 16 158 14 [1,3,0,0,10,12,8,13,6,0,11,0,9,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18499 : Forces 16 158 14 [1,3,0,0,10,12,8,0,6,13,11,0,9,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step18500 : Forces 16 158 14 [1,3,0,0,10,12,8,0,6,0,11,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step14125 : Forces 16 158 13 [1,3,0,0,10,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18496⟩, step18497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18498⟩, True.intro⟩, step18499⟩, True.intro⟩, step18500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14126 : Forces 16 158 13 [1,3,0,0,10,0,8,12,6,0,11,0,9,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step18501 : Forces 16 158 14 [1,3,0,0,10,0,8,0,6,12,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step18502 : Forces 16 158 14 [1,3,13,0,10,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18503 : Forces 16 158 14 [1,3,0,13,10,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step18504 : Forces 16 158 14 [1,3,0,0,10,13,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step18505 : Forces 16 158 14 [1,3,0,0,10,0,8,13,6,12,11,0,9,5,2] [] Required := by
  refine priced 10001 [(426,p 0x1f3d8b1ac50c624992628f34518828c2),(425,p 0x1f3d8b1ac50c624990628f2c518828c2),(426,p 0xc63078c628b1c318818c2),(212,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step18506 : Forces 16 158 14 [1,3,0,0,10,0,8,0,6,12,11,13,9,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step14127 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18502⟩, step18503⟩, True.intro⟩, step18504⟩, True.intro⟩, step18505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14128 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8475 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step14122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14123⟩, step14124⟩, True.intro⟩, step14125⟩, True.intro⟩, step14126⟩, True.intro⟩, step14127⟩, True.intro⟩, step14128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8476 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 10002 [(455,p 0xfb662925ca41c990628f34518828c2),(454,p 0xfb6629254a41c990628d2c518828c2),(455,p 0xbaa52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3888 : Forces 16 158 11 [1,3,0,0,10,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step8469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8470⟩, step8471⟩, True.intro⟩, step8472⟩, True.intro⟩, step8473⟩, True.intro⟩, step8474⟩, step8475⟩, step8476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8477 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41c520c4cf34618830c2),(4,p 0x3efb662925ca41c4a0c44f34518828c2),(4,p 0x3ecae5a9254941c420c3cb24418820c2),(2,p 0x195ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step8478 : Forces 16 158 12 [1,3,11,0,0,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8479 : Forces 16 158 12 [1,3,0,11,0,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7df3d492e5a0e2d062641483c718838c2),(2,p 0x1f6d72d492a4a0e21061e314824418820c2),(1,p 0x1f6572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14129 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,0,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7df31492e5a0e290612828f34618830c2),(4,p 0x1f7db31492e520e250610828f34518828c2),(4,p 0xfb2b96a495250710830b24418820c2),(2,p 0x657294a1084091c318818c2)] ?_
  decide +kernel

theorem step14130 : Forces 16 158 13 [1,3,12,0,11,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14131 : Forces 16 158 13 [1,3,0,12,11,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10000 [(169,p 0xfbef9aa4972d0714830941442083c718838c2),(170,p 0x7df7cc524b96838a4184a0a34618830c2),(339,p 0x7df6cc524b948389418420a34518828c2),(339,p 0x3ecae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step14132 : Forces 16 158 13 [1,3,0,0,11,10,8,12,6,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step14133 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,12,0,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step18507 : Forces 16 158 14 [1,3,0,0,11,10,8,0,6,0,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18508 : Forces 16 158 14 [1,3,13,0,11,10,8,0,6,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18509 : Forces 16 158 14 [1,3,0,13,11,10,8,0,6,0,12,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18510 : Forces 16 158 14 [1,3,0,0,11,10,8,13,6,0,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18511 : Forces 16 158 14 [1,3,0,0,11,10,8,0,6,13,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18512 : Forces 16 158 14 [1,3,0,0,11,10,8,0,6,0,12,13,9,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step14134 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step18507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18508⟩, step18509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18510⟩, True.intro⟩, step18511⟩, True.intro⟩, step18512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14135 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,0,0,12,9,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step8480 : Forces 16 158 12 [1,3,0,0,11,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step14129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14130⟩, step14131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14132⟩, True.intro⟩, step14133⟩, step14134⟩, step14135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8481 : Forces 16 158 12 [1,3,0,0,0,10,8,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x7d95cb52452903cb24418820c2),(1666,p 0x657294a1a2108)] ?_
  decide +kernel

theorem step8482 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10007 [(165,p 0x1f7cf5a87ad264b41c5a0c5513c718838c2),(164,p 0x1f7cf5a87ad264b41c520c4d13c718838c2),(83,p 0x1f7cf5a87ad25cb41c520c4cf34618830c2),(246,p 0x1f64b5a85ad254941c420c3cd24418820c2),(330,p 0x1f64b5a85ad254941c420c3cb24418820c2),(205,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step14136 : Forces 16 158 13 [1,3,0,0,0,10,8,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14137 : Forces 16 158 13 [1,3,12,0,0,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14138 : Forces 16 158 13 [1,3,0,12,0,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0xf9ec59f3d492e5a0e2d062641483c718838c2),(2,p 0xf9ac5972d492a4a0e21061e314824418820c2),(1,p 0xf98c5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18513 : Forces 16 158 14 [1,3,0,0,12,10,8,0,6,0,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18514 : Forces 16 158 14 [1,3,13,0,12,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18515 : Forces 16 158 14 [1,3,0,13,12,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18516 : Forces 16 158 14 [1,3,0,0,12,10,8,13,6,0,11,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc5245a902d4714a30f34618830c2),(4,p 0x1f3d8b3662922d4814a38f34518828c2),(4,p 0xf98c5972d4914a40b24418820c2),(2,p 0x318c14a5091c318818c2)] ?_
  decide +kernel

theorem step18517 : Forces 16 158 14 [1,3,0,0,12,10,8,0,6,13,11,0,9,5,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step18518 : Forces 16 158 14 [1,3,0,0,12,10,8,0,6,0,11,13,9,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step14139 : Forces 16 158 13 [1,3,0,0,12,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18514⟩, step18515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18516⟩, True.intro⟩, step18517⟩, True.intro⟩, step18518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14140 : Forces 16 158 13 [1,3,0,0,0,10,8,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step14141 : Forces 16 158 13 [1,3,0,0,0,10,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step14142 : Forces 16 158 13 [1,3,0,0,0,10,8,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8483 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step14136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14137⟩, step14138⟩, step14139⟩, True.intro⟩, True.intro⟩, step14140⟩, True.intro⟩, step14141⟩, True.intro⟩, step14142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8484 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0xdb25a9254941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step3889 : Forces 16 158 11 [1,3,0,0,0,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step8477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8478⟩, step8479⟩, step8480⟩, True.intro⟩, True.intro⟩, step8481⟩, True.intro⟩, step8482⟩, step8483⟩, step8484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3890 : Forces 16 158 11 [1,3,0,0,0,0,8,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 7 9 12 15 16 ?_
  decide +kernel

theorem step3891 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 8 10 12 15 16 ?_
  decide +kernel

theorem step8485 : Forces 16 158 12 [1,3,0,0,0,0,8,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8486 : Forces 16 158 12 [1,3,11,0,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step14143 : Forces 16 158 13 [1,3,0,11,0,0,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step14144 : Forces 16 158 13 [1,3,12,11,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14145 : Forces 16 158 13 [1,3,0,11,12,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18519 : Forces 16 158 14 [1,3,0,11,0,12,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18520 : Forces 16 158 14 [1,3,13,11,0,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18521 : Forces 16 158 14 [1,3,0,11,13,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18522 : Forces 16 158 14 [1,3,0,11,0,12,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step22787 : Forces 16 158 16 [1,3,0,11,0,12,8,0,6,13,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22788 : Forces 16 158 16 [1,3,15,11,0,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step22789 : Forces 16 158 16 [1,3,0,11,15,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine priced 10005 [(111,p 0x3e7b163d8a1ec4972d0716830a4144a083c718838c2),(222,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(111,p 0x3e7b163d8a1ac4972d0716830941442083c718838c2),(223,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22790 : Forces 16 158 16 [1,3,0,11,0,12,8,15,6,13,10,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step22791 : Forces 16 158 16 [1,3,0,11,0,12,8,0,6,13,10,15,9,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step20651 : Forces 16 158 15 [1,3,0,11,0,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22788⟩, True.intro⟩, step22789⟩, True.intro⟩, True.intro⟩, step22790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18523 : Forces 16 158 14 [1,3,0,11,0,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20651
  decide +kernel

theorem step18524 : Forces 16 158 14 [1,3,0,11,0,12,8,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14146 : Forces 16 158 13 [1,3,0,11,0,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18520⟩, True.intro⟩, step18521⟩, True.intro⟩, True.intro⟩, step18522⟩, True.intro⟩, step18523⟩, True.intro⟩, step18524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14147 : Forces 16 158 13 [1,3,0,11,0,0,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec599314916a40b51caa639482c518828c2),(513,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(513,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step18525 : Forces 16 158 14 [1,3,0,11,0,0,8,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step18526 : Forces 16 158 14 [1,3,13,11,0,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18527 : Forces 16 158 14 [1,3,0,11,13,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 102 [(1,p 0x7cf62c7b143d892e5a0e54931441883c718838c2),(1,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(2,p 0x3e7b16318a2e520e4c831439882c518828c2),(6,p 0x3e7b16318a2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step22792 : Forces 16 158 16 [1,3,0,11,0,13,8,0,6,12,10,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22793 : Forces 16 158 16 [1,3,15,11,0,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step22794 : Forces 16 158 16 [1,3,0,11,15,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 11 28 ?_
  decide +kernel

theorem step22795 : Forces 16 158 16 [1,3,0,11,0,13,8,15,6,12,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step22796 : Forces 16 158 16 [1,3,0,11,0,13,8,0,6,12,10,15,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step20652 : Forces 16 158 15 [1,3,0,11,0,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step22792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22793⟩, True.intro⟩, step22794⟩, True.intro⟩, True.intro⟩, step22795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18528 : Forces 16 158 14 [1,3,0,11,0,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20652
  decide +kernel

theorem step18529 : Forces 16 158 14 [1,3,0,11,0,0,8,13,6,12,10,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624aa6394834618830c2),(4,p 0x1f3d8b1ac50c6249a2394834518828c2),(4,p 0x7cc62c89e294824418820c2),(2,p 0x318c1a294a1c318818c2)] ?_
  decide +kernel

theorem step18530 : Forces 16 158 14 [1,3,0,11,0,0,8,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step14148 : Forces 16 158 13 [1,3,0,11,0,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18526⟩, True.intro⟩, step18527⟩, step18528⟩, True.intro⟩, step18529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14149 : Forces 16 158 13 [1,3,0,11,0,0,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8487 : Forces 16 158 12 [1,3,0,11,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step14143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14144⟩, True.intro⟩, step14145⟩, step14146⟩, True.intro⟩, step14147⟩, True.intro⟩, step14148⟩, True.intro⟩, step14149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14150 : Forces 16 158 13 [1,3,0,0,11,0,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14151 : Forces 16 158 13 [1,3,12,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14152 : Forces 16 158 13 [1,3,0,12,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18531 : Forces 16 158 14 [1,3,0,0,11,12,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18532 : Forces 16 158 14 [1,3,13,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18533 : Forces 16 158 14 [1,3,0,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18534 : Forces 16 158 14 [1,3,0,0,11,12,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18535 : Forces 16 158 14 [1,3,0,0,11,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step18536 : Forces 16 158 14 [1,3,0,0,11,12,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step14153 : Forces 16 158 13 [1,3,0,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18532⟩, step18533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18534⟩, True.intro⟩, step18535⟩, True.intro⟩, step18536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14154 : Forces 16 158 13 [1,3,0,0,11,0,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step18537 : Forces 16 158 14 [1,3,0,0,11,0,8,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step18538 : Forces 16 158 14 [1,3,13,0,11,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18539 : Forces 16 158 14 [1,3,0,13,11,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(73,p 0x7cf62c7b143d89325a0e5ca31449883c718838c2),(129,p 0x7cf62c7b143d892e5a0e54931441883c718838c2),(734,p 0x3e7b16318a2e520e4c731439882c518828c2),(92,p 0x18c61321071e318a24318818c2)] ?_
  decide +kernel

theorem step18540 : Forces 16 158 14 [1,3,0,0,11,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18541 : Forces 16 158 14 [1,3,0,0,11,0,8,13,6,12,10,0,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624a92628f34618830c2),(4,p 0x1f3d8b1ac50c624990628f34518828c2),(4,p 0x7cc62c88e628b24418820c2),(2,p 0x318c0c63091c318818c2)] ?_
  decide +kernel

theorem step18542 : Forces 16 158 14 [1,3,0,0,11,0,8,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step14155 : Forces 16 158 13 [1,3,0,0,11,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18538⟩, step18539⟩, True.intro⟩, step18540⟩, True.intro⟩, step18541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14156 : Forces 16 158 13 [1,3,0,0,11,0,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8488 : Forces 16 158 12 [1,3,0,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step14150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14151⟩, step14152⟩, True.intro⟩, step14153⟩, True.intro⟩, step14154⟩, True.intro⟩, step14155⟩, True.intro⟩, step14156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14157 : Forces 16 158 13 [1,3,0,0,0,11,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14158 : Forces 16 158 13 [1,3,12,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step18543 : Forces 16 158 14 [1,3,0,12,0,11,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18544 : Forces 16 158 14 [1,3,13,12,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18545 : Forces 16 158 14 [1,3,0,12,13,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18546 : Forces 16 158 14 [1,3,0,12,0,11,8,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18547 : Forces 16 158 14 [1,3,0,12,0,11,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18548 : Forces 16 158 14 [1,3,0,12,0,11,8,0,6,0,10,13,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14159 : Forces 16 158 13 [1,3,0,12,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18544⟩, True.intro⟩, step18545⟩, True.intro⟩, True.intro⟩, step18546⟩, True.intro⟩, step18547⟩, True.intro⟩, step18548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18549 : Forces 16 158 14 [1,3,0,0,12,11,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18550 : Forces 16 158 14 [1,3,13,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18551 : Forces 16 158 14 [1,3,0,13,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18552 : Forces 16 158 14 [1,3,0,0,12,11,8,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18553 : Forces 16 158 14 [1,3,0,0,12,11,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step18554 : Forces 16 158 14 [1,3,0,0,12,11,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step14160 : Forces 16 158 13 [1,3,0,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step18549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18550⟩, step18551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18552⟩, True.intro⟩, step18553⟩, True.intro⟩, step18554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14161 : Forces 16 158 13 [1,3,0,0,0,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(49,p 0xf9ec59f354916a40b51c528c4cf2c518828c2),(50,p 0x7cf62cd98a48b5205a8e4cf2c518828c2),(518,p 0x7cf62cc96a48b5205a8e4cf2c518828c2),(50,p 0x7cf62cc96a48b5205a8e4cf24418820c2),(49,p 0x7cf62cc96a48b520528e44b24418820c2),(642,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step14162 : Forces 16 158 13 [1,3,0,0,0,11,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14163 : Forces 16 158 13 [1,3,0,0,0,11,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8489 : Forces 16 158 12 [1,3,0,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step14157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14158⟩, step14159⟩, step14160⟩, True.intro⟩, True.intro⟩, step14161⟩, True.intro⟩, step14162⟩, True.intro⟩, step14163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8490 : Forces 16 158 12 [1,3,0,0,0,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f3d8b3262922d4816a39344f2c518828c2),(477,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step8491 : Forces 16 158 12 [1,3,0,0,0,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine priced 99 [(2,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(4,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(2,p 0x1f3d8b18c50c624b9483933cf2c518828c2),(1,p 0x318c10840f2c91c318818c2),(3,p 0x10840f2c91c318818c2),(1,p 0x10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8492 : Forces 16 158 12 [1,3,0,0,0,0,8,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3892 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step8485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8486⟩, step8487⟩, step8488⟩, step8489⟩, True.intro⟩, step8490⟩, True.intro⟩, step8491⟩, True.intro⟩, step8492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3893 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 9999 [(212,p 0x1f7cd524a94839344f34518828c2),(42,p 0x1f6cc524a94839344f34518828c2),(85,p 0x1f6cc524a9483933cf34518828c2),(212,p 0x1f6cc524a9483933cf2c518828c2),(42,p 0x1f64b524a9483933cf24418820c2),(466,p 0x195cb524a9283913cb24418820c2),(551,p 0x195ca524992838f3cb1c318818c2),(127,p 0xa5286962108)] ?_
  decide +kernel

theorem step795 : Forces 16 158 9 [1,3,0,0,0,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x1f7df7cd52462905d54d134618830c2),(151,p 0x1f7df74c52462905554cf34618830c2),(455,p 0x1f7df64b5245a9055344d2c518828c2),(151,p 0x1f7d95cb5245a904d33cd24418820c2),(152,p 0x1f7d95cb52452904d134b24418820c2),(151,p 0xfb2baa52923cd3491c318818c2)] ?_
  decide +kernel

end Pure16L158
