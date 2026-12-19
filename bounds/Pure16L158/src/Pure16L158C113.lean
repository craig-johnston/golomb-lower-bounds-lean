import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8325 : Forces 16 158 12 [1,3,9,0,10,0,8,0,6,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step8326 : Forces 16 158 12 [1,3,9,11,10,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step8327 : Forces 16 158 12 [1,3,9,0,10,11,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3efbed98a497290714830941478c41862083102),(1,p 0x3efbed98a497290712830941478c41862083102),(1,p 0x3efbec98a497290712830941478c41852082902),(2,p 0x1f65754a5244a10),(5,p 0x36cae5294)] ?_
  decide +kernel

theorem step8328 : Forces 16 158 12 [1,3,9,0,10,0,8,11,6,0,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbec98a48b5205a8e4c931478c41862083102),(6,p 0x3efbec98a48b520528e4c931468a41852082902),(1,p 0x3efb2c96a48b520528e4c931468a41852082902),(2,p 0x3efb2c96a48b520528e4c731458a41852082902),(1,p 0x1f7d95cb524529044731458841842082102),(3,p 0xfb2b94a5063182108),(4,p 0x6d95ca528318c)] ?_
  decide +kernel

theorem step8329 : Forces 16 158 12 [1,3,9,0,10,0,8,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x3efb262d42d692a520e44731468a41852082902),(2222,p 0x36c96b588420318c),(1111,p 0x1b64b5ac318c),(1112,p 0x5ad6)] ?_
  decide +kernel

theorem step20601 : Forces 16 158 15 [1,3,9,0,10,0,8,0,6,0,11,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20602 : Forces 16 158 15 [1,3,9,14,10,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step22636 : Forces 16 158 16 [1,3,9,0,10,14,8,0,6,0,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22637 : Forces 16 158 16 [1,3,9,15,10,14,8,0,6,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step22638 : Forces 16 158 16 [1,3,9,0,10,14,8,15,6,0,11,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x3ef9ec599314916a40a51c78a41852082902),(666,p 0xfb663165cb52458841842082102),(1334,p 0x6cc6305294)] ?_
  decide +kernel

theorem step22639 : Forces 16 158 16 [1,3,9,0,10,14,8,0,6,15,11,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step22640 : Forces 16 158 16 [1,3,9,0,10,14,8,0,6,0,11,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ed60f6acc98a497290712830841478a41852082902),(1,p 0xd6b45294)] ?_
  decide +kernel

theorem step22641 : Forces 16 158 16 [1,3,9,0,10,14,8,0,6,0,11,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step20603 : Forces 16 158 15 [1,3,9,0,10,14,8,0,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22638⟩, True.intro⟩, step22639⟩, True.intro⟩, step22640⟩, step22641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20604 : Forces 16 158 15 [1,3,9,0,10,0,8,14,6,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(256,p 0x1f7cf62cc98a48b5205a8e4c931478c41852082902),(257,p 0x1f7cf62cc98a48b520528e4c831478a41852082902),(256,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(257,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(769,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22642 : Forces 16 158 16 [1,3,9,0,10,0,8,0,6,14,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22643 : Forces 16 158 16 [1,3,9,15,10,0,8,0,6,14,11,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step22644 : Forces 16 158 16 [1,3,9,0,10,15,8,0,6,14,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step22645 : Forces 16 158 16 [1,3,9,0,10,0,8,15,6,14,11,0,0,5,2] [] Required := by
  refine priced 10001 [(851,p 0x3ef9ec58c62863124c831468a41852082902),(426,p 0xfb6631644731458841842082102),(212,p 0xf98c6073182108)] ?_
  decide +kernel

theorem step22646 : Forces 16 158 16 [1,3,9,0,10,0,8,0,6,14,11,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step22647 : Forces 16 158 16 [1,3,9,0,10,0,8,0,6,14,11,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20605 : Forces 16 158 15 [1,3,9,0,10,0,8,0,6,14,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22643⟩, True.intro⟩, step22644⟩, True.intro⟩, step22645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22646⟩, step22647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20606 : Forces 16 158 15 [1,3,9,0,10,0,8,0,6,0,11,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1f3dac1ed59931492e520e4c831478a41852082902),(527,p 0x1f3dac1ed59931492a520e4c831468a41852082902),(526,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22648 : Forces 16 158 16 [1,3,9,0,10,0,8,0,6,0,11,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22649 : Forces 16 158 16 [1,3,9,15,10,0,8,0,6,0,11,0,14,5,2] [] Required := by
  refine priced 10004 [(233,p 0x7cf62cf98a4972d072a418a1cc40c61863083182),(232,p 0x1f3d8b3662925ca41c99062873103186),(233,p 0xf9ec59b2d492e520e4c73143988),(232,p 0xf98c5972d492a4a0e4473143188),(233,p 0xe98c5972d492a4a0e4473143188)] ?_
  decide +kernel

theorem step24470 : Forces 16 158 17 [1,3,9,0,10,15,8,0,6,0,11,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24471 : Forces 16 158 17 [1,3,9,16,10,15,8,0,6,0,11,0,14,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step24472 : Forces 16 158 17 [1,3,9,0,10,15,8,16,6,0,11,0,14,5,2] [] Required := by
  refine priced 10004 [(323,p 0xf9ec59b314916a40b51c78c41862083102),(645,p 0xf9ec599314916a40a51c68a41852082902),(645,p 0x5294)] ?_
  decide +kernel

theorem step24473 : Forces 16 158 17 [1,3,9,0,10,15,8,0,6,16,11,0,14,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24474 : Forces 16 158 17 [1,3,9,0,10,15,8,0,6,0,11,16,14,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a497290712830841468a41852082902),(555,p 0x64c524a94838941868a41852082902)] ?_
  decide +kernel

theorem step22650 : Forces 16 158 16 [1,3,9,0,10,15,8,0,6,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step24470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24472⟩, True.intro⟩, step24473⟩, True.intro⟩, step24474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22651 : Forces 16 158 16 [1,3,9,0,10,0,8,15,6,0,11,0,14,5,2] [] Required := by
  refine collision 7 9 12 15 21 ?_
  decide +kernel

theorem step22652 : Forces 16 158 16 [1,3,9,0,10,0,8,0,6,15,11,0,14,5,2] [] Required := by
  refine collision 8 10 12 15 21 ?_
  decide +kernel

theorem step22653 : Forces 16 158 16 [1,3,9,0,10,0,8,0,6,0,11,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20607 : Forces 16 158 15 [1,3,9,0,10,0,8,0,6,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step22648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22649⟩, True.intro⟩, step22650⟩, True.intro⟩, step22651⟩, True.intro⟩, step22652⟩, True.intro⟩, step22653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18338 : Forces 16 158 14 [1,3,9,0,10,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20602⟩, True.intro⟩, step20603⟩, True.intro⟩, step20604⟩, True.intro⟩, step20605⟩, True.intro⟩, step20606⟩, step20607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13928 : Forces 16 158 13 [1,3,9,0,10,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18338
  decide +kernel

theorem step8330 : Forces 16 158 12 [1,3,9,0,10,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13928
  decide +kernel

theorem step8331 : Forces 16 158 12 [1,3,9,0,10,0,8,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(44,p 0x3e7b587df3d49325a0e54a31478e41872083902),(133,p 0x3e7b587db31492e520e54931478c41862083102),(841,p 0x3e7b587d931492a520e4c831468a41852082902),(177,p 0xd6b4b94a508420318c),(265,p 0x1ad68a528318c),(177,p 0xa528318c)] ?_
  decide +kernel

theorem step8332 : Forces 16 158 12 [1,3,9,0,10,0,8,0,6,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step3833 : Forces 16 158 11 [1,3,9,0,10,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8326⟩, True.intro⟩, step8327⟩, True.intro⟩, step8328⟩, True.intro⟩, step8329⟩, step8330⟩, step8331⟩, step8332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8333 : Forces 16 158 12 [1,3,9,0,0,10,8,0,6,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e29062678c41862083102),(4,p 0x7df7db31492e520e25062278c41852082902),(4,p 0x7df6572d492a4a0e21061e58841842082102),(2,p 0x3ecae52942108162108)] ?_
  decide +kernel

theorem step8334 : Forces 16 158 12 [1,3,9,11,0,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x3efbed98a4972d071483131ca40e51872883942),(268,p 0x3efbec98a495290712830f1ca40c51862883142),(714,p 0x7df6572d492a4a0e21061e2948),(804,p 0x3ecb2b96a49321071a2948)] ?_
  decide +kernel

theorem step8335 : Forces 16 158 12 [1,3,9,0,11,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3efbed98a497290714830941478c41862083102),(1,p 0x3efbed98a497290712830941478c41862083102),(1,p 0x3efbec98a497290712830941478c41852082902),(2,p 0x1f65754a5244a10),(5,p 0x36cae5294)] ?_
  decide +kernel

theorem step8336 : Forces 16 158 12 [1,3,9,0,0,10,8,11,6,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x3efbef9aa48c5205a8e29462688e41872083902),(28,p 0x3efbef98a48c5205a8e29462678e41872083902),(15,p 0x3efbef98a48b5205a8e29462678e41872083902),(36,p 0x3efbef98a48b5205a8e29462678c41862083102),(12,p 0x3efbef98a48b5205a8e29462278c41862083102),(43,p 0x3efbed98a48b5205a8e29462278c41862083102),(130,p 0x1f7df6cc5245a9029472278c41862083102),(24,p 0x1f7df6cc5245a9029472268c41862083102),(131,p 0x1f7df6cc5245a9029472268c41852082902),(185,p 0xfbedb25a9229481e58a41852082902),(130,p 0xfbecb25a9229481e58841842082102),(24,p 0xfb6cb25a9229481e58841842082102),(131,p 0xfb6cae5a9229481e58841842082102),(370,p 0x7db65729491a48841842082102),(1103,p 0x6d95ca528294a)] ?_
  decide +kernel

theorem step8337 : Forces 16 158 12 [1,3,9,0,0,10,8,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 10001 [(345,p 0x3efbe7ad43d69325a0e2d062a88e41872083902),(689,p 0x3efb25ad42d692a4a0e21061e58841842082102),(690,p 0x6d92d6b162108)] ?_
  decide +kernel

theorem step20608 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,0,11,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20609 : Forces 16 158 15 [1,3,9,14,0,10,8,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f6cc62cb96a49325071e2948)] ?_
  decide +kernel

theorem step22654 : Forces 16 158 16 [1,3,9,0,14,10,8,0,6,0,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22655 : Forces 16 158 16 [1,3,9,15,14,10,8,0,6,0,11,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step22656 : Forces 16 158 16 [1,3,9,0,14,10,8,15,6,0,11,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x3ef9ec599314916a40a51c78a41852082902),(666,p 0xfb663165cb52458841842082102),(1334,p 0x6cc6305294)] ?_
  decide +kernel

theorem step22657 : Forces 16 158 16 [1,3,9,0,14,10,8,0,6,15,11,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step24475 : Forces 16 158 17 [1,3,9,0,14,10,8,0,6,0,11,15,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed60f6acf98a4972d0714830941478c41862083102),(4,p 0xf9ed60f6acd98a497290712830841478c41852082902),(4,p 0x3e7b585cb524a92838841858841842082102),(2,p 0x3dad14a5084202108)] ?_
  decide +kernel

theorem step24476 : Forces 16 158 17 [1,3,9,16,14,10,8,0,6,0,11,15,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b567cc524b96838a4184a0a),(4,p 0x7cf6b07b566cc524b948389418420a),(4,p 0x1f3dac2e5a9254941c420c),(2,p 0x1ed68a5284210)] ?_
  decide +kernel

theorem step24477 : Forces 16 158 17 [1,3,9,0,14,10,8,16,6,0,11,15,0,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step25707 : Forces 16 158 18 [1,3,9,0,14,10,8,0,6,16,11,15,0,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5172d0714830941478c41862083102),(4,p 0x3e7b583dab1ad517290712830841478c41852082902),(4,p 0x7cf6b0a92838841858841842082102),(2,p 0x1ed6884202108)] ?_
  decide +kernel

theorem step25708 : Forces 16 158 18 [1,3,9,17,14,10,8,0,6,16,11,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step25709 : Forces 16 158 18 [1,3,9,0,14,10,8,17,6,16,11,15,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3dac1ed58d6a878c41862083102),(2308,p 0x6b5a)] ?_
  decide +kernel

theorem step25710 : Forces 16 158 18 [1,3,9,0,14,10,8,0,6,16,11,15,17,5,2] [] Required := by
  refine collision 4 6 12 15 24 ?_
  decide +kernel

theorem step24478 : Forces 16 158 17 [1,3,9,0,14,10,8,0,6,16,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step25707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25711 : Forces 16 158 18 [1,3,9,0,14,10,8,0,6,0,11,15,16,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25712 : Forces 16 158 18 [1,3,9,17,14,10,8,0,6,0,11,15,16,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step25713 : Forces 16 158 18 [1,3,9,0,14,10,8,17,6,0,11,15,16,5,2] [] Required := by
  refine collision 7 9 12 15 23 ?_
  decide +kernel

theorem step25714 : Forces 16 158 18 [1,3,9,0,14,10,8,0,6,17,11,15,16,5,2] [] Required := by
  refine collision 8 10 12 15 23 ?_
  decide +kernel

theorem step24479 : Forces 16 158 17 [1,3,9,0,14,10,8,0,6,0,11,15,16,5,2] [] Required := by
  refine splitGap ?_ step25711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25713⟩, True.intro⟩, step25714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22658 : Forces 16 158 16 [1,3,9,0,14,10,8,0,6,0,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step24475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24477⟩, True.intro⟩, step24478⟩, True.intro⟩, True.intro⟩, step24479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24480 : Forces 16 158 17 [1,3,9,0,14,10,8,0,6,0,11,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24481 : Forces 16 158 17 [1,3,9,16,14,10,8,0,6,0,11,0,15,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24482 : Forces 16 158 17 [1,3,9,0,14,10,8,16,6,0,11,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24483 : Forces 16 158 17 [1,3,9,0,14,10,8,0,6,16,11,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step25715 : Forces 16 158 18 [1,3,9,0,14,10,8,0,6,0,11,16,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25716 : Forces 16 158 18 [1,3,9,17,14,10,8,0,6,0,11,16,15,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step25717 : Forces 16 158 18 [1,3,9,0,14,10,8,17,6,0,11,16,15,5,2] [] Required := by
  refine collision 6 9 11 13 31 ?_
  decide +kernel

theorem step26142 : Forces 16 158 20 [1,3,9,0,14,10,8,0,6,17,11,16,15,5,2] [19] Required := by
  refine priced 118 [(4,p 0x172d0714830941478c41862083102),(4,p 0x17290712830841478c41852082902),(4,p 0xa92838841858841842082102),(2,p 0x84202108)] ?_
  decide +kernel

theorem step26143 : Forces 16 158 20 [1,3,9,19,14,10,8,0,6,17,11,16,15,5,2] [] Required := by
  refine collision 1 4 11 13 31 ?_
  decide +kernel

theorem step26144 : Forces 16 158 20 [1,3,9,0,14,10,8,19,6,17,11,16,15,5,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step26101 : Forces 16 158 19 [1,3,9,0,14,10,8,0,6,17,11,16,15,5,2] [] Required := by
  refine splitGap ?_ step26142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25718 : Forces 16 158 18 [1,3,9,0,14,10,8,0,6,17,11,16,15,5,2] [] Required := by
  refine advance 5 7 ?_ step26101
  decide +kernel

theorem step24484 : Forces 16 158 17 [1,3,9,0,14,10,8,0,6,0,11,16,15,5,2] [] Required := by
  refine splitGap ?_ step25715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25717⟩, True.intro⟩, step25718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22659 : Forces 16 158 16 [1,3,9,0,14,10,8,0,6,0,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step24480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24482⟩, True.intro⟩, step24483⟩, True.intro⟩, step24484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20610 : Forces 16 158 15 [1,3,9,0,14,10,8,0,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22656⟩, True.intro⟩, step22657⟩, True.intro⟩, step22658⟩, step22659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20611 : Forces 16 158 15 [1,3,9,0,0,10,8,14,6,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xfbe7b1664c5245a9029472268c41852082902),(834,p 0xfb263165ca5246922106)] ?_
  decide +kernel

theorem step22660 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,14,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(4,p 0x1f7cf62c6b1431892e520e25062278c41852082902),(4,p 0x7df318b2a4a0e21061e58841842082102),(2,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step22661 : Forces 16 158 16 [1,3,9,15,0,10,8,0,6,14,11,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xfb263164c841c314a)] ?_
  decide +kernel

theorem step22662 : Forces 16 158 16 [1,3,9,0,15,10,8,0,6,14,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step22663 : Forces 16 158 16 [1,3,9,0,0,10,8,15,6,14,11,0,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0x1f7cf62c6b1431892678c41862083102),(227,p 0x7d9318b1a48841842082102),(1591,p 0x1f64c62c6922106)] ?_
  decide +kernel

theorem step22664 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,14,11,15,0,5,2] [] Required := by
  refine priced 21 [(1,p 0xf9ed60f6ac7b543da9325a0e2d062678e41872083902),(1,p 0x1f3dac2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step22665 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,14,11,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20612 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,14,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22661⟩, step22662⟩, True.intro⟩, True.intro⟩, step22663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22664⟩, step22665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22666 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,0,11,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step22667 : Forces 16 158 16 [1,3,9,15,0,10,8,0,6,0,11,14,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xf9ed60f6acc98a497290712830f1ca40c51852882942),(1,p 0x3e7b5835ab32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step22668 : Forces 16 158 16 [1,3,9,0,15,10,8,0,6,0,11,14,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step22669 : Forces 16 158 16 [1,3,9,0,0,10,8,15,6,0,11,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b07b5664c5245a9029472268a41852082902)] ?_
  decide +kernel

theorem step24485 : Forces 16 158 17 [1,3,9,0,0,10,8,0,6,15,11,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step24486 : Forces 16 158 17 [1,3,9,16,0,10,8,0,6,15,11,14,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step24487 : Forces 16 158 17 [1,3,9,0,16,10,8,0,6,15,11,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step24488 : Forces 16 158 17 [1,3,9,0,0,10,8,16,6,15,11,14,0,5,2] [] Required := by
  refine collision 5 9 9 12 40 ?_
  decide +kernel

theorem step24489 : Forces 16 158 17 [1,3,9,0,0,10,8,0,6,15,11,14,16,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step22670 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,15,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step24485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24486⟩, step24487⟩, True.intro⟩, True.intro⟩, step24488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22671 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,0,11,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step20613 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,0,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step22666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22667⟩, step22668⟩, True.intro⟩, True.intro⟩, step22669⟩, True.intro⟩, step22670⟩, True.intro⟩, True.intro⟩, step22671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20614 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,0,11,0,14,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xf98c5972d49264a0e21061e58841842082102),(1666,p 0x318c2a52922108162108)] ?_
  decide +kernel

theorem step18339 : Forces 16 158 14 [1,3,9,0,0,10,8,0,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20609⟩, step20610⟩, True.intro⟩, True.intro⟩, step20611⟩, True.intro⟩, step20612⟩, True.intro⟩, step20613⟩, step20614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13929 : Forces 16 158 13 [1,3,9,0,0,10,8,0,6,0,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18339
  decide +kernel

theorem step8338 : Forces 16 158 12 [1,3,9,0,0,10,8,0,6,0,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13929
  decide +kernel

theorem step20615 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,0,0,11,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3e7b587df31492e5a0e29062678c41862083102),(4,p 0x3e7b587db31492e520e25062278c41852082902),(4,p 0x3e7b586572d492a4a0e21061e58841842082102),(2,p 0x3dad2e52942108162108)] ?_
  decide +kernel

theorem step20616 : Forces 16 158 15 [1,3,9,14,0,10,8,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f3dac36c96a495250712830f18a40c51852882942),(1,p 0x3e7b586572d492a4a0e21061e2948)] ?_
  decide +kernel

theorem step20617 : Forces 16 158 15 [1,3,9,0,14,10,8,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x1f3dac3ed98a497290714830941478c41862083102),(357,p 0xf9ed6195cb524a92838841858841842082102),(715,p 0xf9ed6195cb524992838841858841842082102),(1428,p 0x2e5294)] ?_
  decide +kernel

theorem step20618 : Forces 16 158 15 [1,3,9,0,0,10,8,14,6,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0xf9ed61f64c5245a9029472268c41852082902),(666,p 0x7cf6b0cae5a9229481e58841842082102),(667,p 0x5ca528294a)] ?_
  decide +kernel

theorem step22672 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,14,0,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e29062678c41862083102),(4,p 0x1f3dac3e6ad431692e520e25062278c41852082902),(4,p 0x1f3dac325ad42d692a4a0e21061e58841842082102),(2,p 0xf6b45ad62108162108)] ?_
  decide +kernel

theorem step22673 : Forces 16 158 16 [1,3,9,15,0,10,8,0,6,14,0,11,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ed61f316a18b495290712830f1ca40c51862883142),(833,p 0x1f3dac325ad42d692a4a0e21061e2948)] ?_
  decide +kernel

theorem step24490 : Forces 16 158 17 [1,3,9,0,15,10,8,0,6,14,0,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step24491 : Forces 16 158 17 [1,3,9,16,15,10,8,0,6,14,0,11,0,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step24492 : Forces 16 158 17 [1,3,9,0,15,10,8,16,6,14,0,11,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xf9ed61f316a18b48b5a078c41862083102),(4,p 0x7cf6b0c96b50b5a458841842082102)] ?_
  decide +kernel

theorem step25719 : Forces 16 158 18 [1,3,9,0,15,10,8,0,6,14,16,11,0,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5172d0714830941478c41862083102),(4,p 0x3e7b583dab1ad517290712830841478c41852082902),(4,p 0x7cf6b0a92838841858841842082102),(2,p 0x1ed6884202108)] ?_
  decide +kernel

theorem step25720 : Forces 16 158 18 [1,3,9,17,15,10,8,0,6,14,16,11,0,5,2] [] Required := by
  refine collision 2 5 9 12 41 ?_
  decide +kernel

theorem step25721 : Forces 16 158 18 [1,3,9,0,15,10,8,17,6,14,16,11,0,5,2] [] Required := by
  refine collision 5 9 9 12 41 ?_
  decide +kernel

theorem step25722 : Forces 16 158 18 [1,3,9,0,15,10,8,0,6,14,16,11,17,5,2] [] Required := by
  refine collision 4 7 11 14 33 ?_
  decide +kernel

theorem step24493 : Forces 16 158 17 [1,3,9,0,15,10,8,0,6,14,16,11,0,5,2] [] Required := by
  refine splitGap ?_ step25719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24494 : Forces 16 158 17 [1,3,9,0,15,10,8,0,6,14,0,11,16,5,2] [] Required := by
  refine priced 10000 [(1333,p 0xc96b50b5a4a92838841858841842082102),(667,p 0x325ad44c841c58841842082102)] ?_
  decide +kernel

theorem step22674 : Forces 16 158 16 [1,3,9,0,15,10,8,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step24490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24492⟩, True.intro⟩, True.intro⟩, step24493⟩, True.intro⟩, step24494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22675 : Forces 16 158 16 [1,3,9,0,0,10,8,15,6,14,0,11,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x1f3dac3662d431691e68a41852082902),(1053,p 0x1f3dac325ad42d691e58841842082102)] ?_
  decide +kernel

theorem step22676 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,14,15,11,0,5,2] [] Required := by
  refine priced 10000 [(192,p 0xf9ed60f6ac7b5435a9325a0e29062678e41872083902),(193,p 0x3e7b583dab2a520e25061e78c41852082902),(961,p 0x1f3dac2a4a0e21061e58841842082102)] ?_
  decide +kernel

theorem step22677 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,14,0,11,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20619 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,14,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22673⟩, step22674⟩, True.intro⟩, True.intro⟩, step22675⟩, True.intro⟩, True.intro⟩, step22676⟩, True.intro⟩, step22677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22678 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,0,14,11,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step22679 : Forces 16 158 16 [1,3,9,15,0,10,8,0,6,0,14,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xf9ed60f6acc98a497290712830f1ca40c51852882942),(1,p 0x3e7b5835ab32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step22680 : Forces 16 158 16 [1,3,9,0,15,10,8,0,6,0,14,11,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step22681 : Forces 16 158 16 [1,3,9,0,0,10,8,15,6,0,14,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b07b5664c5245a9029472268a41852082902)] ?_
  decide +kernel

theorem step24495 : Forces 16 158 17 [1,3,9,0,0,10,8,0,6,15,14,11,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step24496 : Forces 16 158 17 [1,3,9,16,0,10,8,0,6,15,14,11,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step25723 : Forces 16 158 18 [1,3,9,0,16,10,8,0,6,15,14,11,0,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5172d0714830941478c41862083102),(4,p 0x3e7b583dab1ad517290712830841478c41852082902),(4,p 0x7cf6b0a92838841858841842082102),(2,p 0x1ed6884202108)] ?_
  decide +kernel

theorem step25724 : Forces 16 158 18 [1,3,9,17,16,10,8,0,6,15,14,11,0,5,2] [] Required := by
  refine collision 1 4 9 11 29 ?_
  decide +kernel

theorem step25725 : Forces 16 158 18 [1,3,9,0,16,10,8,17,6,15,14,11,0,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step25726 : Forces 16 158 18 [1,3,9,0,16,10,8,0,6,15,14,11,17,5,2] [] Required := by
  refine collision 8 11 11 15 35 ?_
  decide +kernel

theorem step24497 : Forces 16 158 17 [1,3,9,0,16,10,8,0,6,15,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step25723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24498 : Forces 16 158 17 [1,3,9,0,0,10,8,16,6,15,14,11,0,5,2] [] Required := by
  refine collision 5 9 9 12 40 ?_
  decide +kernel

theorem step24499 : Forces 16 158 17 [1,3,9,0,0,10,8,0,6,15,14,11,16,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step22682 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,15,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step24495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24496⟩, step24497⟩, True.intro⟩, True.intro⟩, step24498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22683 : Forces 16 158 16 [1,3,9,0,0,10,8,0,6,0,14,11,15,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step20620 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,0,14,11,0,5,2] [] Required := by
  refine splitGap ?_ step22678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22679⟩, step22680⟩, True.intro⟩, True.intro⟩, step22681⟩, True.intro⟩, step22682⟩, True.intro⟩, True.intro⟩, step22683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20621 : Forces 16 158 15 [1,3,9,0,0,10,8,0,6,0,0,11,14,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x6572d492a4a0e21061e58841842082102),(667,p 0x32b96a49321071a58841842082102)] ?_
  decide +kernel

theorem step18340 : Forces 16 158 14 [1,3,9,0,0,10,8,0,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step20615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20616⟩, step20617⟩, True.intro⟩, True.intro⟩, step20618⟩, True.intro⟩, step20619⟩, step20620⟩, True.intro⟩, step20621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13930 : Forces 16 158 13 [1,3,9,0,0,10,8,0,6,0,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18340
  decide +kernel

theorem step8339 : Forces 16 158 12 [1,3,9,0,0,10,8,0,6,0,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13930
  decide +kernel

theorem step8340 : Forces 16 158 12 [1,3,9,0,0,10,8,0,6,0,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step3834 : Forces 16 158 11 [1,3,9,0,0,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8334⟩, step8335⟩, True.intro⟩, True.intro⟩, step8336⟩, True.intro⟩, step8337⟩, step8338⟩, step8339⟩, step8340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3835 : Forces 16 158 11 [1,3,9,0,0,0,8,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d95ca5286962108)] ?_
  decide +kernel

theorem step3836 : Forces 16 158 11 [1,3,9,0,0,0,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9997 [(172,p 0x7df7cf5a87ad264c41cbaa78e41872083902),(345,p 0x7df6cc5a862d254a41c99e68a41852082902),(690,p 0x7dd64b5a85ad254941c79e58841842082102),(172,p 0x3ac96b5884207962108),(518,p 0x36c96b5884206962108),(172,p 0xdb25ad621081a294a),(517,p 0x6d92d6b1a294a)] ?_
  decide +kernel

end Pure16L158
