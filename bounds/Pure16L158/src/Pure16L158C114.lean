import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8341 : Forces 16 158 12 [1,3,9,0,0,0,8,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step8342 : Forces 16 158 12 [1,3,9,11,0,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(154,p 0x3ef9ec59b31492e5a0e5531ca40e51872883942),(154,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(154,p 0x3ef9ec59931492e520e4d11ca40c51852882942),(307,p 0x7df318b2e5a9254941c89e2948),(923,p 0x7db318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step20622 : Forces 16 158 15 [1,3,9,0,11,0,8,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20623 : Forces 16 158 15 [1,3,9,14,11,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x1f7cf62cf98a4972d072a418a1cc40c61863083182),(232,p 0x7df3d8b3662925ca41c99062873103186),(233,p 0x3ef9ec59b2d492e520e4c73143988),(232,p 0x3ef98c5972d492a4a0e4473143188),(233,p 0x3ee98c5972d492a4a0e4473143188)] ?_
  decide +kernel

theorem step22684 : Forces 16 158 16 [1,3,9,0,11,14,8,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22685 : Forces 16 158 16 [1,3,9,15,11,14,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22686 : Forces 16 158 16 [1,3,9,0,11,14,8,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x3ef9ec599314916a40a51c78a41852082902),(666,p 0xfb663165cb52458841842082102),(1334,p 0x6cc6305294)] ?_
  decide +kernel

theorem step22687 : Forces 16 158 16 [1,3,9,0,11,14,8,0,6,15,10,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step22688 : Forces 16 158 16 [1,3,9,0,11,14,8,0,6,0,10,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step22689 : Forces 16 158 16 [1,3,9,0,11,14,8,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step20624 : Forces 16 158 15 [1,3,9,0,11,14,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22686⟩, True.intro⟩, step22687⟩, True.intro⟩, step22688⟩, step22689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20625 : Forces 16 158 15 [1,3,9,0,11,0,8,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 10003 [(256,p 0x1f7cf62cc98a48b5205a8e4c931478c41852082902),(257,p 0x1f7cf62cc98a48b520528e4c831478a41852082902),(256,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(257,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(769,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22690 : Forces 16 158 16 [1,3,9,0,11,0,8,0,6,14,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22691 : Forces 16 158 16 [1,3,9,15,11,0,8,0,6,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step24500 : Forces 16 158 17 [1,3,9,0,11,15,8,0,6,14,10,0,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d0714830941478c41862083102),(4,p 0xfbe7b16358a18c497290712830841478c41852082902),(4,p 0x1f7cc62ca92838841858841842082102),(2,p 0xf98c6084202108)] ?_
  decide +kernel

theorem step24501 : Forces 16 158 17 [1,3,9,16,11,15,8,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d8b1ec50c624b96838a4184a0a),(4,p 0x7df3d8b1ac50c624b948389418420a),(4,p 0xfbe631654941c420c),(2,p 0x7cc6304210)] ?_
  decide +kernel

theorem step24502 : Forces 16 158 17 [1,3,9,0,11,15,8,16,6,14,10,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step24503 : Forces 16 158 17 [1,3,9,0,11,15,8,0,6,14,10,16,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step24504 : Forces 16 158 17 [1,3,9,0,11,15,8,0,6,14,10,0,16,5,2] [] Required := by
  refine collision 5 7 12 15 23 ?_
  decide +kernel

theorem step22692 : Forces 16 158 16 [1,3,9,0,11,15,8,0,6,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24503⟩, step24504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22693 : Forces 16 158 16 [1,3,9,0,11,0,8,15,6,14,10,0,0,5,2] [] Required := by
  refine priced 10001 [(851,p 0x3ef9ec58c62863124c831468a41852082902),(426,p 0xfb6631644731458841842082102),(212,p 0xf98c6073182108)] ?_
  decide +kernel

theorem step22694 : Forces 16 158 16 [1,3,9,0,11,0,8,0,6,14,10,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step22695 : Forces 16 158 16 [1,3,9,0,11,0,8,0,6,14,10,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20626 : Forces 16 158 15 [1,3,9,0,11,0,8,0,6,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22691⟩, True.intro⟩, step22692⟩, True.intro⟩, step22693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22694⟩, step22695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20627 : Forces 16 158 15 [1,3,9,0,11,0,8,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1f3dac1ed59931492e520e4c831478a41852082902),(527,p 0x1f3dac1ed59931492a520e4c831468a41852082902),(526,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22696 : Forces 16 158 16 [1,3,9,0,11,0,8,0,6,0,10,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22697 : Forces 16 158 16 [1,3,9,15,11,0,8,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9aa4992d072a498a20c40e61873083982),(28,p 0x7cf62cf98a4992d072a498a1cc40e61873083982),(15,p 0x7cf62cf98a4972d072a498a1cc40e61873083982),(36,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(12,p 0x7cf62cf98a4972d072a418a1cc40c61863083182),(43,p 0x7cf62cd98a4972d072a418a1cc40c61863083182),(130,p 0x7cf62cd98a497290726418a1cc40c61863083182),(24,p 0x7cf62cd98a497290726418a18c40c61863083182),(131,p 0x1f3d8b3662925ca41c99062863103186),(185,p 0x7cd62cc96a495250722398a),(130,p 0x7cc62cc96a495250722398a),(24,p 0x6cc62cc96a495250722398a),(131,p 0x6cc62cb96a495250722398a),(370,p 0x6cc62cb94a49321071e318a),(1103,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step24505 : Forces 16 158 17 [1,3,9,0,11,15,8,0,6,0,10,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24506 : Forces 16 158 17 [1,3,9,16,11,15,8,0,6,0,10,0,14,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24507 : Forces 16 158 17 [1,3,9,0,11,15,8,16,6,0,10,0,14,5,2] [] Required := by
  refine priced 10004 [(323,p 0xf9ec59b314916a40b51c78c41862083102),(645,p 0xf9ec599314916a40a51c68a41852082902),(645,p 0x5294)] ?_
  decide +kernel

theorem step24508 : Forces 16 158 17 [1,3,9,0,11,15,8,0,6,16,10,0,14,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step24509 : Forces 16 158 17 [1,3,9,0,11,15,8,0,6,0,10,16,14,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step22698 : Forces 16 158 16 [1,3,9,0,11,15,8,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step24505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24507⟩, True.intro⟩, step24508⟩, True.intro⟩, step24509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22699 : Forces 16 158 16 [1,3,9,0,11,0,8,15,6,0,10,0,14,5,2] [] Required := by
  refine collision 7 9 12 15 21 ?_
  decide +kernel

theorem step22700 : Forces 16 158 16 [1,3,9,0,11,0,8,0,6,15,10,0,14,5,2] [] Required := by
  refine collision 8 10 12 15 21 ?_
  decide +kernel

theorem step22701 : Forces 16 158 16 [1,3,9,0,11,0,8,0,6,0,10,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20628 : Forces 16 158 15 [1,3,9,0,11,0,8,0,6,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step22696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22697⟩, True.intro⟩, step22698⟩, True.intro⟩, step22699⟩, True.intro⟩, step22700⟩, True.intro⟩, step22701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18341 : Forces 16 158 14 [1,3,9,0,11,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20623⟩, True.intro⟩, step20624⟩, True.intro⟩, step20625⟩, True.intro⟩, step20626⟩, True.intro⟩, step20627⟩, step20628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13931 : Forces 16 158 13 [1,3,9,0,11,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18341
  decide +kernel

theorem step8343 : Forces 16 158 12 [1,3,9,0,11,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13931
  decide +kernel

theorem step20629 : Forces 16 158 15 [1,3,9,0,0,11,8,0,6,0,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20630 : Forces 16 158 15 [1,3,9,14,0,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f6cc62cb96a49325071e2948)] ?_
  decide +kernel

theorem step22702 : Forces 16 158 16 [1,3,9,0,14,11,8,0,6,0,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22703 : Forces 16 158 16 [1,3,9,15,14,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22704 : Forces 16 158 16 [1,3,9,0,14,11,8,15,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x3ef9ec599314916a40a51c78a41852082902),(666,p 0xfb663165cb52458841842082102),(1334,p 0x6cc6305294)] ?_
  decide +kernel

theorem step22705 : Forces 16 158 16 [1,3,9,0,14,11,8,0,6,15,10,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step22706 : Forces 16 158 16 [1,3,9,0,14,11,8,0,6,0,10,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step24510 : Forces 16 158 17 [1,3,9,0,14,11,8,0,6,0,10,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24511 : Forces 16 158 17 [1,3,9,16,14,11,8,0,6,0,10,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step24512 : Forces 16 158 17 [1,3,9,0,14,11,8,16,6,0,10,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24513 : Forces 16 158 17 [1,3,9,0,14,11,8,0,6,16,10,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step25727 : Forces 16 158 18 [1,3,9,0,14,11,8,0,6,0,10,16,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25728 : Forces 16 158 18 [1,3,9,17,14,11,8,0,6,0,10,16,15,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step25729 : Forces 16 158 18 [1,3,9,0,14,11,8,17,6,0,10,16,15,5,2] [] Required := by
  refine collision 5 8 11 14 36 ?_
  decide +kernel

theorem step25730 : Forces 16 158 18 [1,3,9,0,14,11,8,0,6,17,10,16,15,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24514 : Forces 16 158 17 [1,3,9,0,14,11,8,0,6,0,10,16,15,5,2] [] Required := by
  refine splitGap ?_ step25727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25729⟩, True.intro⟩, step25730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22707 : Forces 16 158 16 [1,3,9,0,14,11,8,0,6,0,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step24510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24512⟩, True.intro⟩, step24513⟩, True.intro⟩, step24514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20631 : Forces 16 158 15 [1,3,9,0,14,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22704⟩, True.intro⟩, step22705⟩, True.intro⟩, step22706⟩, step22707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20632 : Forces 16 158 15 [1,3,9,0,0,11,8,14,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xfbe7b1664c5245a9029472268c41852082902),(834,p 0xfb263165ca5246922106)] ?_
  decide +kernel

theorem step22708 : Forces 16 158 16 [1,3,9,0,0,11,8,0,6,14,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(4,p 0x1f7cf62c6b1431892e520e25062278c41852082902),(4,p 0x7df318b2a4a0e21061e58841842082102),(2,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step22709 : Forces 16 158 16 [1,3,9,15,0,11,8,0,6,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step24515 : Forces 16 158 17 [1,3,9,0,15,11,8,0,6,14,10,0,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d0714830941478c41862083102),(4,p 0xfbe7b16358a18c497290712830841478c41852082902),(4,p 0x1f7cc62ca92838841858841842082102),(2,p 0xf98c6084202108)] ?_
  decide +kernel

theorem step24516 : Forces 16 158 17 [1,3,9,16,15,11,8,0,6,14,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d8b1ec50c624b96838a4184a0a),(4,p 0x7df3d8b1ac50c624b948389418420a),(4,p 0xfbe631654941c420c),(2,p 0x7cc6304210)] ?_
  decide +kernel

theorem step24517 : Forces 16 158 17 [1,3,9,0,15,11,8,16,6,14,10,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step24518 : Forces 16 158 17 [1,3,9,0,15,11,8,0,6,14,10,16,0,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step25731 : Forces 16 158 18 [1,3,9,0,15,11,8,0,6,14,10,0,16,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25732 : Forces 16 158 18 [1,3,9,17,15,11,8,0,6,14,10,0,16,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step25733 : Forces 16 158 18 [1,3,9,0,15,11,8,17,6,14,10,0,16,5,2] [] Required := by
  refine collision 7 9 12 15 23 ?_
  decide +kernel

theorem step25734 : Forces 16 158 18 [1,3,9,0,15,11,8,0,6,14,10,17,16,5,2] [] Required := by
  refine priced 33 [(2,p 0x192d0716830941478e41872083902),(1,p 0x4c841c2108)] ?_
  decide +kernel

theorem step24519 : Forces 16 158 17 [1,3,9,0,15,11,8,0,6,14,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step25731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22710 : Forces 16 158 16 [1,3,9,0,15,11,8,0,6,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step24515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24518⟩, step24519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22711 : Forces 16 158 16 [1,3,9,0,0,11,8,15,6,14,10,0,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0x1f7cf62c6b1431892678c41862083102),(227,p 0x7d9318b1a48841842082102),(1591,p 0x1f64c62c6922106)] ?_
  decide +kernel

theorem step22712 : Forces 16 158 16 [1,3,9,0,0,11,8,0,6,14,10,15,0,5,2] [] Required := by
  refine priced 10004 [(435,p 0xf9ed60f6ac7b543da9325a0e2d062678e41872083902),(217,p 0x3e7b583dab2e520e25061e68a41852082902),(218,p 0x3e7b5835ab2a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step22713 : Forces 16 158 16 [1,3,9,0,0,11,8,0,6,14,10,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20633 : Forces 16 158 15 [1,3,9,0,0,11,8,0,6,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22709⟩, step22710⟩, True.intro⟩, True.intro⟩, step22711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22712⟩, step22713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22714 : Forces 16 158 16 [1,3,9,0,0,11,8,0,6,0,10,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step22715 : Forces 16 158 16 [1,3,9,15,0,11,8,0,6,0,10,14,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step24520 : Forces 16 158 17 [1,3,9,0,15,11,8,0,6,0,10,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed60f6acf98a4972d0714830941478c41862083102),(4,p 0xf9ed60f6acd98a497290712830841478c41852082902),(4,p 0x3e7b585cb524a92838841858841842082102),(2,p 0x3dad14a5084202108)] ?_
  decide +kernel

theorem step24521 : Forces 16 158 17 [1,3,9,16,15,11,8,0,6,0,10,14,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b567cc524b96838a4184a0a),(4,p 0x7cf6b07b566cc524b948389418420a),(4,p 0x1f3dac2e5a9254941c420c),(2,p 0x1ed68a5284210)] ?_
  decide +kernel

theorem step24522 : Forces 16 158 17 [1,3,9,0,15,11,8,16,6,0,10,14,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step24523 : Forces 16 158 17 [1,3,9,0,15,11,8,0,6,16,10,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step25735 : Forces 16 158 18 [1,3,9,0,15,11,8,0,6,0,10,14,16,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25736 : Forces 16 158 18 [1,3,9,17,15,11,8,0,6,0,10,14,16,5,2] [] Required := by
  refine collision 0 4 11 13 30 ?_
  decide +kernel

theorem step25737 : Forces 16 158 18 [1,3,9,0,15,11,8,17,6,0,10,14,16,5,2] [] Required := by
  refine collision 7 9 12 15 23 ?_
  decide +kernel

theorem step25738 : Forces 16 158 18 [1,3,9,0,15,11,8,0,6,17,10,14,16,5,2] [] Required := by
  refine collision 8 10 12 15 23 ?_
  decide +kernel

theorem step24524 : Forces 16 158 17 [1,3,9,0,15,11,8,0,6,0,10,14,16,5,2] [] Required := by
  refine splitGap ?_ step25735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25737⟩, True.intro⟩, step25738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22716 : Forces 16 158 16 [1,3,9,0,15,11,8,0,6,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step24520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24522⟩, True.intro⟩, step24523⟩, True.intro⟩, True.intro⟩, step24524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22717 : Forces 16 158 16 [1,3,9,0,0,11,8,15,6,0,10,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b07b5664c5245a9029472268a41852082902)] ?_
  decide +kernel

theorem step22718 : Forces 16 158 16 [1,3,9,0,0,11,8,0,6,15,10,14,0,5,2] [] Required := by
  refine priced 10004 [(435,p 0xf9ed60f6ac7b543da9325a0e2d062678e41872083902),(217,p 0x3e7b583dab2e520e25061e68a41852082902),(218,p 0x3e7b5835ab2a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step22719 : Forces 16 158 16 [1,3,9,0,0,11,8,0,6,0,10,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0xa528294a)] ?_
  decide +kernel

theorem step20634 : Forces 16 158 15 [1,3,9,0,0,11,8,0,6,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step22714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22715⟩, step22716⟩, True.intro⟩, True.intro⟩, step22717⟩, True.intro⟩, step22718⟩, True.intro⟩, True.intro⟩, step22719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20635 : Forces 16 158 15 [1,3,9,0,0,11,8,0,6,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 12 14 19 ?_
  decide +kernel

theorem step18342 : Forces 16 158 14 [1,3,9,0,0,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20630⟩, step20631⟩, True.intro⟩, True.intro⟩, step20632⟩, True.intro⟩, step20633⟩, True.intro⟩, step20634⟩, step20635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13932 : Forces 16 158 13 [1,3,9,0,0,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18342
  decide +kernel

theorem step8344 : Forces 16 158 12 [1,3,9,0,0,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13932
  decide +kernel

theorem step8345 : Forces 16 158 12 [1,3,9,0,0,0,8,11,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x3ef9cc599314916a40b51c9a268a41852082902),(645,p 0x1f7cc62cb96a48a52099e58a41842082102),(323,p 0xf98c60a5286962108),(645,p 0x318c1a294a)] ?_
  decide +kernel

theorem step8346 : Forces 16 158 12 [1,3,9,0,0,0,8,0,6,11,10,0,0,5,2] [] Required := by
  refine priced 10002 [(345,p 0x3ef9ec58f6287b1264b41cba678e41872083902),(431,p 0x3ef9ac58c62863125ca41c99e68a41852082902),(86,p 0xfb2631654941c79a2108),(517,p 0xf98c6084206962108)] ?_
  decide +kernel

theorem step8347 : Forces 16 158 12 [1,3,9,0,0,0,8,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b583dab3262925ca41c99e68a41852082902),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step8348 : Forces 16 158 12 [1,3,9,0,0,0,8,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3837 : Forces 16 158 11 [1,3,9,0,0,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step8341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8342⟩, step8343⟩, step8344⟩, True.intro⟩, step8345⟩, True.intro⟩, step8346⟩, True.intro⟩, step8347⟩, step8348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3838 : Forces 16 158 11 [1,3,9,0,0,0,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(435,p 0x7cf6b0fb2629254a41c9a268a41852082902),(435,p 0x7cf6b0eb2629254a41c99e68a41852082902),(434,p 0x7cf6b0cae5a9254941c89e58841842082102),(870,p 0x17294a1a294a)] ?_
  decide +kernel

theorem step3839 : Forces 16 158 11 [1,3,9,0,0,0,8,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5084206962108)] ?_
  decide +kernel

theorem step1531 : Forces 16 158 10 [1,3,0,9,0,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 1000005 [(8439,p 0xfbefbe7a9264b41cba641483c718838c2),(8439,p 0xfbefbe7a925cb41cba641483c718838c2),(25316,p 0xfbefb262925ca41c99e39482c518828c2),(29536,p 0xfbefb25a925ca41c99e39482c518828c2),(37975,p 0xfbecae5a9254941c89e314824418820c2),(4219,p 0xfb6cae5a924c941c79a294824418820c2),(8439,p 0xd6b45294)] ?_
  decide +kernel

theorem step3840 : Forces 16 158 11 [1,3,0,0,9,0,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8349 : Forces 16 158 12 [1,3,10,0,9,0,8,0,6,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step8350 : Forces 16 158 12 [1,3,10,11,9,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step8351 : Forces 16 158 12 [1,3,10,0,9,11,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3efbed98a497290714830941478c41862083102),(1,p 0x3efbed98a497290712830941478c41862083102),(1,p 0x3efbec98a497290712830941478c41852082902),(2,p 0x1f65754a5244a10),(5,p 0x36cae5294)] ?_
  decide +kernel

theorem step8352 : Forces 16 158 12 [1,3,10,0,9,0,8,11,6,0,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbec98a48b5205a8e4c931478c41862083102),(6,p 0x3efbec98a48b520528e4c931468a41852082902),(1,p 0x3efb2c96a48b520528e4c931468a41852082902),(2,p 0x3efb2c96a48b520528e4c731458a41852082902),(1,p 0x1f7d95cb524529044731458841842082102),(3,p 0xfb2b94a5063182108),(4,p 0x6d95ca528318c)] ?_
  decide +kernel

theorem step13933 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,11,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step13934 : Forces 16 158 13 [1,3,10,12,9,0,8,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step13935 : Forces 16 158 13 [1,3,10,0,9,12,8,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 9998 [(308,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(307,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(308,p 0xfb25ad644841c2108),(462,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step13936 : Forces 16 158 13 [1,3,10,0,9,0,8,12,6,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(137,p 0x1f7df3d6a1eb48c5a062ce5ca31488e41872083902),(34,p 0x1f7dd316a18b48b5a05ace4c831478a41852082902),(343,p 0x1f7dd316a18b48b5a05ace4c831468a41852082902),(34,p 0x1f7d9316a16b48b5a05ace4c831468a41852082902),(788,p 0x7df64b5a85ad244731458841842082102),(102,p 0x5ad6)] ?_
  decide +kernel

theorem step22720 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,11,12,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22721 : Forces 16 158 16 [1,3,10,15,9,0,8,0,6,11,12,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step22722 : Forces 16 158 16 [1,3,10,0,9,15,8,0,6,11,12,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step22723 : Forces 16 158 16 [1,3,10,0,9,0,8,15,6,11,12,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step22724 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,11,12,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step24525 : Forces 16 158 17 [1,3,10,0,9,0,8,0,6,11,12,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24526 : Forces 16 158 17 [1,3,10,16,9,0,8,0,6,11,12,0,15,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step24527 : Forces 16 158 17 [1,3,10,0,9,16,8,0,6,11,12,0,15,5,2] [] Required := by
  refine priced 17 [(1,p 0x3e7b163d8a1ec4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step24528 : Forces 16 158 17 [1,3,10,0,9,0,8,16,6,11,12,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24529 : Forces 16 158 17 [1,3,10,0,9,0,8,0,6,11,12,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x2e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step22725 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,11,12,0,15,5,2] [] Required := by
  refine splitGap ?_ step24525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24526⟩, True.intro⟩, step24527⟩, True.intro⟩, step24528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20636 : Forces 16 158 15 [1,3,10,0,9,0,8,0,6,11,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step22720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22721⟩, True.intro⟩, step22722⟩, True.intro⟩, step22723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22724⟩, step22725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18343 : Forces 16 158 14 [1,3,10,0,9,0,8,0,6,11,12,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20636
  decide +kernel

theorem step13937 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,11,12,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18343
  decide +kernel

theorem step13938 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,11,0,12,0,5,2] [] Required := by
  refine priced 9999 [(270,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(406,p 0x1f3dac3662d431692a520e4c731468a41852082902),(405,p 0x1f3dac325ad42d692a4a0e3c731458841842082102),(676,p 0x35ad16b588420318c)] ?_
  decide +kernel

theorem step13939 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,11,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step8353 : Forces 16 158 12 [1,3,10,0,9,0,8,0,6,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13934⟩, True.intro⟩, step13935⟩, True.intro⟩, step13936⟩, True.intro⟩, True.intro⟩, step13937⟩, step13938⟩, step13939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13940 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,0,11,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step13941 : Forces 16 158 13 [1,3,10,12,9,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step13942 : Forces 16 158 13 [1,3,10,0,9,12,8,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1f7cf62cd98a497290712830941478c41862083102),(715,p 0x7d9318b2e52924c841c2108),(714,p 0x6cc6305294)] ?_
  decide +kernel

theorem step13943 : Forces 16 158 13 [1,3,10,0,9,0,8,12,6,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7cf62cc98a48b5205a8e4c931478a41852082902),(477,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step22726 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,12,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22727 : Forces 16 158 16 [1,3,10,15,9,0,8,0,6,12,11,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step22728 : Forces 16 158 16 [1,3,10,0,9,15,8,0,6,12,11,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step22729 : Forces 16 158 16 [1,3,10,0,9,0,8,15,6,12,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step22730 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,12,11,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step24530 : Forces 16 158 17 [1,3,10,0,9,0,8,0,6,12,11,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24531 : Forces 16 158 17 [1,3,10,16,9,0,8,0,6,12,11,0,15,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step25739 : Forces 16 158 18 [1,3,10,0,9,16,8,0,6,12,11,0,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25740 : Forces 16 158 18 [1,3,10,17,9,16,8,0,6,12,11,0,15,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a),(4,p 0x1f3d8b1ac50c624b948389418420a),(4,p 0x3e631654941c420c),(2,p 0xc6304210)] ?_
  decide +kernel

theorem step25741 : Forces 16 158 18 [1,3,10,0,9,16,8,17,6,12,11,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25742 : Forces 16 158 18 [1,3,10,0,9,16,8,0,6,12,11,17,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x192d0714830941478e41872083902),(2,p 0x4210)] ?_
  decide +kernel

theorem step24532 : Forces 16 158 17 [1,3,10,0,9,16,8,0,6,12,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step25739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24533 : Forces 16 158 17 [1,3,10,0,9,0,8,16,6,12,11,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24534 : Forces 16 158 17 [1,3,10,0,9,0,8,0,6,12,11,16,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22731 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,12,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step24530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24531⟩, True.intro⟩, step24532⟩, True.intro⟩, step24533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20637 : Forces 16 158 15 [1,3,10,0,9,0,8,0,6,12,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22727⟩, True.intro⟩, step22728⟩, True.intro⟩, step22729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22730⟩, step22731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18344 : Forces 16 158 14 [1,3,10,0,9,0,8,0,6,12,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20637
  decide +kernel

theorem step13944 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,12,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18344
  decide +kernel

theorem step13945 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,0,11,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59931492e520e4c831468a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22732 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,0,11,0,12,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22733 : Forces 16 158 16 [1,3,10,15,9,0,8,0,6,0,11,0,12,5,2] [] Required := by
  refine priced 10004 [(233,p 0x7cf62cf98a4972d072a418a1cc40c61863083182),(232,p 0x1f3d8b3662925ca41c99062873103186),(233,p 0xf9ec59b2d492e520e4c73143988),(232,p 0xf98c5972d492a4a0e4473143188),(233,p 0xe98c5972d492a4a0e4473143188)] ?_
  decide +kernel

theorem step24535 : Forces 16 158 17 [1,3,10,0,9,15,8,0,6,0,11,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24536 : Forces 16 158 17 [1,3,10,16,9,15,8,0,6,0,11,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24537 : Forces 16 158 17 [1,3,10,0,9,15,8,16,6,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step26102 : Forces 16 158 19 [1,3,10,0,9,15,8,0,6,16,11,0,12,5,2] [18] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step26103 : Forces 16 158 19 [1,3,10,18,9,15,8,0,6,16,11,0,12,5,2] [] Required := by
  refine collision 3 5 9 11 27 ?_
  decide +kernel

theorem step26104 : Forces 16 158 19 [1,3,10,0,9,15,8,18,6,16,11,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step26161 : Forces 16 158 21 [1,3,10,0,9,15,8,0,6,16,11,18,12,5,2] [20] Required := by
  refine priced 118 [(4,p 0x172d0714830941478c41862083102),(4,p 0x17290712830841478c41852082902),(4,p 0xa92838841858841842082102),(2,p 0x84202108)] ?_
  decide +kernel

theorem step26162 : Forces 16 158 21 [1,3,10,20,9,15,8,0,6,16,11,18,12,5,2] [] Required := by
  refine collision 2 4 11 13 30 ?_
  decide +kernel

theorem step26164 : Forces 16 158 22 [1,3,10,0,9,15,8,20,6,16,11,18,12,5,2] [21] Required := by
  refine priced 118 [(4,p 0x78c41862083102),(4,p 0x78c41852082902),(4,p 0x58841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step26165 : Forces 16 158 22 [1,3,10,21,9,15,8,20,6,16,11,18,12,5,2] [] Required := by
  refine collision 0 4 11 14 35 ?_
  decide +kernel

theorem step26163 : Forces 16 158 21 [1,3,10,0,9,15,8,20,6,16,11,18,12,5,2] [] Required := by
  refine splitGap ?_ step26164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26145 : Forces 16 158 20 [1,3,10,0,9,15,8,0,6,16,11,18,12,5,2] [] Required := by
  refine splitGap ?_ step26161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26105 : Forces 16 158 19 [1,3,10,0,9,15,8,0,6,16,11,18,12,5,2] [] Required := by
  refine advance 12 15 ?_ step26145
  decide +kernel

theorem step25743 : Forces 16 158 18 [1,3,10,0,9,15,8,0,6,16,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step26102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24538 : Forces 16 158 17 [1,3,10,0,9,15,8,0,6,16,11,0,12,5,2] [] Required := by
  refine advance 12 14 ?_ step25743
  decide +kernel

theorem step24539 : Forces 16 158 17 [1,3,10,0,9,15,8,0,6,0,11,16,12,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a497290712830841468a41852082902),(555,p 0x64c524a94838941868a41852082902)] ?_
  decide +kernel

theorem step22734 : Forces 16 158 16 [1,3,10,0,9,15,8,0,6,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step24535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24537⟩, True.intro⟩, step24538⟩, True.intro⟩, step24539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22735 : Forces 16 158 16 [1,3,10,0,9,0,8,15,6,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step22736 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,15,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step22737 : Forces 16 158 16 [1,3,10,0,9,0,8,0,6,0,11,15,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20638 : Forces 16 158 15 [1,3,10,0,9,0,8,0,6,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step22732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22733⟩, True.intro⟩, step22734⟩, True.intro⟩, step22735⟩, True.intro⟩, step22736⟩, True.intro⟩, step22737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18345 : Forces 16 158 14 [1,3,10,0,9,0,8,0,6,0,11,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step20638
  decide +kernel

theorem step13946 : Forces 16 158 13 [1,3,10,0,9,0,8,0,6,0,11,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step18345
  decide +kernel

theorem step8354 : Forces 16 158 12 [1,3,10,0,9,0,8,0,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step13940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13941⟩, True.intro⟩, step13942⟩, True.intro⟩, step13943⟩, True.intro⟩, step13944⟩, True.intro⟩, step13945⟩, step13946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8355 : Forces 16 158 12 [1,3,10,0,9,0,8,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b587d931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step8356 : Forces 16 158 12 [1,3,10,0,9,0,8,0,6,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step3841 : Forces 16 158 11 [1,3,10,0,9,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8350⟩, True.intro⟩, step8351⟩, True.intro⟩, step8352⟩, True.intro⟩, step8353⟩, step8354⟩, step8355⟩, step8356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3842 : Forces 16 158 11 [1,3,0,10,9,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 5002 [(14,p 0x7df7df3549325a0e5ca31449883c718838c2),(391,p 0x7df7db31492e520e4c8314398834518828c2),(70,p 0x7df6572d492e520e4c831439882c518828c2),(28,p 0x7df6572d492a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step3843 : Forces 16 158 11 [1,3,0,0,9,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x7df7df3d49325a0e29061482933c718838c2),(111,p 0x7df7df3d49325a0e290614828f3c718838c2),(134,p 0x7df7db31492e520e290612828f34618830c2),(357,p 0x7df7db31492e520e250612828f34518828c2),(45,p 0x1f7d95ca524992838b1c318818c2),(134,p 0x1f6d754a52499083891c318818c2),(312,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step3844 : Forces 16 158 11 [1,3,0,0,9,0,8,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x7df7d9314916a40b51c992628f2c518828c2),(666,p 0x3efb2b96a48a52088e628b24418820c2)] ?_
  decide +kernel

end Pure16L158
