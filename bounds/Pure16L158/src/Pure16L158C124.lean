import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8597 : Forces 16 158 12 [1,3,10,0,0,0,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step8598 : Forces 16 158 12 [1,3,10,11,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(715,p 0x7db318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step14278 : Forces 16 158 13 [1,3,10,0,11,0,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step14279 : Forces 16 158 13 [1,3,10,12,11,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step22816 : Forces 16 158 16 [1,3,10,0,11,12,9,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22817 : Forces 16 158 16 [1,3,10,15,11,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22818 : Forces 16 158 16 [1,3,10,0,11,12,9,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step22819 : Forces 16 158 16 [1,3,10,0,11,12,9,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22820 : Forces 16 158 16 [1,3,10,0,11,12,9,0,6,0,8,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step24600 : Forces 16 158 17 [1,3,10,0,11,12,9,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24601 : Forces 16 158 17 [1,3,10,16,11,12,9,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24602 : Forces 16 158 17 [1,3,10,0,11,12,9,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24603 : Forces 16 158 17 [1,3,10,0,11,12,9,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step24604 : Forces 16 158 17 [1,3,10,0,11,12,9,0,6,0,8,16,15,5,2] [] Required := by
  refine priced 10002 [(118,p 0xf9ea4992d0716830941478e41872083902),(353,p 0xd98a497290712830841478c41852082902),(470,p 0xc98a497290712830841468a41852082902)] ?_
  decide +kernel

theorem step22821 : Forces 16 158 16 [1,3,10,0,11,12,9,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step24600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24602⟩, True.intro⟩, step24603⟩, True.intro⟩, step24604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20669 : Forces 16 158 15 [1,3,10,0,11,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22818⟩, True.intro⟩, step22819⟩, True.intro⟩, step22820⟩, step22821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18624 : Forces 16 158 14 [1,3,10,0,11,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20669
  decide +kernel

theorem step14280 : Forces 16 158 13 [1,3,10,0,11,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18624
  decide +kernel

theorem step14281 : Forces 16 158 13 [1,3,10,0,11,0,9,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x1f7cf62cd98a48b5205a8e54931478e41862083102),(156,p 0x1f7cf62cc98a48b5205a8e4c831478c41852082902),(469,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(157,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(468,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step14282 : Forces 16 158 13 [1,3,10,0,11,0,9,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x1f7cf62c7b143d89325a0e5ca31488e41872083902),(286,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(238,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step14283 : Forces 16 158 13 [1,3,10,0,11,0,9,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59931492e520e4c831468a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22822 : Forces 16 158 16 [1,3,10,0,11,0,9,0,6,0,8,0,12,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22823 : Forces 16 158 16 [1,3,10,15,11,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf62cf9aa4972d072a418a1cc40c61863083182),(58,p 0x1f3d8b3a62925ca41c99062873103186),(174,p 0x1f3d8b3662925ca41c99062873103186),(173,p 0xf9ec59b2d492e520e4c83143988),(405,p 0xf9ac5972d492a4a0e4473143188),(404,p 0xd630b94a49321071e318a),(231,p 0x14a508420318c)] ?_
  decide +kernel

theorem step24605 : Forces 16 158 17 [1,3,10,0,11,15,9,0,6,0,8,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24606 : Forces 16 158 17 [1,3,10,16,11,15,9,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step24607 : Forces 16 158 17 [1,3,10,0,11,15,9,16,6,0,8,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec599314916a40a51c68a41852082902),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step24608 : Forces 16 158 17 [1,3,10,0,11,15,9,0,6,16,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step24609 : Forces 16 158 17 [1,3,10,0,11,15,9,0,6,0,8,16,12,5,2] [] Required := by
  refine collision 4 7 11 15 35 ?_
  decide +kernel

theorem step22824 : Forces 16 158 16 [1,3,10,0,11,15,9,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step24605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24607⟩, True.intro⟩, step24608⟩, True.intro⟩, step24609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22825 : Forces 16 158 16 [1,3,10,0,11,0,9,15,6,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step22826 : Forces 16 158 16 [1,3,10,0,11,0,9,0,6,15,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step22827 : Forces 16 158 16 [1,3,10,0,11,0,9,0,6,0,8,15,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20670 : Forces 16 158 15 [1,3,10,0,11,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step22822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22823⟩, True.intro⟩, step22824⟩, True.intro⟩, step22825⟩, True.intro⟩, step22826⟩, True.intro⟩, step22827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18625 : Forces 16 158 14 [1,3,10,0,11,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step20670
  decide +kernel

theorem step14284 : Forces 16 158 13 [1,3,10,0,11,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step18625
  decide +kernel

theorem step8599 : Forces 16 158 12 [1,3,10,0,11,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14279⟩, True.intro⟩, step14280⟩, True.intro⟩, step14281⟩, True.intro⟩, step14282⟩, True.intro⟩, step14283⟩, step14284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14285 : Forces 16 158 13 [1,3,10,0,0,11,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step14286 : Forces 16 158 13 [1,3,10,12,0,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step22828 : Forces 16 158 16 [1,3,10,0,12,11,9,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22829 : Forces 16 158 16 [1,3,10,15,12,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22830 : Forces 16 158 16 [1,3,10,0,12,11,9,15,6,0,8,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x3ef9ec59b314916a40a51c78c41852082902),(217,p 0x3e63185ca5242108)] ?_
  decide +kernel

theorem step22831 : Forces 16 158 16 [1,3,10,0,12,11,9,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22832 : Forces 16 158 16 [1,3,10,0,12,11,9,0,6,0,8,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step22833 : Forces 16 158 16 [1,3,10,0,12,11,9,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step20671 : Forces 16 158 15 [1,3,10,0,12,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22830⟩, True.intro⟩, step22831⟩, True.intro⟩, step22832⟩, step22833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18626 : Forces 16 158 14 [1,3,10,0,12,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20671
  decide +kernel

theorem step14287 : Forces 16 158 13 [1,3,10,0,12,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18626
  decide +kernel

theorem step14288 : Forces 16 158 13 [1,3,10,0,0,11,9,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(381,p 0x1f7cf62cc98a48b5205a8e29462678c41862083102),(286,p 0xfbe7b1664c5245a9029472268a41842082102),(571,p 0x7df318b2e5a9229481e58841842082102),(191,p 0x3ec98c59529491a2108),(95,p 0x6318)] ?_
  decide +kernel

theorem step14289 : Forces 16 158 13 [1,3,10,0,0,11,9,0,6,12,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step14290 : Forces 16 158 13 [1,3,10,0,0,11,9,0,6,0,8,12,0,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step14291 : Forces 16 158 13 [1,3,10,0,0,11,9,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step8600 : Forces 16 158 12 [1,3,10,0,0,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14286⟩, step14287⟩, True.intro⟩, True.intro⟩, step14288⟩, True.intro⟩, step14289⟩, True.intro⟩, step14290⟩, step14291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8601 : Forces 16 158 12 [1,3,10,0,0,0,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(127,p 0x3ef9ec59b314916a40b51caa678c41862083102),(126,p 0x3ef9ec59b314916a40b51c9a278c41852082902),(127,p 0x3ef9ec599314916a40b51c9a278c41852082902),(253,p 0x3ef9ec599314916a40b51c9a268a41852082902),(126,p 0x3ef9ec599314916a40a51c9a268a41852082902),(127,p 0x3ef9cc599314916a40a51c9a268a41852082902),(127,p 0x1f7cc62cb96a48a52089e58841842082102),(379,p 0xf98c60a5286962108)] ?_
  decide +kernel

theorem step8602 : Forces 16 158 12 [1,3,10,0,0,0,9,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(345,p 0x3ef9ec58f6287b1264b41cba678e41872083902),(431,p 0x3ef9ac58c62863125ca41c99e68a41852082902),(86,p 0xfb2631654941c79a2108),(517,p 0xf98c6084206962108)] ?_
  decide +kernel

theorem step8603 : Forces 16 158 12 [1,3,10,0,0,0,9,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b583dab3262925ca41c99e68a41852082902),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step8604 : Forces 16 158 12 [1,3,10,0,0,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3949 : Forces 16 158 11 [1,3,10,0,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8598⟩, step8599⟩, step8600⟩, True.intro⟩, step8601⟩, True.intro⟩, step8602⟩, True.intro⟩, step8603⟩, step8604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3950 : Forces 16 158 11 [1,3,0,10,0,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7df3d8b3e7a9264b41cba641483c718838c2),(104,p 0x7df3d8b3662925ca41c99e39482c518828c2),(521,p 0x7df3d8b325a925ca41c99e39482c518828c2),(209,p 0x7db318b2e5a924c941c89a294824418820c2),(208,p 0xd6b4318c)] ?_
  decide +kernel

theorem step8605 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14292 : Forces 16 158 13 [1,3,11,0,10,0,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step14293 : Forces 16 158 13 [1,3,11,12,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step18627 : Forces 16 158 14 [1,3,11,0,10,12,9,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step18628 : Forces 16 158 14 [1,3,11,13,10,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step18629 : Forces 16 158 14 [1,3,11,0,10,12,9,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step18630 : Forces 16 158 14 [1,3,11,0,10,12,9,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18631 : Forces 16 158 14 [1,3,11,0,10,12,9,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step24610 : Forces 16 158 17 [1,3,11,0,10,12,9,0,6,0,8,0,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24611 : Forces 16 158 17 [1,3,11,16,10,12,9,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step24612 : Forces 16 158 17 [1,3,11,0,10,12,9,16,6,0,8,0,13,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step24613 : Forces 16 158 17 [1,3,11,0,10,12,9,0,6,16,8,0,13,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step25747 : Forces 16 158 18 [1,3,11,0,10,12,9,0,6,0,8,16,13,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25748 : Forces 16 158 18 [1,3,11,17,10,12,9,0,6,0,8,16,13,5,2] [] Required := by
  refine collision 0 5 10 14 42 ?_
  decide +kernel

theorem step25749 : Forces 16 158 18 [1,3,11,0,10,12,9,17,6,0,8,16,13,5,2] [] Required := by
  refine collision 5 9 10 15 44 ?_
  decide +kernel

theorem step25750 : Forces 16 158 18 [1,3,11,0,10,12,9,0,6,17,8,16,13,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step24614 : Forces 16 158 17 [1,3,11,0,10,12,9,0,6,0,8,16,13,5,2] [] Required := by
  refine splitGap ?_ step25747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25749⟩, True.intro⟩, step25750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22834 : Forces 16 158 16 [1,3,11,0,10,12,9,0,6,0,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step24610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24612⟩, True.intro⟩, step24613⟩, True.intro⟩, step24614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20672 : Forces 16 158 15 [1,3,11,0,10,12,9,0,6,0,8,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step22834
  decide +kernel

theorem step18632 : Forces 16 158 14 [1,3,11,0,10,12,9,0,6,0,8,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step20672
  decide +kernel

theorem step14294 : Forces 16 158 13 [1,3,11,0,10,12,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step18627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18629⟩, True.intro⟩, step18630⟩, True.intro⟩, step18631⟩, step18632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14295 : Forces 16 158 13 [1,3,11,0,10,0,9,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x1f7cf62cd98a48b5205a8e54931478e41862083102),(156,p 0x1f7cf62cc98a48b5205a8e4c831478c41852082902),(469,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(157,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(468,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step14296 : Forces 16 158 13 [1,3,11,0,10,0,9,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x1f7cf62c7b143d89325a0e5ca31488e41872083902),(286,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(238,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step14297 : Forces 16 158 13 [1,3,11,0,10,0,9,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59931492e520e4c831468a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step18633 : Forces 16 158 14 [1,3,11,0,10,0,9,0,6,0,8,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step18634 : Forces 16 158 14 [1,3,11,13,10,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 10002 [(270,p 0x7cf62cd98a4972d072a498a1cc40e61873083982),(271,p 0xf9ec59931492e520e4c73143988),(270,p 0xf9ec59931492a4a0e4473143188),(811,p 0x19318b2e52924c841c398c)] ?_
  decide +kernel

theorem step24615 : Forces 16 158 17 [1,3,11,0,10,13,9,0,6,0,8,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24616 : Forces 16 158 17 [1,3,11,16,10,13,9,0,6,0,8,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24617 : Forces 16 158 17 [1,3,11,0,10,13,9,16,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step24618 : Forces 16 158 17 [1,3,11,0,10,13,9,0,6,16,8,0,12,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step24619 : Forces 16 158 17 [1,3,11,0,10,13,9,0,6,0,8,16,12,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a497290712830841468a41852082902),(555,p 0x64c524b92838941868a41852082902)] ?_
  decide +kernel

theorem step22835 : Forces 16 158 16 [1,3,11,0,10,13,9,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step24615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24617⟩, True.intro⟩, step24618⟩, True.intro⟩, step24619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20673 : Forces 16 158 15 [1,3,11,0,10,13,9,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step22835
  decide +kernel

theorem step18635 : Forces 16 158 14 [1,3,11,0,10,13,9,0,6,0,8,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step20673
  decide +kernel

theorem step18636 : Forces 16 158 14 [1,3,11,0,10,0,9,13,6,0,8,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step18637 : Forces 16 158 14 [1,3,11,0,10,0,9,0,6,13,8,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step18638 : Forces 16 158 14 [1,3,11,0,10,0,9,0,6,0,8,13,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c731468a41852082902),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step14298 : Forces 16 158 13 [1,3,11,0,10,0,9,0,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step18633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18634⟩, True.intro⟩, step18635⟩, True.intro⟩, step18636⟩, True.intro⟩, step18637⟩, True.intro⟩, step18638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8606 : Forces 16 158 12 [1,3,11,0,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14293⟩, True.intro⟩, step14294⟩, True.intro⟩, step14295⟩, True.intro⟩, step14296⟩, True.intro⟩, step14297⟩, step14298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8607 : Forces 16 158 12 [1,3,0,11,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f31492e5a0e54931441883c718838c2),(106,p 0x3ef9ec59f31492e5a0e549314398834618830c2),(21,p 0x3ef9ec59b31492e5a0e549314398834618830c2),(699,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(22,p 0x3ef9ec59931492e520e4c8314398834518828c2),(106,p 0x3ec98c5972d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step8608 : Forces 16 158 12 [1,3,0,0,10,11,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec59f3d49325a0e2d061482913c718838c2),(3,p 0x3ef9ec59b31492e520e250612828f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step8609 : Forces 16 158 12 [1,3,0,0,10,0,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 5002 [(69,p 0x3ef9ec59b314916a40b51ca9262913c618830c2),(69,p 0x3ef9ec599314916a40b51c992628f34518828c2),(276,p 0x3ef9ec599314916a40b51c992628d2c518828c2),(69,p 0x3ef9ec599314916a40a51c990628d2c518828c2),(103,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step8610 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(286,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(238,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step8611 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 9998 [(57,p 0x3e7b583dab3e7a9264c41cb94628f34618830c2),(29,p 0x3e7b583dab3662925ca41c992628f34518828c2),(774,p 0x3e7b583dab3662925ca41c990628f34518828c2),(28,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(172,p 0x1f39ac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step14299 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14300 : Forces 16 158 13 [1,3,12,0,10,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14301 : Forces 16 158 13 [1,3,0,12,10,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18639 : Forces 16 158 14 [1,3,0,0,10,12,9,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18640 : Forces 16 158 14 [1,3,13,0,10,12,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18641 : Forces 16 158 14 [1,3,0,13,10,12,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18642 : Forces 16 158 14 [1,3,0,0,10,12,9,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step18643 : Forces 16 158 14 [1,3,0,0,10,12,9,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step18644 : Forces 16 158 14 [1,3,0,0,10,12,9,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 4 7 11 15 31 ?_
  decide +kernel

theorem step14302 : Forces 16 158 13 [1,3,0,0,10,12,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step18639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18640⟩, step18641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18642⟩, True.intro⟩, step18643⟩, True.intro⟩, step18644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14303 : Forces 16 158 13 [1,3,0,0,10,0,9,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step14304 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14305 : Forces 16 158 13 [1,3,0,0,10,0,9,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8612 : Forces 16 158 12 [1,3,0,0,10,0,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step14299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14300⟩, step14301⟩, True.intro⟩, step14302⟩, True.intro⟩, step14303⟩, True.intro⟩, step14304⟩, True.intro⟩, step14305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3951 : Forces 16 158 11 [1,3,0,0,10,0,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8606⟩, step8607⟩, True.intro⟩, step8608⟩, True.intro⟩, step8609⟩, True.intro⟩, step8610⟩, True.intro⟩, step8611⟩, step8612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8613 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14306 : Forces 16 158 13 [1,3,11,0,0,10,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step14307 : Forces 16 158 13 [1,3,11,12,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step18645 : Forces 16 158 14 [1,3,11,0,12,10,9,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step18646 : Forces 16 158 14 [1,3,11,13,12,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step18647 : Forces 16 158 14 [1,3,11,0,12,10,9,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18648 : Forces 16 158 14 [1,3,11,0,12,10,9,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18649 : Forces 16 158 14 [1,3,11,0,12,10,9,0,6,0,8,13,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0xf9ed60f6acf9ea4992d0714830941478e41862083102),(382,p 0xf9ed60f6acd98a497290712830841478c41852082902),(383,p 0xf9ed60f6acc98a497290712830841468a41852082902),(144,p 0x7cf6b07b5664c524a92838941868a41842082102)] ?_
  decide +kernel

theorem step24620 : Forces 16 158 17 [1,3,11,0,12,10,9,0,6,0,8,0,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24621 : Forces 16 158 17 [1,3,11,16,12,10,9,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step24622 : Forces 16 158 17 [1,3,11,0,12,10,9,16,6,0,8,0,13,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step24623 : Forces 16 158 17 [1,3,11,0,12,10,9,0,6,16,8,0,13,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step25751 : Forces 16 158 18 [1,3,11,0,12,10,9,0,6,0,8,16,13,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25752 : Forces 16 158 18 [1,3,11,17,12,10,9,0,6,0,8,16,13,5,2] [] Required := by
  refine collision 3 5 11 13 29 ?_
  decide +kernel

theorem step25753 : Forces 16 158 18 [1,3,11,0,12,10,9,17,6,0,8,16,13,5,2] [] Required := by
  refine collision 5 8 11 15 36 ?_
  decide +kernel

theorem step25754 : Forces 16 158 18 [1,3,11,0,12,10,9,0,6,17,8,16,13,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step24624 : Forces 16 158 17 [1,3,11,0,12,10,9,0,6,0,8,16,13,5,2] [] Required := by
  refine splitGap ?_ step25751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25753⟩, True.intro⟩, step25754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22836 : Forces 16 158 16 [1,3,11,0,12,10,9,0,6,0,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step24620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24622⟩, True.intro⟩, step24623⟩, True.intro⟩, step24624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20674 : Forces 16 158 15 [1,3,11,0,12,10,9,0,6,0,8,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step22836
  decide +kernel

theorem step18650 : Forces 16 158 14 [1,3,11,0,12,10,9,0,6,0,8,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step20674
  decide +kernel

theorem step14308 : Forces 16 158 13 [1,3,11,0,12,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step18645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18647⟩, True.intro⟩, step18648⟩, True.intro⟩, step18649⟩, step18650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14309 : Forces 16 158 13 [1,3,11,0,0,10,9,12,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(381,p 0x1f7cf62cc98a48b5205a8e29462678c41862083102),(286,p 0xfbe7b1664c5245a9029472268a41842082102),(571,p 0x7df318b2e5a9229481e58841842082102),(191,p 0x3ec98c59529491a2108),(95,p 0x6318)] ?_
  decide +kernel

theorem step14310 : Forces 16 158 13 [1,3,11,0,0,10,9,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 5002 [(230,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(115,p 0xfbe6316318a2a4a0e21061e58841842082102),(115,p 0x7d9318b2a4a0e21061e58841842082102),(172,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step14311 : Forces 16 158 13 [1,3,11,0,0,10,9,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step14312 : Forces 16 158 13 [1,3,11,0,0,10,9,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8614 : Forces 16 158 12 [1,3,11,0,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14307⟩, step14308⟩, True.intro⟩, True.intro⟩, step14309⟩, True.intro⟩, step14310⟩, True.intro⟩, step14311⟩, step14312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8615 : Forces 16 158 12 [1,3,0,11,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(113,p 0x3ef9ec59f3d49325a0e2d062649483c718838c2),(113,p 0x3ef9ec59b31492e5a0e290626394834618830c2),(621,p 0x3ef9ec59931492e520e25061e39482c518828c2),(170,p 0x3ed98c5972d49264a0e21061a294824418820c2),(56,p 0x1f64c62cb96a49321071a294824418820c2)] ?_
  decide +kernel

theorem step14313 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(4,p 0x3ef9ec59b31492e520e250610828f34518828c2),(4,p 0x1f7cc62cb96a495250710830b24418820c2),(2,p 0x3e6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18651 : Forces 16 158 14 [1,3,12,0,11,10,9,0,6,0,8,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step18652 : Forces 16 158 14 [1,3,12,13,11,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step18653 : Forces 16 158 14 [1,3,12,0,11,10,9,13,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18654 : Forces 16 158 14 [1,3,12,0,11,10,9,0,6,13,8,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step18655 : Forces 16 158 14 [1,3,12,0,11,10,9,0,6,0,8,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step20675 : Forces 16 158 15 [1,3,12,0,11,10,9,0,6,0,8,0,13,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step20676 : Forces 16 158 15 [1,3,12,14,11,10,9,0,6,0,8,0,13,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step20677 : Forces 16 158 15 [1,3,12,0,11,10,9,14,6,0,8,0,13,5,2] [] Required := by
  refine collision 7 9 12 15 20 ?_
  decide +kernel

theorem step20678 : Forces 16 158 15 [1,3,12,0,11,10,9,0,6,14,8,0,13,5,2] [] Required := by
  refine collision 8 10 12 15 20 ?_
  decide +kernel

theorem step20679 : Forces 16 158 15 [1,3,12,0,11,10,9,0,6,0,8,14,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step18656 : Forces 16 158 14 [1,3,12,0,11,10,9,0,6,0,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step20675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20677⟩, True.intro⟩, step20678⟩, True.intro⟩, step20679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14314 : Forces 16 158 13 [1,3,12,0,11,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step18651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18653⟩, True.intro⟩, step18654⟩, True.intro⟩, step18655⟩, step18656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14315 : Forces 16 158 13 [1,3,0,12,11,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0x1f7cf62cf98a4972d0714830941442083c718838c2),(172,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(107,p 0xfbe7b166cc524b96838a4184a0a34618830c2),(366,p 0xfbe7b166cc524b948389418420a34518828c2),(107,p 0xfbe7b1664c524b948389418420a34518828c2),(43,p 0x3ec98c5972d4926420e2c418820c2)] ?_
  decide +kernel

theorem step14316 : Forces 16 158 13 [1,3,0,0,11,10,9,12,6,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step14317 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,12,8,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x1f318c1084091c318818c2)] ?_
  decide +kernel

theorem step14318 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,0,8,12,0,5,2] [] Required := by
  refine priced 9999 [(79,p 0x1f3dac1ed59f3d49325a0e2d0612828f34618830c2),(53,p 0x1f3dac1ed59b31492e520e250612828f34518828c2),(686,p 0x1f3dac1ed59b31492e520e250610828f34518828c2),(53,p 0x1f3dac1ed59931492e520e250610828d24418820c2),(105,p 0x1f3dac1ed5992d492a4a0e250610828b24418820c2)] ?_
  decide +kernel

theorem step14319 : Forces 16 158 13 [1,3,0,0,11,10,9,0,6,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8616 : Forces 16 158 12 [1,3,0,0,11,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step14313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14314⟩, step14315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14316⟩, True.intro⟩, step14317⟩, True.intro⟩, step14318⟩, step14319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8617 : Forces 16 158 12 [1,3,0,0,0,10,9,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x3ef9ec599314916a40b51c528c4d134618830c2),(334,p 0x1f7cf62cc98a48b520528e4cd24418820c2),(666,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8618 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step8619 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step14320 : Forces 16 158 13 [1,3,0,0,0,10,9,0,6,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14321 : Forces 16 158 13 [1,3,12,0,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step18657 : Forces 16 158 14 [1,3,0,12,0,10,9,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18658 : Forces 16 158 14 [1,3,13,12,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18659 : Forces 16 158 14 [1,3,0,12,13,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18660 : Forces 16 158 14 [1,3,0,12,0,10,9,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18661 : Forces 16 158 14 [1,3,0,12,0,10,9,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18662 : Forces 16 158 14 [1,3,0,12,0,10,9,0,6,0,8,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14322 : Forces 16 158 13 [1,3,0,12,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step18657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18658⟩, True.intro⟩, step18659⟩, True.intro⟩, True.intro⟩, step18660⟩, True.intro⟩, step18661⟩, True.intro⟩, step18662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18663 : Forces 16 158 14 [1,3,0,0,12,10,9,0,6,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18664 : Forces 16 158 14 [1,3,13,0,12,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18665 : Forces 16 158 14 [1,3,0,13,12,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step18666 : Forces 16 158 14 [1,3,0,0,12,10,9,13,6,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18667 : Forces 16 158 14 [1,3,0,0,12,10,9,0,6,13,8,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18668 : Forces 16 158 14 [1,3,0,0,12,10,9,0,6,0,8,13,11,5,2] [] Required := by
  refine collision 4 7 11 15 31 ?_
  decide +kernel

theorem step14323 : Forces 16 158 13 [1,3,0,0,12,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step18663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18664⟩, step18665⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18666⟩, True.intro⟩, step18667⟩, True.intro⟩, step18668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14324 : Forces 16 158 13 [1,3,0,0,0,10,9,12,6,0,8,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step14325 : Forces 16 158 13 [1,3,0,0,0,10,9,0,6,12,8,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14326 : Forces 16 158 13 [1,3,0,0,0,10,9,0,6,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8620 : Forces 16 158 12 [1,3,0,0,0,10,9,0,6,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step14320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14321⟩, step14322⟩, step14323⟩, True.intro⟩, True.intro⟩, step14324⟩, True.intro⟩, step14325⟩, True.intro⟩, step14326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3952 : Forces 16 158 11 [1,3,0,0,0,10,9,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8614⟩, step8615⟩, step8616⟩, True.intro⟩, True.intro⟩, step8617⟩, True.intro⟩, step8618⟩, True.intro⟩, step8619⟩, step8620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3953 : Forces 16 158 11 [1,3,0,0,0,0,9,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x7df3d8b3262922d4816a3934cf2c518828c2),(128,p 0x7df3d8b3262922d4816a39344d2c518828c2),(384,p 0x7df3d8b325a922d4814a39344d2c518828c2),(257,p 0x3ef98c5972d4914a4113cb24418820c2),(128,p 0x7cc630b96a48f2c91c318818c2)] ?_
  decide +kernel

theorem step3954 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x7df3d8b1ec50f624c9883975533c718838c2),(151,p 0x7df3d8b1ec50e624c9683974cf3c718838c2),(76,p 0x7df3d8b1ec50c624b9683954cf34618830c2),(303,p 0x7df3d8b1ac50c624b9683933cf2c518828c2),(76,p 0x7cc630a92838f2cb24418820c2),(454,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3955 : Forces 16 158 11 [1,3,0,0,0,0,9,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(90,p 0x7cf6b07b567cf524c9883974d13c718838c2),(72,p 0x7cf6b07b566cc524b9683954cf34518828c2),(542,p 0x7cf6b07b566cc524b94839344f34518828c2),(72,p 0x7cf6b07b566cc524b94839344f2c518828c2),(199,p 0x7cf6b07b5664b524a9283933cb24418820c2),(162,p 0x631818c6)] ?_
  decide +kernel

end Pure16L158
