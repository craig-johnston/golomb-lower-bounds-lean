import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8421 : Forces 16 158 12 [1,3,10,0,0,0,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step8422 : Forces 16 158 12 [1,3,10,11,0,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(715,p 0x7db318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step14031 : Forces 16 158 13 [1,3,10,0,11,0,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step14032 : Forces 16 158 13 [1,3,10,12,11,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step22752 : Forces 16 158 16 [1,3,10,0,11,12,8,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22753 : Forces 16 158 16 [1,3,10,15,11,12,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22754 : Forces 16 158 16 [1,3,10,0,11,12,8,15,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step22755 : Forces 16 158 16 [1,3,10,0,11,12,8,0,6,15,9,0,0,5,2] [] Required := by
  refine priced 87 [(3,p 0xfbe7b163d8a1ec499310716830a41488e41872083902),(1,p 0xfbe7b16358a18c4972d0714830941478e41862083102),(2,p 0xfbe7b16358a18c497290712830841478c41852082902)] ?_
  decide +kernel

theorem step22756 : Forces 16 158 16 [1,3,10,0,11,12,8,0,6,0,9,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ed60f6acc98a497290712830841478a41852082902),(1,p 0xd6b45294)] ?_
  decide +kernel

theorem step22757 : Forces 16 158 16 [1,3,10,0,11,12,8,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step20643 : Forces 16 158 15 [1,3,10,0,11,12,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22754⟩, True.intro⟩, step22755⟩, True.intro⟩, step22756⟩, step22757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18402 : Forces 16 158 14 [1,3,10,0,11,12,8,0,6,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20643
  decide +kernel

theorem step14033 : Forces 16 158 13 [1,3,10,0,11,12,8,0,6,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18402
  decide +kernel

theorem step14034 : Forces 16 158 13 [1,3,10,0,11,0,8,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x1f7cf62cd98a48b5205a8e54931478e41862083102),(156,p 0x1f7cf62cc98a48b5205a8e4c831478c41852082902),(469,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(157,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(468,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step14035 : Forces 16 158 13 [1,3,10,0,11,0,8,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 10003 [(308,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(307,p 0x1f7cf62c631431892e520e4c731468a41852082902),(308,p 0x7db318b264a0e3c731458841842082102),(462,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step14036 : Forces 16 158 13 [1,3,10,0,11,0,8,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59931492e520e4c831468a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22758 : Forces 16 158 16 [1,3,10,0,11,0,8,0,6,0,9,0,12,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22759 : Forces 16 158 16 [1,3,10,15,11,0,8,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf62cf9aa4972d072a418a1cc40c61863083182),(58,p 0x1f3d8b3a62925ca41c99062873103186),(174,p 0x1f3d8b3662925ca41c99062873103186),(173,p 0xf9ec59b2d492e520e4c83143988),(405,p 0xf9ac5972d492a4a0e4473143188),(404,p 0xd630b94a49321071e318a),(231,p 0x14a508420318c)] ?_
  decide +kernel

theorem step24560 : Forces 16 158 17 [1,3,10,0,11,15,8,0,6,0,9,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24561 : Forces 16 158 17 [1,3,10,16,11,15,8,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step24562 : Forces 16 158 17 [1,3,10,0,11,15,8,16,6,0,9,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ec599314916a40a51c68a41852082902),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step26110 : Forces 16 158 19 [1,3,10,0,11,15,8,0,6,16,9,0,12,5,2] [18] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step26111 : Forces 16 158 19 [1,3,10,18,11,15,8,0,6,16,9,0,12,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step26112 : Forces 16 158 19 [1,3,10,0,11,15,8,18,6,16,9,0,12,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step26113 : Forces 16 158 19 [1,3,10,0,11,15,8,0,6,16,9,18,12,5,2] [] Required := by
  refine priced 9 [(1,p 0xb94838941868a41852082902)] ?_
  decide +kernel

theorem step25745 : Forces 16 158 18 [1,3,10,0,11,15,8,0,6,16,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step26110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24563 : Forces 16 158 17 [1,3,10,0,11,15,8,0,6,16,9,0,12,5,2] [] Required := by
  refine advance 12 14 ?_ step25745
  decide +kernel

theorem step24564 : Forces 16 158 17 [1,3,10,0,11,15,8,0,6,0,9,16,12,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a497290712830841468a41852082902),(555,p 0x64c524a94838941868a41852082902)] ?_
  decide +kernel

theorem step22760 : Forces 16 158 16 [1,3,10,0,11,15,8,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step24560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24562⟩, True.intro⟩, step24563⟩, True.intro⟩, step24564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22761 : Forces 16 158 16 [1,3,10,0,11,0,8,15,6,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step22762 : Forces 16 158 16 [1,3,10,0,11,0,8,0,6,15,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step22763 : Forces 16 158 16 [1,3,10,0,11,0,8,0,6,0,9,15,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20644 : Forces 16 158 15 [1,3,10,0,11,0,8,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step22758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22759⟩, True.intro⟩, step22760⟩, True.intro⟩, step22761⟩, True.intro⟩, step22762⟩, True.intro⟩, step22763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18403 : Forces 16 158 14 [1,3,10,0,11,0,8,0,6,0,9,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step20644
  decide +kernel

theorem step14037 : Forces 16 158 13 [1,3,10,0,11,0,8,0,6,0,9,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step18403
  decide +kernel

theorem step8423 : Forces 16 158 12 [1,3,10,0,11,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step14031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14032⟩, True.intro⟩, step14033⟩, True.intro⟩, step14034⟩, True.intro⟩, step14035⟩, True.intro⟩, step14036⟩, step14037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14038 : Forces 16 158 13 [1,3,10,0,0,11,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step14039 : Forces 16 158 13 [1,3,10,12,0,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step22764 : Forces 16 158 16 [1,3,10,0,12,11,8,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22765 : Forces 16 158 16 [1,3,10,15,12,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22766 : Forces 16 158 16 [1,3,10,0,12,11,8,15,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step22767 : Forces 16 158 16 [1,3,10,0,12,11,8,0,6,15,9,0,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0xfbe7b163d8a1cc4992d0716830a41488e41872083902),(810,p 0xf98c6084202108)] ?_
  decide +kernel

theorem step22768 : Forces 16 158 16 [1,3,10,0,12,11,8,0,6,0,9,15,0,5,2] [] Required := by
  refine priced 10000 [(177,p 0xf9ed60f6acf9ea4992d0716830941478e41872083902),(708,p 0xf9ed60f6acc98a497290712830841478a41852082902),(88,p 0x3dad2e52924c841c2108)] ?_
  decide +kernel

theorem step24565 : Forces 16 158 17 [1,3,10,0,12,11,8,0,6,0,9,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24566 : Forces 16 158 17 [1,3,10,16,12,11,8,0,6,0,9,0,15,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24567 : Forces 16 158 17 [1,3,10,0,12,11,8,16,6,0,9,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24568 : Forces 16 158 17 [1,3,10,0,12,11,8,0,6,16,9,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step24569 : Forces 16 158 17 [1,3,10,0,12,11,8,0,6,0,9,16,15,5,2] [] Required := by
  refine collision 4 7 11 13 31 ?_
  decide +kernel

theorem step22769 : Forces 16 158 16 [1,3,10,0,12,11,8,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step24565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24567⟩, True.intro⟩, step24568⟩, True.intro⟩, step24569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20645 : Forces 16 158 15 [1,3,10,0,12,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22766⟩, True.intro⟩, step22767⟩, True.intro⟩, step22768⟩, step22769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18404 : Forces 16 158 14 [1,3,10,0,12,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20645
  decide +kernel

theorem step14040 : Forces 16 158 13 [1,3,10,0,12,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18404
  decide +kernel

theorem step14041 : Forces 16 158 13 [1,3,10,0,0,11,8,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x7dd318b2e5a9229481e58841842082102),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step14042 : Forces 16 158 13 [1,3,10,0,0,11,8,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 5002 [(230,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(115,p 0xfbe6316318a2a4a0e21061e58841842082102),(115,p 0x7d9318b2a4a0e21061e58841842082102),(172,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step14043 : Forces 16 158 13 [1,3,10,0,0,11,8,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step14044 : Forces 16 158 13 [1,3,10,0,0,11,8,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step8424 : Forces 16 158 12 [1,3,10,0,0,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step14038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14039⟩, step14040⟩, True.intro⟩, True.intro⟩, step14041⟩, True.intro⟩, step14042⟩, True.intro⟩, step14043⟩, step14044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8425 : Forces 16 158 12 [1,3,10,0,0,0,8,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x3ef9cc599314916a40b51c9a268a41852082902),(645,p 0x1f7cc62cb96a48a52099e58a41842082102),(323,p 0xf98c60a5286962108),(645,p 0x318c1a294a)] ?_
  decide +kernel

theorem step8426 : Forces 16 158 12 [1,3,10,0,0,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 10002 [(345,p 0x3ef9ec58f6287b1264b41cba678e41872083902),(431,p 0x3ef9ac58c62863125ca41c99e68a41852082902),(86,p 0xfb2631654941c79a2108),(517,p 0xf98c6084206962108)] ?_
  decide +kernel

theorem step8427 : Forces 16 158 12 [1,3,10,0,0,0,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b583dab3262925ca41c99e68a41852082902),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step8428 : Forces 16 158 12 [1,3,10,0,0,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3868 : Forces 16 158 11 [1,3,10,0,0,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8422⟩, step8423⟩, step8424⟩, True.intro⟩, step8425⟩, True.intro⟩, step8426⟩, True.intro⟩, step8427⟩, step8428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3869 : Forces 16 158 11 [1,3,0,10,0,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(208,p 0x7df3d8b3e7a9264b41cba641483c718838c2),(104,p 0x7df3d8b3662925ca41c99e39482c518828c2),(521,p 0x7df3d8b325a925ca41c99e39482c518828c2),(209,p 0x7db318b2e5a924c941c89a294824418820c2),(208,p 0xd6b4318c)] ?_
  decide +kernel

theorem step8429 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14045 : Forces 16 158 13 [1,3,11,0,10,0,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step14046 : Forces 16 158 13 [1,3,11,12,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step18405 : Forces 16 158 14 [1,3,11,0,10,12,8,0,6,0,9,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step18406 : Forces 16 158 14 [1,3,11,13,10,12,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step18407 : Forces 16 158 14 [1,3,11,0,10,12,8,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(877,p 0x3ef9ec599314916a40a51c68c41852082902),(176,p 0xfb263165cb52448841842082102),(351,p 0xfb263165ca5242108),(175,p 0x3e631854a5242108)] ?_
  decide +kernel

theorem step18408 : Forces 16 158 14 [1,3,11,0,10,12,8,0,6,13,9,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step18409 : Forces 16 158 14 [1,3,11,0,10,12,8,0,6,0,9,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step18410 : Forces 16 158 14 [1,3,11,0,10,12,8,0,6,0,9,0,13,5,2] [] Required := by
  refine collision 5 7 12 15 20 ?_
  decide +kernel

theorem step14047 : Forces 16 158 13 [1,3,11,0,10,12,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18407⟩, True.intro⟩, step18408⟩, True.intro⟩, step18409⟩, step18410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14048 : Forces 16 158 13 [1,3,11,0,10,0,8,12,6,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(156,p 0x1f7cf62cd98a48b5205a8e54931478e41862083102),(156,p 0x1f7cf62cc98a48b5205a8e4c831478c41852082902),(469,p 0x1f7cf62cc98a48b5205a8e4c831468a41852082902),(157,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(468,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step14049 : Forces 16 158 13 [1,3,11,0,10,0,8,0,6,12,9,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x1f7cf62c7b143d89325a0e5ca31488e41872083902),(286,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(238,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step14050 : Forces 16 158 13 [1,3,11,0,10,0,8,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59931492e520e4c831468a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step18411 : Forces 16 158 14 [1,3,11,0,10,0,8,0,6,0,9,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step18412 : Forces 16 158 14 [1,3,11,13,10,0,8,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 10002 [(270,p 0x7cf62cd98a4972d072a498a1cc40e61873083982),(271,p 0xf9ec59931492e520e4c73143988),(270,p 0xf9ec59931492a4a0e4473143188),(811,p 0x19318b2e52924c841c398c)] ?_
  decide +kernel

theorem step24570 : Forces 16 158 17 [1,3,11,0,10,13,8,0,6,0,9,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24571 : Forces 16 158 17 [1,3,11,16,10,13,8,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step24572 : Forces 16 158 17 [1,3,11,0,10,13,8,16,6,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c60a5282108)] ?_
  decide +kernel

theorem step24573 : Forces 16 158 17 [1,3,11,0,10,13,8,0,6,16,9,0,12,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step26114 : Forces 16 158 19 [1,3,11,0,10,13,8,0,6,0,9,16,12,5,2] [18] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step26115 : Forces 16 158 19 [1,3,11,18,10,13,8,0,6,0,9,16,12,5,2] [] Required := by
  refine collision 0 4 11 14 33 ?_
  decide +kernel

theorem step26116 : Forces 16 158 19 [1,3,11,0,10,13,8,18,6,0,9,16,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step26117 : Forces 16 158 19 [1,3,11,0,10,13,8,0,6,18,9,16,12,5,2] [] Required := by
  refine collision 8 11 11 14 33 ?_
  decide +kernel

theorem step25746 : Forces 16 158 18 [1,3,11,0,10,13,8,0,6,0,9,16,12,5,2] [] Required := by
  refine splitGap ?_ step26114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26116⟩, True.intro⟩, step26117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24574 : Forces 16 158 17 [1,3,11,0,10,13,8,0,6,0,9,16,12,5,2] [] Required := by
  refine advance 12 14 ?_ step25746
  decide +kernel

theorem step22770 : Forces 16 158 16 [1,3,11,0,10,13,8,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step24570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24572⟩, True.intro⟩, step24573⟩, True.intro⟩, step24574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20646 : Forces 16 158 15 [1,3,11,0,10,13,8,0,6,0,9,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step22770
  decide +kernel

theorem step18413 : Forces 16 158 14 [1,3,11,0,10,13,8,0,6,0,9,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step20646
  decide +kernel

theorem step18414 : Forces 16 158 14 [1,3,11,0,10,0,8,13,6,0,9,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step18415 : Forces 16 158 14 [1,3,11,0,10,0,8,0,6,13,9,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step18416 : Forces 16 158 14 [1,3,11,0,10,0,8,0,6,0,9,13,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c731468a41852082902),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step14051 : Forces 16 158 13 [1,3,11,0,10,0,8,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step18411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18412⟩, True.intro⟩, step18413⟩, True.intro⟩, step18414⟩, True.intro⟩, step18415⟩, True.intro⟩, step18416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8430 : Forces 16 158 12 [1,3,11,0,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step14045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14046⟩, True.intro⟩, step14047⟩, True.intro⟩, step14048⟩, True.intro⟩, step14049⟩, True.intro⟩, step14050⟩, step14051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8431 : Forces 16 158 12 [1,3,0,11,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f31492e5a0e54931441883c718838c2),(106,p 0x3ef9ec59f31492e5a0e549314398834618830c2),(21,p 0x3ef9ec59b31492e5a0e549314398834618830c2),(699,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(22,p 0x3ef9ec59931492e520e4c8314398834518828c2),(106,p 0x3ec98c5972d492e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step8432 : Forces 16 158 12 [1,3,0,0,10,11,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec59f3d49325a0e2d061482913c718838c2),(3,p 0x3ef9ec59b31492e520e250612828f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step8433 : Forces 16 158 12 [1,3,0,0,10,0,8,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 5002 [(69,p 0x3ef9ec59b314916a40b51ca9262913c618830c2),(69,p 0x3ef9ec599314916a40b51c992628f34518828c2),(276,p 0x3ef9ec599314916a40b51c992628d2c518828c2),(69,p 0x3ef9ec599314916a40a51c990628d2c518828c2),(103,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step8434 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(286,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(238,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step8435 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9998 [(57,p 0x3e7b583dab3e7a9264c41cb94628f34618830c2),(29,p 0x3e7b583dab3662925ca41c992628f34518828c2),(774,p 0x3e7b583dab3662925ca41c990628f34518828c2),(28,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(172,p 0x1f39ac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step14052 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,0,9,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14053 : Forces 16 158 13 [1,3,12,0,10,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14054 : Forces 16 158 13 [1,3,0,12,10,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18417 : Forces 16 158 14 [1,3,0,0,10,12,8,0,6,0,9,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18418 : Forces 16 158 14 [1,3,13,0,10,12,8,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step18419 : Forces 16 158 14 [1,3,0,13,10,12,8,0,6,0,9,0,11,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18420 : Forces 16 158 14 [1,3,0,0,10,12,8,13,6,0,9,0,11,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18421 : Forces 16 158 14 [1,3,0,0,10,12,8,0,6,13,9,0,11,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step18422 : Forces 16 158 14 [1,3,0,0,10,12,8,0,6,0,9,13,11,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step14055 : Forces 16 158 13 [1,3,0,0,10,12,8,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18418⟩, step18419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18420⟩, True.intro⟩, step18421⟩, True.intro⟩, step18422⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14056 : Forces 16 158 13 [1,3,0,0,10,0,8,12,6,0,9,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step14057 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,12,9,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14058 : Forces 16 158 13 [1,3,0,0,10,0,8,0,6,0,9,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8436 : Forces 16 158 12 [1,3,0,0,10,0,8,0,6,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step14052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14053⟩, step14054⟩, True.intro⟩, step14055⟩, True.intro⟩, step14056⟩, True.intro⟩, step14057⟩, True.intro⟩, step14058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3870 : Forces 16 158 11 [1,3,0,0,10,0,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8430⟩, step8431⟩, True.intro⟩, step8432⟩, True.intro⟩, step8433⟩, True.intro⟩, step8434⟩, True.intro⟩, step8435⟩, step8436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8437 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14059 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step14060 : Forces 16 158 13 [1,3,11,12,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(89,p 0x1f7cf62cc98a49729071283111ca40c51862883142),(491,p 0x1f7cf62cc98a497290712830f1ca40a51852882942),(224,p 0x1f7cf62cc98a495250712830f1ca40a51852882942),(357,p 0x3ed98c5972d49264a0e21061a2948),(446,p 0x1f64c62cb96a49321071a2948)] ?_
  decide +kernel

theorem step18423 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,0,9,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step18424 : Forces 16 158 14 [1,3,11,13,12,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step18425 : Forces 16 158 14 [1,3,11,0,12,10,8,13,6,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d4816a38a51878c41862083102),(4,p 0x3ef9ec59b314916a40a51c78c41852082902),(4,p 0x1f7cc62cb96a48a52058841842082102),(2,p 0xf98c60a5282108)] ?_
  decide +kernel

theorem step18426 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,13,9,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step18427 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,0,9,13,0,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step18428 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,0,9,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 18 ?_
  decide +kernel

theorem step14061 : Forces 16 158 13 [1,3,11,0,12,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18425⟩, True.intro⟩, step18426⟩, True.intro⟩, step18427⟩, step18428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14062 : Forces 16 158 13 [1,3,11,0,0,10,8,12,6,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step14063 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,12,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step14064 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,0,9,12,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step14065 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step8438 : Forces 16 158 12 [1,3,11,0,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step14059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14060⟩, step14061⟩, True.intro⟩, True.intro⟩, step14062⟩, True.intro⟩, step14063⟩, True.intro⟩, step14064⟩, step14065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8439 : Forces 16 158 12 [1,3,0,11,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(159,p 0x3ef9ec59f3d49325a0e2d062649483c718838c2),(635,p 0x3ef9ec59931492e520e25061e39482c518828c2),(317,p 0x3ed98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step14066 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(4,p 0x3ef9ec59b31492e520e250610828f34518828c2),(4,p 0x1f7cc62cb96a495250710830b24418820c2),(2,p 0x3e6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18429 : Forces 16 158 14 [1,3,12,0,11,10,8,0,6,0,9,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step18430 : Forces 16 158 14 [1,3,12,13,11,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step18431 : Forces 16 158 14 [1,3,12,0,11,10,8,13,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18432 : Forces 16 158 14 [1,3,12,0,11,10,8,0,6,13,9,0,0,5,2] [] Required := by
  refine priced 10003 [(215,p 0xfbe7b163d8a1ec4992d0714830941478e41872083902),(323,p 0xfbe7b16318a18c497290712830941478c41852082902),(215,p 0xfbe7b16318a18c497290712830841478c41852082902),(322,p 0x3ec98c5894202108),(323,p 0xf98c6094202108)] ?_
  decide +kernel

theorem step18433 : Forces 16 158 14 [1,3,12,0,11,10,8,0,6,0,9,13,0,5,2] [] Required := by
  refine priced 10003 [(215,p 0xf9ed60f6acf9ea4992d0714830941478e41872083902),(323,p 0xf9ed60f6acc98a497290712830941478c41852082902),(215,p 0xf9ed60f6acc98a497290712830841478c41852082902),(645,p 0xf6b4a94a4894202108)] ?_
  decide +kernel

theorem step18434 : Forces 16 158 14 [1,3,12,0,11,10,8,0,6,0,9,0,13,5,2] [] Required := by
  refine collision 5 7 12 14 18 ?_
  decide +kernel

theorem step14067 : Forces 16 158 13 [1,3,12,0,11,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18431⟩, True.intro⟩, step18432⟩, True.intro⟩, step18433⟩, step18434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14068 : Forces 16 158 13 [1,3,0,12,11,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0x1f7cf62cf98a4972d0714830941442083c718838c2),(172,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(107,p 0xfbe7b166cc524b96838a4184a0a34618830c2),(366,p 0xfbe7b166cc524b948389418420a34518828c2),(107,p 0xfbe7b1664c524b948389418420a34518828c2),(43,p 0x3ec98c5972d4926420e2c418820c2)] ?_
  decide +kernel

theorem step14069 : Forces 16 158 13 [1,3,0,0,11,10,8,12,6,0,9,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step14070 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,12,9,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step14071 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,0,9,12,0,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step18435 : Forces 16 158 14 [1,3,0,0,11,10,8,0,6,0,9,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18436 : Forces 16 158 14 [1,3,13,0,11,10,8,0,6,0,9,0,12,5,2] [] Required := by
  refine collision 0 3 12 14 17 ?_
  decide +kernel

theorem step18437 : Forces 16 158 14 [1,3,0,13,11,10,8,0,6,0,9,0,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18438 : Forces 16 158 14 [1,3,0,0,11,10,8,13,6,0,9,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step18439 : Forces 16 158 14 [1,3,0,0,11,10,8,0,6,13,9,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step18440 : Forces 16 158 14 [1,3,0,0,11,10,8,0,6,0,9,13,12,5,2] [] Required := by
  refine priced 10001 [(251,p 0x1f39492e5a0e290612828f3c618830c2),(151,p 0x1b31492e520e250612828f34518828c2),(151,p 0x1931492e520e250612828f34518828c2),(151,p 0x1931492e520e250610828f34518828c2),(150,p 0xb96a495250710830d24418820c2),(101,p 0x5cb524992838b24318818c2),(301,p 0x1529491284091c318818c2)] ?_
  decide +kernel

theorem step14072 : Forces 16 158 13 [1,3,0,0,11,10,8,0,6,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step18435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18436⟩, step18437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18438⟩, True.intro⟩, step18439⟩, True.intro⟩, step18440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8440 : Forces 16 158 12 [1,3,0,0,11,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step14066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14067⟩, step14068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step14069⟩, True.intro⟩, step14070⟩, True.intro⟩, step14071⟩, step14072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8441 : Forces 16 158 12 [1,3,0,0,0,10,8,11,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(397,p 0x3ef9ec59f314916a40b51c528c4cf34618830c2),(79,p 0x3ef9ec599314916a40b51c528c4cf34618830c2),(238,p 0xfbe6b165cb524529044d24418820c2),(476,p 0xfbe63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8442 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,11,9,0,0,5,2] [] Required := by
  refine priced 10003 [(67,p 0x3ef9ec58f6287b1264c41c5a0c5533c718838c2),(151,p 0x3ef9ec58f6287b1264b41c5a0c5533c718838c2),(67,p 0x3ef9ec58f6287b1264b41c5a0c4cf3c718838c2),(251,p 0x3ef9ec58f6287b1264b41c5a0c44f3c618830c2),(168,p 0xfb2631654941c420c34b24418820c2),(485,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step8443 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,9,11,0,5,2] [] Required := by
  refine priced 9995 [(76,p 0x3e7b583dab3e7a9264c41c5a0c5533c718838c2),(77,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(534,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(76,p 0x3e7b583dab3262925ca41c4a0c44d2c418820c2),(229,p 0x3e7b583dab32629254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step8444 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step3871 : Forces 16 158 11 [1,3,0,0,0,10,8,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step8437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8438⟩, step8439⟩, step8440⟩, True.intro⟩, True.intro⟩, step8441⟩, True.intro⟩, step8442⟩, True.intro⟩, step8443⟩, step8444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3872 : Forces 16 158 11 [1,3,0,0,0,0,8,10,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x7df3d8b3262922d4816a3934cf2c518828c2),(128,p 0x7df3d8b3262922d4816a39344d2c518828c2),(384,p 0x7df3d8b325a922d4814a39344d2c518828c2),(257,p 0x3ef98c5972d4914a4113cb24418820c2),(128,p 0x7cc630b96a48f2c91c318818c2)] ?_
  decide +kernel

theorem step3873 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,10,9,0,0,5,2] [] Required := by
  refine priced 9999 [(325,p 0x7df3d8b1ec50f624c9883975513c718838c2),(325,p 0x7df3d8b1ac50c624b9683933cf2c518828c2),(163,p 0x7cc630990838f34b24418820c2),(407,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3874 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(90,p 0x7cf6b07b567cf524c9883974d13c718838c2),(72,p 0x7cf6b07b566cc524b9683954cf34518828c2),(542,p 0x7cf6b07b566cc524b94839344f34518828c2),(72,p 0x7cf6b07b566cc524b94839344f2c518828c2),(199,p 0x7cf6b07b5664b524a9283933cb24418820c2),(162,p 0x631818c6)] ?_
  decide +kernel

end Pure16L158
