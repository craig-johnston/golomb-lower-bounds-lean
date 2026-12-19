import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3336 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,0,9,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7383 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step7384 : Forces 16 158 12 [1,3,10,11,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(690,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(344,p 0x7df318b2e5a9254941c89e2948),(345,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step12943 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step12944 : Forces 16 158 13 [1,3,10,12,11,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step22256 : Forces 16 158 16 [1,3,10,0,11,12,6,0,8,0,9,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22257 : Forces 16 158 16 [1,3,10,15,11,12,6,0,8,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step22258 : Forces 16 158 16 [1,3,10,0,11,12,6,15,8,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step22259 : Forces 16 158 16 [1,3,10,0,11,12,6,0,8,15,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step22260 : Forces 16 158 16 [1,3,10,0,11,12,6,0,8,0,9,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ed60f6acc98a497290712830841478a41852082902),(1,p 0xd6b45294)] ?_
  decide +kernel

theorem step24104 : Forces 16 158 17 [1,3,10,0,11,12,6,0,8,0,9,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24105 : Forces 16 158 17 [1,3,10,16,11,12,6,0,8,0,9,0,15,5,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step24106 : Forces 16 158 17 [1,3,10,0,11,12,6,16,8,0,9,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step24107 : Forces 16 158 17 [1,3,10,0,11,12,6,0,8,16,9,0,15,5,2] [] Required := by
  refine priced 9997 [(571,p 0x3e7b163d8a1ac4972d0714830941478e41872083902),(858,p 0x3263164c841c2108)] ?_
  decide +kernel

theorem step25589 : Forces 16 158 18 [1,3,10,0,11,12,6,0,8,0,9,16,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step25590 : Forces 16 158 18 [1,3,10,17,11,12,6,0,8,0,9,16,15,5,2] [] Required := by
  refine collision 2 5 11 15 38 ?_
  decide +kernel

theorem step25591 : Forces 16 158 18 [1,3,10,0,11,12,6,17,8,0,9,16,15,5,2] [] Required := by
  refine collision 6 9 11 13 31 ?_
  decide +kernel

theorem step25592 : Forces 16 158 18 [1,3,10,0,11,12,6,0,8,17,9,16,15,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step24108 : Forces 16 158 17 [1,3,10,0,11,12,6,0,8,0,9,16,15,5,2] [] Required := by
  refine splitGap ?_ step25589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25591⟩, True.intro⟩, step25592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22261 : Forces 16 158 16 [1,3,10,0,11,12,6,0,8,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step24104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24106⟩, True.intro⟩, step24107⟩, True.intro⟩, step24108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20180 : Forces 16 158 15 [1,3,10,0,11,12,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22258⟩, True.intro⟩, step22259⟩, True.intro⟩, step22260⟩, step22261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17841 : Forces 16 158 14 [1,3,10,0,11,12,6,0,8,0,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20180
  decide +kernel

theorem step12945 : Forces 16 158 13 [1,3,10,0,11,12,6,0,8,0,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17841
  decide +kernel

theorem step12946 : Forces 16 158 13 [1,3,10,0,11,0,6,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7cf62cc98a48b5205a8e4c931478a41852082902),(477,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step22262 : Forces 16 158 16 [1,3,10,0,11,0,6,0,8,12,9,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22263 : Forces 16 158 16 [1,3,10,15,11,0,6,0,8,12,9,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step22264 : Forces 16 158 16 [1,3,10,0,11,15,6,0,8,12,9,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step22265 : Forces 16 158 16 [1,3,10,0,11,0,6,15,8,12,9,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22266 : Forces 16 158 16 [1,3,10,0,11,0,6,0,8,12,9,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step22267 : Forces 16 158 16 [1,3,10,0,11,0,6,0,8,12,9,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20181 : Forces 16 158 15 [1,3,10,0,11,0,6,0,8,12,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22263⟩, True.intro⟩, step22264⟩, True.intro⟩, step22265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22266⟩, step22267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17842 : Forces 16 158 14 [1,3,10,0,11,0,6,0,8,12,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20181
  decide +kernel

theorem step12947 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,12,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17842
  decide +kernel

theorem step12948 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step22268 : Forces 16 158 16 [1,3,10,0,11,0,6,0,8,0,9,0,12,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22269 : Forces 16 158 16 [1,3,10,15,11,0,6,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf62cf9aa4972d072a418a1cc40c61863083182),(58,p 0x1f3d8b3a62925ca41c99062873103186),(174,p 0x1f3d8b3662925ca41c99062873103186),(173,p 0xf9ec59b2d492e520e4c83143988),(405,p 0xf9ac5972d492a4a0e4473143188),(404,p 0xd630b94a49321071e318a),(231,p 0x14a508420318c)] ?_
  decide +kernel

theorem step22270 : Forces 16 158 16 [1,3,10,0,11,15,6,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step22271 : Forces 16 158 16 [1,3,10,0,11,0,6,15,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step24109 : Forces 16 158 17 [1,3,10,0,11,0,6,0,8,15,9,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24110 : Forces 16 158 17 [1,3,10,16,11,0,6,0,8,15,9,0,12,5,2] [] Required := by
  refine priced 10 [(1,p 0xf98c595250722398a),(1,p 0xf98c59325071e398a),(1,p 0x318c)] ?_
  decide +kernel

theorem step26069 : Forces 16 158 19 [1,3,10,0,11,16,6,0,8,15,9,0,12,5,2] [18] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step26070 : Forces 16 158 19 [1,3,10,18,11,16,6,0,8,15,9,0,12,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step26071 : Forces 16 158 19 [1,3,10,0,11,16,6,18,8,15,9,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step26072 : Forces 16 158 19 [1,3,10,0,11,16,6,0,8,15,9,18,12,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step25593 : Forces 16 158 18 [1,3,10,0,11,16,6,0,8,15,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step26069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24111 : Forces 16 158 17 [1,3,10,0,11,16,6,0,8,15,9,0,12,5,2] [] Required := by
  refine advance 12 14 ?_ step25593
  decide +kernel

theorem step24112 : Forces 16 158 17 [1,3,10,0,11,0,6,16,8,15,9,0,12,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step24113 : Forces 16 158 17 [1,3,10,0,11,0,6,0,8,15,9,16,12,5,2] [] Required := by
  refine priced 8 [(1,p 0x2a520e44731458a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step22272 : Forces 16 158 16 [1,3,10,0,11,0,6,0,8,15,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step24109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24110⟩, True.intro⟩, step24111⟩, True.intro⟩, step24112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22273 : Forces 16 158 16 [1,3,10,0,11,0,6,0,8,0,9,15,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20182 : Forces 16 158 15 [1,3,10,0,11,0,6,0,8,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step22268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22269⟩, True.intro⟩, step22270⟩, True.intro⟩, step22271⟩, True.intro⟩, step22272⟩, True.intro⟩, step22273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17843 : Forces 16 158 14 [1,3,10,0,11,0,6,0,8,0,9,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step20182
  decide +kernel

theorem step12949 : Forces 16 158 13 [1,3,10,0,11,0,6,0,8,0,9,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step17843
  decide +kernel

theorem step7385 : Forces 16 158 12 [1,3,10,0,11,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12944⟩, True.intro⟩, step12945⟩, True.intro⟩, step12946⟩, True.intro⟩, step12947⟩, True.intro⟩, step12948⟩, step12949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12950 : Forces 16 158 13 [1,3,10,0,0,11,6,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step12951 : Forces 16 158 13 [1,3,10,12,0,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a49729071283111ca40c51852882942),(1,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step12952 : Forces 16 158 13 [1,3,10,0,12,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x1f7cf62cf9aa4972d0714830941478e41872083902),(156,p 0x1f7cf62cc98a497290712830941478c41852082902),(312,p 0x1f7cf62cc98a497290712830841478a41852082902),(157,p 0x7d9318b2e52924c841c2108),(625,p 0xe98c60a5284210)] ?_
  decide +kernel

theorem step12953 : Forces 16 158 13 [1,3,10,0,0,11,6,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12954 : Forces 16 158 13 [1,3,10,0,0,11,6,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10006 [(124,p 0x1f7cf62c7b143d89325a0e2d062a88e41872083902),(207,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(124,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(413,p 0x7df318b2a4a0e21061e58841842082102),(82,p 0x3ed98c59321071a48841842082102),(207,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step12955 : Forces 16 158 13 [1,3,10,0,0,11,6,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(592,p 0x1f3dac1ed59931492e520e25062278a41852082902),(269,p 0x1f3dac1cd5992d49264a0e21061e58841842082102),(107,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step12956 : Forces 16 158 13 [1,3,10,0,0,11,6,0,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 12 14 17 ?_
  decide +kernel

theorem step7386 : Forces 16 158 12 [1,3,10,0,0,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12951⟩, step12952⟩, True.intro⟩, True.intro⟩, step12953⟩, True.intro⟩, step12954⟩, True.intro⟩, step12955⟩, step12956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7387 : Forces 16 158 12 [1,3,10,0,0,0,6,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(377,p 0x3ef9ec59b314916a40b51caa678c41852082902),(378,p 0x3ef9ec599314916a40a51c9a278a41852082902),(377,p 0x1f7cc62cb96a48a52089e58841842082102),(189,p 0xf98c60a5286962108)] ?_
  decide +kernel

theorem step7388 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(413,p 0x3ef9ec58c62863125ca41c99e68a41852082902),(331,p 0xfb663164c941c79e58841842082102),(41,p 0x3e63184c841c7962108),(372,p 0xf98c6084207962108),(248,p 0x294a)] ?_
  decide +kernel

theorem step7389 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 9998 [(72,p 0x3e7b583dab3e7a9264c41cba678e41872083902),(397,p 0x3e7b583dab3662925ca41c9a278c41852082902),(397,p 0x3e7b583dab3262925ca41c9a268a41852082902),(181,p 0x3e7b5835ab325a924c941c89e58841842082102),(108,p 0x6b5a294a1a294a),(542,p 0x318c)] ?_
  decide +kernel

theorem step7390 : Forces 16 158 12 [1,3,10,0,0,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3337 : Forces 16 158 11 [1,3,10,0,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step7383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7384⟩, step7385⟩, step7386⟩, True.intro⟩, step7387⟩, True.intro⟩, step7388⟩, True.intro⟩, step7389⟩, step7390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3338 : Forces 16 158 11 [1,3,0,10,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 500001 [(11111,p 0x7df3d8b3e7a9264b41cba641483c718838c2),(1389,p 0x7df3d8b3662925ca41c99e39482c518828c2),(26389,p 0x7df3d8b325a925ca41c99e39482c518828c2),(8333,p 0x7df318b2e5a9254941c89e294824418820c2),(5556,p 0x7db318b2e5a924c941c79a294824418820c2),(8333,p 0xd6b4318c)] ?_
  decide +kernel

theorem step7391 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12957 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step12958 : Forces 16 158 13 [1,3,11,12,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step12959 : Forces 16 158 13 [1,3,11,0,10,12,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf9aa4972d0714830941478e41872083902),(3,p 0x1f7cf62cc98a497290712830941478a41852082902),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12960 : Forces 16 158 13 [1,3,11,0,10,0,6,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7cf62cc98a48b5205a8e4c931478a41852082902),(477,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step12961 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x1f7cf62c7b143d89325a0e5ca31488e41872083902),(727,p 0x1f7cf62c6b1431892e5a0e4c831478c41852082902),(455,p 0x1f318c1084073182108)] ?_
  decide +kernel

theorem step12962 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step17844 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,0,9,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step17845 : Forces 16 158 14 [1,3,11,13,10,0,6,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 10002 [(270,p 0x7cf62cd98a4972d072a498a1cc40e61873083982),(271,p 0xf9ec59931492e520e4c73143988),(270,p 0xf9ec59931492a4a0e4473143188),(811,p 0x19318b2e52924c841c398c)] ?_
  decide +kernel

theorem step17846 : Forces 16 158 14 [1,3,11,0,10,13,6,0,8,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step17847 : Forces 16 158 14 [1,3,11,0,10,0,6,13,8,0,9,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step17848 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,13,9,0,12,5,2] [] Required := by
  refine priced 9998 [(357,p 0x7cf62c6b1431892e5a0e4c831478a41852082902),(357,p 0x7cf62c6b1431892e520e4c831478a41852082902),(357,p 0x1b318b264a0e3c731458841842082102),(1072,p 0x318c1084073182108)] ?_
  decide +kernel

theorem step17849 : Forces 16 158 14 [1,3,11,0,10,0,6,0,8,0,9,13,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c731468a41852082902),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step12963 : Forces 16 158 13 [1,3,11,0,10,0,6,0,8,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step17844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17845⟩, True.intro⟩, step17846⟩, True.intro⟩, step17847⟩, True.intro⟩, step17848⟩, True.intro⟩, step17849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7392 : Forces 16 158 12 [1,3,11,0,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12958⟩, True.intro⟩, step12959⟩, True.intro⟩, step12960⟩, True.intro⟩, step12961⟩, True.intro⟩, step12962⟩, step12963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7393 : Forces 16 158 12 [1,3,0,11,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(128,p 0x3ef9ec59b31492e5a0e549314418834618830c2),(769,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(129,p 0x7cc630b96a49325071e318a24418820c2),(256,p 0xd6b45294)] ?_
  decide +kernel

theorem step7394 : Forces 16 158 12 [1,3,0,0,10,11,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x3ef9ec59f35492e5a0e290612828f3c718838c2),(371,p 0x3ef9ec59931492e520e250612828f2c518828c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step7395 : Forces 16 158 12 [1,3,0,0,10,0,6,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3ef9ec599314916a40b51c992628f2c518828c2),(477,p 0x3e6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step7396 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(3,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(5,p 0xd6b418c6)] ?_
  decide +kernel

theorem step7397 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 9998 [(60,p 0x3e7b583dab3e7a9264c41cb9462913c718838c2),(27,p 0x3e7b583dab3662925ca41c992628f34518828c2),(752,p 0x3e7b583dab3662925ca41c990628f34518828c2),(27,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(68,p 0x3e7b5835ab325a9254941c88e62891c318818c2),(30,p 0x1f3dac2e52924c941c88e62891c318818c2),(68,p 0x1f3dac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step12964 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,0,9,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12965 : Forces 16 158 13 [1,3,12,0,10,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12966 : Forces 16 158 13 [1,3,0,12,10,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine priced 10003 [(57,p 0xf9ec59b31492e5a0e54931441883c618830c2),(772,p 0xf9ec59b31492e520e4c8314398834518828c2),(114,p 0xf9ac5992d492e520e4c831439882c518828c2),(86,p 0xc630b96a49325071e398a24418820c2)] ?_
  decide +kernel

theorem step12967 : Forces 16 158 13 [1,3,0,0,10,12,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12968 : Forces 16 158 13 [1,3,0,0,10,0,6,12,8,0,9,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step12969 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,12,9,0,11,5,2] [] Required := by
  refine priced 10000 [(91,p 0xf9ec58f6287b1264b41cb9462913c718838c2),(727,p 0xf9ec58d62863125cb41c990628f34518828c2),(455,p 0x631821080e63091c318818c2)] ?_
  decide +kernel

theorem step12970 : Forces 16 158 13 [1,3,0,0,10,0,6,0,8,0,9,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7398 : Forces 16 158 12 [1,3,0,0,10,0,6,0,8,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step12964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12965⟩, step12966⟩, True.intro⟩, step12967⟩, True.intro⟩, step12968⟩, True.intro⟩, step12969⟩, True.intro⟩, step12970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3339 : Forces 16 158 11 [1,3,0,0,10,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step7391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7392⟩, step7393⟩, True.intro⟩, step7394⟩, True.intro⟩, step7395⟩, True.intro⟩, step7396⟩, True.intro⟩, step7397⟩, step7398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7399 : Forces 16 158 12 [1,3,0,0,0,10,6,0,8,0,9,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step12971 : Forces 16 158 13 [1,3,11,0,0,10,6,0,8,0,9,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step12972 : Forces 16 158 13 [1,3,11,12,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a49729071283111ca40c51852882942),(1,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step12973 : Forces 16 158 13 [1,3,11,0,12,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x1f7cf62cf9aa4972d0714830941478e41872083902),(156,p 0x1f7cf62cc98a497290712830941478c41852082902),(312,p 0x1f7cf62cc98a497290712830841478a41852082902),(157,p 0x7d9318b2e52924c841c2108),(625,p 0xe98c60a5284210)] ?_
  decide +kernel

theorem step12974 : Forces 16 158 13 [1,3,11,0,0,10,6,12,8,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12975 : Forces 16 158 13 [1,3,11,0,0,10,6,0,8,12,9,0,0,5,2] [] Required := by
  refine priced 10006 [(124,p 0x1f7cf62c7b143d89325a0e2d062a88e41872083902),(207,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(124,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(413,p 0x7df318b2a4a0e21061e58841842082102),(82,p 0x3ed98c59321071a48841842082102),(207,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step12976 : Forces 16 158 13 [1,3,11,0,0,10,6,0,8,0,9,12,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(592,p 0x1f3dac1ed59931492e520e25062278a41852082902),(269,p 0x1f3dac1cd5992d49264a0e21061e58841842082102),(107,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step12977 : Forces 16 158 13 [1,3,11,0,0,10,6,0,8,0,9,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step7400 : Forces 16 158 12 [1,3,11,0,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12972⟩, step12973⟩, True.intro⟩, True.intro⟩, step12974⟩, True.intro⟩, step12975⟩, True.intro⟩, step12976⟩, step12977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7401 : Forces 16 158 12 [1,3,0,11,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x3ef9ec59f3d49325a0e2d062641483c718838c2),(222,p 0x3ef9ec59931492e520e25062239482c518828c2),(223,p 0x3ef9ec59931492e520e25061e39482c518828c2),(444,p 0x3ee98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step7402 : Forces 16 158 12 [1,3,0,0,11,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x3ef9ec59f35492e5a0e290612828f3c718838c2),(371,p 0x3ef9ec59931492e520e250612828f2c518828c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step7403 : Forces 16 158 12 [1,3,0,0,0,10,6,11,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x3ef9ec59f354918a40c51c5a8c4d13c718838c2),(98,p 0xfbe731664b524529044d24418820c2),(392,p 0xfbe6b165cb524529044d24418820c2),(392,p 0xfbe63165cb52452903cb24418820c2),(99,p 0x1f64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step7404 : Forces 16 158 12 [1,3,0,0,0,10,6,0,8,11,9,0,0,5,2] [] Required := by
  refine priced 9999 [(267,p 0x3ef9ec58f6287b1264c41c5a0c4d13c718838c2),(266,p 0x3ef9ec58f62863125cb41c520c4cf34618830c2),(267,p 0xfbe631654941c420c3cb24418820c2),(400,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step7405 : Forces 16 158 12 [1,3,0,0,0,10,6,0,8,0,9,11,0,5,2] [] Required := by
  refine priced 82 [(2,p 0x3e7b583dab3e7a9264c41c5a0c4d13c718838c2),(3,p 0x3e7b583dab32629254a41c4a0c44f2c518828c2),(1,p 0x3e7b583dab32629254941c4a0c44d2c418820c2),(1,p 0x3e7b583dab325a9254941c4a0c3cd24418820c2),(1,p 0x3e7b5835ab325a924c941c4a0c3cb24418820c2)] ?_
  decide +kernel

theorem step7406 : Forces 16 158 12 [1,3,0,0,0,10,6,0,8,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step3340 : Forces 16 158 11 [1,3,0,0,0,10,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step7399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7400⟩, step7401⟩, step7402⟩, True.intro⟩, True.intro⟩, step7403⟩, True.intro⟩, step7404⟩, True.intro⟩, step7405⟩, step7406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3341 : Forces 16 158 11 [1,3,0,0,0,0,6,10,8,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(385,p 0x7df3d8b3262922d4816a3934cf2c518828c2),(128,p 0x7df3d8b3262922d4816a39344d2c518828c2),(384,p 0x7df3d8b325a922d4814a39344d2c518828c2),(257,p 0x3ef98c5972d4914a4113cb24418820c2),(128,p 0x7cc630b96a48f2c91c318818c2)] ?_
  decide +kernel

theorem step3342 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,10,9,0,0,5,2] [] Required := by
  refine priced 9999 [(325,p 0x7df3d8b1ec50f624c9883975513c718838c2),(325,p 0x7df3d8b1ac50c624b9683933cf2c518828c2),(163,p 0x7cc630990838f34b24418820c2),(407,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3343 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,0,9,10,0,5,2] [] Required := by
  refine priced 10001 [(90,p 0x7cf6b07b567cf524c9883974d13c718838c2),(72,p 0x7cf6b07b566cc524b9683954cf34518828c2),(542,p 0x7cf6b07b566cc524b94839344f34518828c2),(72,p 0x7cf6b07b566cc524b94839344f2c518828c2),(199,p 0x7cf6b07b5664b524a9283933cb24418820c2),(162,p 0x631818c6)] ?_
  decide +kernel

theorem step7407 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7408 : Forces 16 158 12 [1,3,11,0,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step12978 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step12979 : Forces 16 158 13 [1,3,12,11,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12980 : Forces 16 158 13 [1,3,0,11,12,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17850 : Forces 16 158 14 [1,3,0,11,0,12,6,0,8,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step17851 : Forces 16 158 14 [1,3,13,11,0,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17852 : Forces 16 158 14 [1,3,0,11,13,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step17853 : Forces 16 158 14 [1,3,0,11,0,12,6,13,8,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step20183 : Forces 16 158 15 [1,3,0,11,0,12,6,0,8,13,9,0,10,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step20184 : Forces 16 158 15 [1,3,14,11,0,12,6,0,8,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step20185 : Forces 16 158 15 [1,3,0,11,14,12,6,0,8,13,9,0,10,5,2] [] Required := by
  refine priced 10006 [(253,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(50,p 0x1f3d8b1ac50c624b96838a4184a0a34618830c2),(202,p 0x1f3d8b1ac50c624b948389418420a34618830c2),(354,p 0xf9ec58c628b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20186 : Forces 16 158 15 [1,3,0,11,0,12,6,14,8,13,9,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step20187 : Forces 16 158 15 [1,3,0,11,0,12,6,0,8,13,9,14,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step17854 : Forces 16 158 14 [1,3,0,11,0,12,6,0,8,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step20183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20184⟩, True.intro⟩, step20185⟩, True.intro⟩, True.intro⟩, step20186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17855 : Forces 16 158 14 [1,3,0,11,0,12,6,0,8,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step12981 : Forces 16 158 13 [1,3,0,11,0,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step17850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17851⟩, True.intro⟩, step17852⟩, True.intro⟩, True.intro⟩, step17853⟩, True.intro⟩, step17854⟩, True.intro⟩, step17855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12982 : Forces 16 158 13 [1,3,0,11,0,0,6,12,8,0,9,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(417,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step12983 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(252,p 0xf9ec58f6287b125cb41cba641483c718838c2),(377,p 0xf9ec58d62863125cb41c9a239482c518828c2),(63,p 0xf9ec58d62863125ca41c99e39482c518828c2),(377,p 0x3663164c941c79a294824418820c2)] ?_
  decide +kernel

theorem step12984 : Forces 16 158 13 [1,3,0,11,0,0,6,0,8,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7409 : Forces 16 158 12 [1,3,0,11,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12979⟩, True.intro⟩, step12980⟩, step12981⟩, True.intro⟩, step12982⟩, True.intro⟩, step12983⟩, True.intro⟩, step12984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12985 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step12986 : Forces 16 158 13 [1,3,12,0,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12987 : Forces 16 158 13 [1,3,0,12,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step17856 : Forces 16 158 14 [1,3,0,0,11,12,6,0,8,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step17857 : Forces 16 158 14 [1,3,13,0,11,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17858 : Forces 16 158 14 [1,3,0,13,11,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step17859 : Forces 16 158 14 [1,3,0,0,11,12,6,13,8,0,9,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step17860 : Forces 16 158 14 [1,3,0,0,11,12,6,0,8,13,9,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step17861 : Forces 16 158 14 [1,3,0,0,11,12,6,0,8,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step12988 : Forces 16 158 13 [1,3,0,0,11,12,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step17856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17857⟩, step17858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17859⟩, True.intro⟩, step17860⟩, True.intro⟩, step17861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12989 : Forces 16 158 13 [1,3,0,0,11,0,6,12,8,0,9,0,10,5,2] [] Required := by
  refine priced 10005 [(163,p 0xf9ec59f354916a40b51c992628f2c518828c2),(406,p 0xf9ec5992d4916a40b51c992628f2c518828c2),(244,p 0xf9ec5992d4916a40a51c990628f2c518828c2),(163,p 0xf9ec5992d4916a40a51c990628d2c518828c2),(203,p 0x63185ca52478c628b1c318818c2),(203,p 0x18c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step12990 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,12,9,0,10,5,2] [] Required := by
  refine priced 10004 [(164,p 0xf9ec58f62873125cb41ca9262913c718838c2),(164,p 0xf9ec58d62863125cb41c990628f34518828c2),(492,p 0xf9ec58d62863125cb41c990628f2c518828c2),(328,p 0x631821080e63091c318818c2),(163,p 0x21080e63091c318818c2)] ?_
  decide +kernel

theorem step12991 : Forces 16 158 13 [1,3,0,0,11,0,6,0,8,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7410 : Forces 16 158 12 [1,3,0,0,11,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step12985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12986⟩, step12987⟩, True.intro⟩, step12988⟩, True.intro⟩, step12989⟩, True.intro⟩, step12990⟩, True.intro⟩, step12991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7411 : Forces 16 158 12 [1,3,0,0,0,11,6,0,8,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7412 : Forces 16 158 12 [1,3,0,0,0,0,6,11,8,0,9,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step7413 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,11,9,0,10,5,2] [] Required := by
  refine priced 9999 [(311,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(345,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(173,p 0x6cc62c992838f34b24418820c2),(69,p 0xc630990838f2c91c318818c2),(328,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7414 : Forces 16 158 12 [1,3,0,0,0,0,6,0,8,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3344 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step7407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7408⟩, step7409⟩, step7410⟩, step7411⟩, True.intro⟩, step7412⟩, True.intro⟩, step7413⟩, True.intro⟩, step7414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1396 : Forces 16 158 10 [1,3,0,0,0,0,6,0,8,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step3336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3337⟩, step3338⟩, step3339⟩, step3340⟩, True.intro⟩, step3341⟩, True.intro⟩, step3342⟩, True.intro⟩, step3343⟩, step3344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1397 : Forces 16 158 10 [1,3,0,0,0,0,6,0,8,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(138,p 0xf9ed61f7cf524c98839554f3c718838c2),(563,p 0xf9ed61f64c524a94839344f2c518828c2),(424,p 0xf9ed61964b524a9283913cb24418820c2),(43,p 0xf9ed6195ca524990838f3c91c318818c2),(53,p 0x35ad2e529421081e294a1c318818c2),(10,p 0x1ad697294a1e294a1c318818c2)] ?_
  decide +kernel

theorem step3345 : Forces 16 158 11 [1,3,0,0,0,0,6,0,8,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524b9683954cf34618830c2),(4,p 0x7df6cc524b94839344f34518828c2),(4,p 0x7d95cb524a9283913cb24418820c2),(2,p 0x657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3346 : Forces 16 158 11 [1,3,10,0,0,0,6,0,8,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

end Pure16L158
