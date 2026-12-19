import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3111 : Forces 16 158 11 [1,3,0,0,0,6,0,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6924 : Forces 16 158 12 [1,3,10,0,0,6,0,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step6925 : Forces 16 158 12 [1,3,10,11,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 5002 [(278,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(833,p 0x1f64c62cb94a493447398314a)] ?_
  decide +kernel

theorem step6926 : Forces 16 158 12 [1,3,10,0,11,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x3ef9ec59f31492eb94730939478c41862083102),(185,p 0x3ef9ec59931492ea92730939478c41862083102),(185,p 0x1f318c14a5133c73982108),(185,p 0x7cc630529444739c2108),(185,p 0x3e6318294a2239ce)] ?_
  decide +kernel

theorem step12341 : Forces 16 158 13 [1,3,10,0,0,6,11,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step12342 : Forces 16 158 13 [1,3,10,12,0,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a49729071283111ca40c51852882942),(1,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step12343 : Forces 16 158 13 [1,3,10,0,12,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12344 : Forces 16 158 13 [1,3,10,0,0,6,11,12,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12345 : Forces 16 158 13 [1,3,10,0,0,6,11,0,9,12,8,0,0,5,2] [] Required := by
  refine priced 10006 [(124,p 0x1f7cf62c7b143d89325a0e2d062a88e41872083902),(207,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(124,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(413,p 0x7df318b2a4a0e21061e58841842082102),(82,p 0x3ed98c59321071a48841842082102),(207,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step12346 : Forces 16 158 13 [1,3,10,0,0,6,11,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(371,p 0x1f3dac1ed59b31492e520e29062678c41862083102),(123,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(371,p 0x1f3dac1ed59931492a4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step12347 : Forces 16 158 13 [1,3,10,0,0,6,11,0,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 12 14 17 ?_
  decide +kernel

theorem step6927 : Forces 16 158 12 [1,3,10,0,0,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12342⟩, step12343⟩, True.intro⟩, True.intro⟩, step12344⟩, True.intro⟩, step12345⟩, True.intro⟩, step12346⟩, step12347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12348 : Forces 16 158 13 [1,3,10,0,0,6,0,11,9,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12349 : Forces 16 158 13 [1,3,10,12,0,6,0,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12350 : Forces 16 158 13 [1,3,10,0,12,6,0,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(580,p 0x1f7cf62cf98a48b520b94730939478c41862083102),(145,p 0x1f7cf62cc98a48b520a92730939478c41862083102),(145,p 0x1f64c62c52944473982108),(434,p 0x1f318c14a50739c2108)] ?_
  decide +kernel

theorem step12351 : Forces 16 158 13 [1,3,10,0,0,6,12,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12352 : Forces 16 158 13 [1,3,10,0,0,6,0,11,9,12,8,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step12353 : Forces 16 158 13 [1,3,10,0,0,6,0,11,9,0,8,12,0,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step12354 : Forces 16 158 13 [1,3,10,0,0,6,0,11,9,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step6928 : Forces 16 158 12 [1,3,10,0,0,6,0,11,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12349⟩, step12350⟩, True.intro⟩, step12351⟩, True.intro⟩, True.intro⟩, step12352⟩, True.intro⟩, step12353⟩, step12354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6929 : Forces 16 158 12 [1,3,10,0,0,6,0,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 99 [(1,p 0x3ef9ec58f6287b126572ce62678e41862083102),(5,p 0x3ef9ec58f62863125d728e62678c41862083102),(3,p 0xfb663164d11ce61a48841842082102),(1,p 0x3ec98c5934473986922106),(3,p 0x3ec98c5933c73986922106),(1,p 0x39ce)] ?_
  decide +kernel

theorem step6930 : Forces 16 158 12 [1,3,10,0,0,6,0,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10005 [(251,p 0x3e7b583dab3e6a9265728e62678c41862083102),(364,p 0x3e7b583dab3662925d524e62278c41862083102),(335,p 0x3e7b583dab32629255324e61e68841842082102),(84,p 0x6b5a44739c294a),(419,p 0x2239ce),(251,p 0x39ce)] ?_
  decide +kernel

theorem step6931 : Forces 16 158 12 [1,3,10,0,0,6,0,0,9,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step3112 : Forces 16 158 11 [1,3,10,0,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6925⟩, step6926⟩, True.intro⟩, step6927⟩, step6928⟩, True.intro⟩, step6929⟩, True.intro⟩, step6930⟩, step6931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6932 : Forces 16 158 12 [1,3,0,10,0,6,0,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e626394834618830c2),(4,p 0x7df3d8b3662925d524e622394834518828c2),(4,p 0x7df318b2e5a9255320e61e294824418820c2),(2,p 0x7cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6933 : Forces 16 158 12 [1,3,11,10,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 5002 [(278,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(833,p 0x1f64c62cb94a493447398314a)] ?_
  decide +kernel

theorem step6934 : Forces 16 158 12 [1,3,0,10,11,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492eb94730939439c834618830c2),(4,p 0x3ef9ec59b31492ea92730839439c834518828c2),(4,p 0x1f7cc62cb96a4954c839839ca24418820c2),(2,p 0x3e6318294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step12355 : Forces 16 158 13 [1,3,0,10,0,6,11,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step12356 : Forces 16 158 13 [1,3,12,10,0,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a49729071283111ca40c51852882942),(1,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step12357 : Forces 16 158 13 [1,3,0,10,12,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(4,p 0xfbe7b166cc524b948389418420a34518828c2),(4,p 0x7df318b2e5a9254941c420c24418820c2),(2,p 0xf98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step12358 : Forces 16 158 13 [1,3,0,10,0,6,11,12,9,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7cf62cf9aa48c5205a8e2d462649483c718838c2),(2,p 0x7df358b2e5a9229481e314824418820c2),(1,p 0x7df318b2e5a9229481e294824418820c2)] ?_
  decide +kernel

theorem step12359 : Forces 16 158 13 [1,3,0,10,0,6,11,0,9,12,8,0,0,5,2] [] Required := by
  refine priced 9998 [(476,p 0x1f7cf62c7b143d89325a0e2d062641483c718838c2),(159,p 0xfbe6b16318a2e4a0e25061e314824418820c2),(159,p 0x1f6cc62c9908388418314a24418820c2),(158,p 0xfb263164c841c314a24418820c2)] ?_
  decide +kernel

theorem step12360 : Forces 16 158 13 [1,3,0,10,0,6,11,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1f3dac1ed59b31492e520e250622394834518828c2),(1,p 0x1f3dac1ed59931492e520e25061e314824418820c2)] ?_
  decide +kernel

theorem step12361 : Forces 16 158 13 [1,3,0,10,0,6,11,0,9,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 12 14 17 ?_
  decide +kernel

theorem step6935 : Forces 16 158 12 [1,3,0,10,0,6,11,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12356⟩, True.intro⟩, step12357⟩, True.intro⟩, True.intro⟩, step12358⟩, True.intro⟩, step12359⟩, True.intro⟩, step12360⟩, step12361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6936 : Forces 16 158 12 [1,3,0,10,0,6,0,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6937 : Forces 16 158 12 [1,3,0,10,0,6,0,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10000 [(526,p 0x3ef9ec58f62873126572ce62641483c618830c2),(527,p 0xfb663164d11ce61a294824418820c2)] ?_
  decide +kernel

theorem step6938 : Forces 16 158 12 [1,3,0,10,0,6,0,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0x3e7b583dab3662925d524e622394834518828c2),(270,p 0x3e7b5835ab32629255324e61a314824418820c2)] ?_
  decide +kernel

theorem step12362 : Forces 16 158 13 [1,3,0,10,0,6,0,0,9,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step12363 : Forces 16 158 13 [1,3,12,10,0,6,0,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12364 : Forces 16 158 13 [1,3,0,10,12,6,0,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step12365 : Forces 16 158 13 [1,3,0,10,0,6,12,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step17410 : Forces 16 158 14 [1,3,0,10,0,6,0,12,9,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17411 : Forces 16 158 14 [1,3,13,10,0,6,0,12,9,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17412 : Forces 16 158 14 [1,3,0,10,13,6,0,12,9,0,8,0,11,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cf98a48b520b94730939439c834618830c2),(106,p 0x7cf62cd98a48b520a92730839439c834618830c2),(107,p 0x7cf62cc96a48b520992730839439c834618830c2),(106,p 0x7cf62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step17413 : Forces 16 158 14 [1,3,0,10,0,6,13,12,9,0,8,0,11,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17414 : Forces 16 158 14 [1,3,0,10,0,6,0,12,9,13,8,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step17415 : Forces 16 158 14 [1,3,0,10,0,6,0,12,9,0,8,13,11,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step12366 : Forces 16 158 13 [1,3,0,10,0,6,0,12,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step17410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17411⟩, True.intro⟩, step17412⟩, True.intro⟩, step17413⟩, True.intro⟩, True.intro⟩, step17414⟩, True.intro⟩, step17415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12367 : Forces 16 158 13 [1,3,0,10,0,6,0,0,9,12,8,0,11,5,2] [] Required := by
  refine priced 9997 [(714,p 0xf9ec58f62863125d728e622394834618830c2),(238,p 0x3663164d120e61a294824418820c2),(477,p 0x2239ce)] ?_
  decide +kernel

theorem step12368 : Forces 16 158 13 [1,3,0,10,0,6,0,0,9,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6939 : Forces 16 158 12 [1,3,0,10,0,6,0,0,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step12362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12363⟩, True.intro⟩, step12364⟩, True.intro⟩, step12365⟩, step12366⟩, True.intro⟩, step12367⟩, True.intro⟩, step12368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3113 : Forces 16 158 11 [1,3,0,10,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6933⟩, True.intro⟩, step6934⟩, True.intro⟩, step6935⟩, step6936⟩, True.intro⟩, step6937⟩, True.intro⟩, step6938⟩, step6939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3114 : Forces 16 158 11 [1,3,0,0,10,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(530,p 0x7df3d8b3e62925d728e612728f34618830c2),(228,p 0x7df3d8b3662925d524e612728f34618830c2),(75,p 0xfb66316294a2688e73091c318818c2),(76,p 0xfb66316294a2678e73091c318818c2),(76,p 0xf98c60a52899e39cc1c318818c2),(76,p 0x3e6318294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step6940 : Forces 16 158 12 [1,3,0,0,0,6,10,0,9,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step12369 : Forces 16 158 13 [1,3,11,0,0,6,10,0,9,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step12370 : Forces 16 158 13 [1,3,11,12,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a49729071283111ca40c51852882942),(1,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step12371 : Forces 16 158 13 [1,3,11,0,12,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12372 : Forces 16 158 13 [1,3,11,0,0,6,10,12,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12373 : Forces 16 158 13 [1,3,11,0,0,6,10,0,9,12,8,0,0,5,2] [] Required := by
  refine priced 10006 [(124,p 0x1f7cf62c7b143d89325a0e2d062a88e41872083902),(207,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(124,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(413,p 0x7df318b2a4a0e21061e58841842082102),(82,p 0x3ed98c59321071a48841842082102),(207,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step12374 : Forces 16 158 13 [1,3,11,0,0,6,10,0,9,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(123,p 0x1f3dac1ed59f3d4932620e2d062688e41872083902),(371,p 0x1f3dac1ed59b31492e520e29062678c41862083102),(123,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102),(371,p 0x1f3dac1ed59931492a4a0e25061e68841842082102)] ?_
  decide +kernel

theorem step12375 : Forces 16 158 13 [1,3,11,0,0,6,10,0,9,0,8,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step6941 : Forces 16 158 12 [1,3,11,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12370⟩, step12371⟩, True.intro⟩, True.intro⟩, step12372⟩, True.intro⟩, step12373⟩, True.intro⟩, step12374⟩, step12375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6942 : Forces 16 158 12 [1,3,0,11,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(325,p 0x3ef9ec59f3949325a0e2d062641483c718838c2),(41,p 0x3ef9ec59b31492e520e290622394834618830c2),(81,p 0x3ef9ac5992d492a4a0e25061e314824418820c2),(447,p 0x3ef9ac5972d492a4a0e21061e314824418820c2),(122,p 0x3ef9ac5972d49264a0e21061e314824418820c2),(122,p 0x3ed98c5972d4926420e21061a294824418820c2)] ?_
  decide +kernel

theorem step6943 : Forces 16 158 12 [1,3,0,0,11,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3ef9ec59f31492e5a0e290612828f34618830c2),(371,p 0x3ef9ec59b31492e520e250612828f34618830c2),(370,p 0xfb663165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step6944 : Forces 16 158 12 [1,3,0,0,0,6,10,11,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x3ef9ec59f354918a40c51c5a8c4d13c718838c2),(98,p 0xfbe731664b524529044d24418820c2),(392,p 0xfbe6b165cb524529044d24418820c2),(392,p 0xfbe63165cb52452903cb24418820c2),(99,p 0x1f64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step6945 : Forces 16 158 12 [1,3,0,0,0,6,10,0,9,11,8,0,0,5,2] [] Required := by
  refine priced 10000 [(206,p 0x3ef9ec58f6287b1264c41c5a0c4d13c718838c2),(69,p 0x3ef9ec58f6287b1264c41c5a0c4cf3c718838c2),(206,p 0x3ef9ec58f6286b1264b41c5a0c4cf3c718838c2),(344,p 0xfbe631654941c420c3cb24418820c2),(240,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step6946 : Forces 16 158 12 [1,3,0,0,0,6,10,0,9,0,8,11,0,5,2] [] Required := by
  refine priced 101 [(1,p 0x3e7b583dab3e7a9264b41c5a0c4d13c718838c2),(1,p 0x3e7b583dab3e629264b41c5a0c4cf3c718838c2),(2,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(2,p 0x3e7b583dab3262925ca41c4a0c44f34518828c2),(4,p 0x3e7b583dab32629254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step6947 : Forces 16 158 12 [1,3,0,0,0,6,10,0,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step3115 : Forces 16 158 11 [1,3,0,0,0,6,10,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6941⟩, step6942⟩, step6943⟩, True.intro⟩, True.intro⟩, step6944⟩, True.intro⟩, step6945⟩, True.intro⟩, step6946⟩, step6947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6948 : Forces 16 158 12 [1,3,0,0,0,6,0,10,9,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12376 : Forces 16 158 13 [1,3,11,0,0,6,0,10,9,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f314916a41728e62678c41862083102),(4,p 0x3ef9ec59b314916a41524e62278c41852082902),(4,p 0x3ef98c5972d4914a41320e61e58841842082102),(2,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step12377 : Forces 16 158 13 [1,3,11,12,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(252,p 0x1f7cf62cc98a48c520a9473111ca40c51862883142),(336,p 0x1f7cf62cc98a48b520a92731118a40c51862883142),(168,p 0x3ef98c5972d4914a41320e61a3148),(505,p 0x3ef98c5972d4914a41320e61a2948),(168,p 0x3ed98c5972d4914a41320e61a2948)] ?_
  decide +kernel

theorem step12378 : Forces 16 158 13 [1,3,11,0,12,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(580,p 0x1f7cf62cf98a48b520b94730939478c41862083102),(145,p 0x1f7cf62cc98a48b520a92730939478c41862083102),(145,p 0x1f64c62c52944473982108),(434,p 0x1f318c14a50739c2108)] ?_
  decide +kernel

theorem step12379 : Forces 16 158 13 [1,3,11,0,0,6,12,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1f7cf62cd98a48c5205a8e29462678c41862083102),(757,p 0x7df318b2e5a9229481e58841842082102),(303,p 0xfb26316294a1a2108),(152,p 0x6318)] ?_
  decide +kernel

theorem step12380 : Forces 16 158 13 [1,3,11,0,0,6,0,10,9,12,8,0,0,5,2] [] Required := by
  refine priced 9999 [(516,p 0x1f7cf62c7b14358918c4172ce62678c41862083102),(129,p 0xfbe7b16318a18c49528e62268c41862083102),(258,p 0x3ec98c59120e61a58841842082102),(452,p 0x3e63181ce7162108)] ?_
  decide +kernel

theorem step12381 : Forces 16 158 13 [1,3,11,0,0,6,0,10,9,0,8,12,0,5,2] [] Required := by
  refine priced 10001 [(109,p 0x1f3dac1ed59f314918a41728e62678c41862083102),(108,p 0x1f3dac1ed59b314918a41728e62678c41862083102),(435,p 0x1f3dac1ed599314916a41524e62268c41852082902),(218,p 0x1f3dac1ed5992d4916a41324e62268a41842082102),(217,p 0x1f3dac1cd5992d4916a41324e61e68841842082102)] ?_
  decide +kernel

theorem step12382 : Forces 16 158 13 [1,3,11,0,0,6,0,10,9,0,8,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step6949 : Forces 16 158 12 [1,3,11,0,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step12376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12377⟩, step12378⟩, True.intro⟩, step12379⟩, True.intro⟩, True.intro⟩, step12380⟩, True.intro⟩, step12381⟩, step12382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6950 : Forces 16 158 12 [1,3,0,11,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(125,p 0x3ef9ec59f354918a4172ce626414834618830c2),(458,p 0x3ef9ec59b314916a41528e622394834618830c2),(167,p 0x3ef9cc5992d4916a41324e61e314824418820c2),(250,p 0x3ef9ac5972d4914a41324e61a314824418820c2),(83,p 0x3ed98c5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step6951 : Forces 16 158 12 [1,3,0,0,11,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(415,p 0x3ef9ec59f354918a41728e612728f34618830c2),(310,p 0x3ef9ec599314916a41524e612728f34618830c2),(35,p 0x3ef9ec5992d4914a41324e610728d24418820c2),(276,p 0xf98c60a52888e73091c318818c2),(87,p 0x3e6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step6952 : Forces 16 158 12 [1,3,0,0,0,6,11,10,9,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(294,p 0x3ef9ec59f354918a40c51c5a8c4d13c718838c2),(98,p 0xfbe731664b524529044d24418820c2),(392,p 0xfbe6b165cb524529044d24418820c2),(392,p 0xfbe63165cb52452903cb24418820c2),(99,p 0x1f64c62c5a943491c318818c2)] ?_
  decide +kernel

theorem step6953 : Forces 16 158 12 [1,3,0,0,0,6,0,10,9,11,8,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step6954 : Forces 16 158 12 [1,3,0,0,0,6,0,10,9,0,8,11,0,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step12383 : Forces 16 158 13 [1,3,0,0,0,6,0,10,9,0,8,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12384 : Forces 16 158 13 [1,3,12,0,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step17416 : Forces 16 158 14 [1,3,0,12,0,6,0,10,9,0,8,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17417 : Forces 16 158 14 [1,3,13,12,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17418 : Forces 16 158 14 [1,3,0,12,13,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step17419 : Forces 16 158 14 [1,3,0,12,0,6,13,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step17420 : Forces 16 158 14 [1,3,0,12,0,6,0,10,9,13,8,0,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0x7cf62c7b14358918c41728e626414834618830c2),(476,p 0xf98c59320e61a314824418820c2),(477,p 0x63183c7398314a1c318818c2)] ?_
  decide +kernel

theorem step17421 : Forces 16 158 14 [1,3,0,12,0,6,0,10,9,0,8,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12385 : Forces 16 158 13 [1,3,0,12,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step17416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17417⟩, True.intro⟩, step17418⟩, True.intro⟩, step17419⟩, True.intro⟩, True.intro⟩, step17420⟩, True.intro⟩, step17421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12386 : Forces 16 158 13 [1,3,0,0,12,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 12 15 18 ?_
  decide +kernel

theorem step12387 : Forces 16 158 13 [1,3,0,0,0,6,12,10,9,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12388 : Forces 16 158 13 [1,3,0,0,0,6,0,10,9,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0xf9ec58f6286b1231882e59cc4d134618830c2),(238,p 0x1f358b2641cc34d24418820c2),(238,p 0x1d318b2641cc34d24418820c2),(477,p 0xc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step12389 : Forces 16 158 13 [1,3,0,0,0,6,0,10,9,0,8,12,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step6955 : Forces 16 158 12 [1,3,0,0,0,6,0,10,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step12383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12384⟩, step12385⟩, step12386⟩, True.intro⟩, step12387⟩, True.intro⟩, True.intro⟩, step12388⟩, True.intro⟩, step12389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3116 : Forces 16 158 11 [1,3,0,0,0,6,0,10,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step6948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6949⟩, step6950⟩, step6951⟩, True.intro⟩, step6952⟩, True.intro⟩, True.intro⟩, step6953⟩, True.intro⟩, step6954⟩, step6955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3117 : Forces 16 158 11 [1,3,0,0,0,6,0,0,9,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(103,p 0x7df3d8b1ec50f624cae59cc4cf3c718838c2),(82,p 0x7df3d8b1ec50f624cae59cc4cf34618830c2),(369,p 0x7df3d8b1ec50c624bae51cc4cf34618830c2),(102,p 0x7df3d8b1ec50c624bae51cc44f34618830c2),(123,p 0x1f6cc62caa239cc34924418820c2),(349,p 0x7cc63099e39cc2c91c318818c2),(10,p 0x1f318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3118 : Forces 16 158 11 [1,3,0,0,0,6,0,0,9,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(144,p 0x7cf6b07b567cd524cae51cc4cf34618830c2),(638,p 0x7cf6b07b566cc524baa49cc44f34518828c2),(185,p 0x7cf6b07b5664c524aa649cc3cd24418820c2),(21,p 0x1f35ac14a513447398314a1c318818c2),(247,p 0x111ce70e18c4),(144,p 0x739c18c6)] ?_
  decide +kernel

theorem step6956 : Forces 16 158 12 [1,3,0,0,0,6,0,0,9,0,8,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6957 : Forces 16 158 12 [1,3,11,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step12390 : Forces 16 158 13 [1,3,0,11,0,6,0,0,9,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step12391 : Forces 16 158 13 [1,3,12,11,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12392 : Forces 16 158 13 [1,3,0,11,12,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(532,p 0xf9ec59f31492eb94730939439c834618830c2),(106,p 0xf9ec59b31492ea92730839439c834618830c2),(107,p 0xf9ec5992d492e992730839439c834618830c2),(106,p 0xf9ec5992d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step17422 : Forces 16 158 14 [1,3,0,11,0,6,12,0,9,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step17423 : Forces 16 158 14 [1,3,13,11,0,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17424 : Forces 16 158 14 [1,3,0,11,13,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step17425 : Forces 16 158 14 [1,3,0,11,0,6,12,13,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step19917 : Forces 16 158 15 [1,3,0,11,0,6,12,0,9,13,8,0,10,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step19918 : Forces 16 158 15 [1,3,14,11,0,6,12,0,9,13,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 15 17 ?_
  decide +kernel

theorem step19919 : Forces 16 158 15 [1,3,0,11,14,6,12,0,9,13,8,0,10,5,2] [] Required := by
  refine priced 10006 [(253,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(50,p 0x1f3d8b1ac50c624b96838a4184a0a34618830c2),(202,p 0x1f3d8b1ac50c624b948389418420a34618830c2),(354,p 0xf9ec58c628b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step19920 : Forces 16 158 15 [1,3,0,11,0,6,12,14,9,13,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62c7b14318926414834618830c2),(56,p 0x3e7b16318a2239482c518828c2),(848,p 0x1f358b1e314824418820c2),(113,p 0x294a1c318818c2)] ?_
  decide +kernel

theorem step19921 : Forces 16 158 15 [1,3,0,11,0,6,12,0,9,13,8,14,10,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step17426 : Forces 16 158 14 [1,3,0,11,0,6,12,0,9,13,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19918⟩, True.intro⟩, step19919⟩, True.intro⟩, True.intro⟩, step19920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17427 : Forces 16 158 14 [1,3,0,11,0,6,12,0,9,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step12393 : Forces 16 158 13 [1,3,0,11,0,6,12,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step17422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17423⟩, True.intro⟩, step17424⟩, True.intro⟩, True.intro⟩, step17425⟩, True.intro⟩, step17426⟩, True.intro⟩, step17427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17428 : Forces 16 158 14 [1,3,0,11,0,6,0,12,9,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17429 : Forces 16 158 14 [1,3,13,11,0,6,0,12,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17430 : Forces 16 158 14 [1,3,0,11,13,6,0,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cf98a48b520b94730939439c834618830c2),(106,p 0x7cf62cd98a48b520a92730839439c834618830c2),(107,p 0x7cf62cc96a48b520992730839439c834618830c2),(106,p 0x7cf62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step17431 : Forces 16 158 14 [1,3,0,11,0,6,13,12,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17432 : Forces 16 158 14 [1,3,0,11,0,6,0,12,9,13,8,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step17433 : Forces 16 158 14 [1,3,0,11,0,6,0,12,9,0,8,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step12394 : Forces 16 158 13 [1,3,0,11,0,6,0,12,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step17428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17429⟩, True.intro⟩, step17430⟩, True.intro⟩, step17431⟩, True.intro⟩, True.intro⟩, step17432⟩, True.intro⟩, step17433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12395 : Forces 16 158 13 [1,3,0,11,0,6,0,0,9,12,8,0,10,5,2] [] Required := by
  refine priced 10004 [(115,p 0xf9ec58f6286b125d72ce626414834618830c2),(230,p 0xf9ec58f6286b125d728e626394834618830c2),(115,p 0xf9ec58f6286b125d728e622394834618830c2),(230,p 0xf9ec58f62863125d728e622394834618830c2),(574,p 0x18c6133c7398294a1c318818c2)] ?_
  decide +kernel

theorem step12396 : Forces 16 158 13 [1,3,0,11,0,6,0,0,9,0,8,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925d728e626394834618830c2),(4,p 0x3662925d524e622394834518828c2),(4,p 0x2e5a9255320e61e294824418820c2),(2,p 0x529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step6958 : Forces 16 158 12 [1,3,0,11,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12391⟩, True.intro⟩, step12392⟩, True.intro⟩, step12393⟩, step12394⟩, True.intro⟩, step12395⟩, True.intro⟩, step12396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6959 : Forces 16 158 12 [1,3,0,0,11,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 12 15 17 ?_
  decide +kernel

theorem step6960 : Forces 16 158 12 [1,3,0,0,0,6,11,0,9,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step12397 : Forces 16 158 13 [1,3,0,0,0,6,0,11,9,0,8,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step12398 : Forces 16 158 13 [1,3,12,0,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step17434 : Forces 16 158 14 [1,3,0,12,0,6,0,11,9,0,8,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step17435 : Forces 16 158 14 [1,3,13,12,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17436 : Forces 16 158 14 [1,3,0,12,13,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(532,p 0x7cf62cf98a48b520b94730939439c834618830c2),(106,p 0x7cf62cd98a48b520a92730839439c834618830c2),(107,p 0x7cf62cc96a48b520992730839439c834618830c2),(106,p 0x7cf62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step17437 : Forces 16 158 14 [1,3,0,12,0,6,13,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step17438 : Forces 16 158 14 [1,3,0,12,0,6,0,11,9,13,8,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x7cf62c7b14358918c4172ce626414834618830c2),(3,p 0xe98c59120e61a314824418820c2)] ?_
  decide +kernel

theorem step17439 : Forces 16 158 14 [1,3,0,12,0,6,0,11,9,0,8,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step12399 : Forces 16 158 13 [1,3,0,12,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step17434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17435⟩, True.intro⟩, step17436⟩, True.intro⟩, step17437⟩, True.intro⟩, True.intro⟩, step17438⟩, True.intro⟩, step17439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12400 : Forces 16 158 13 [1,3,0,0,12,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(421,p 0xf9ec59f314916a41728e612728f34618830c2),(211,p 0xf9ec59b314916a41528e612728f34618830c2),(210,p 0xf9ec5992d4916a41324e610728d2c418820c2),(316,p 0x6318294a0e73891c318818c2)] ?_
  decide +kernel

theorem step12401 : Forces 16 158 13 [1,3,0,0,0,6,12,11,9,0,8,0,10,5,2] [] Required := by
  refine priced 9996 [(444,p 0xf9ec59f314916a40b51c528c4cf34618830c2),(667,p 0x3e6b165cb52452903cd24418820c2),(222,p 0xc63052943491c318818c2)] ?_
  decide +kernel

theorem step12402 : Forces 16 158 13 [1,3,0,0,0,6,0,11,9,12,8,0,10,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step12403 : Forces 16 158 13 [1,3,0,0,0,6,0,11,9,0,8,12,10,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step6961 : Forces 16 158 12 [1,3,0,0,0,6,0,11,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step12397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12398⟩, step12399⟩, step12400⟩, True.intro⟩, step12401⟩, True.intro⟩, True.intro⟩, step12402⟩, True.intro⟩, step12403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6962 : Forces 16 158 12 [1,3,0,0,0,6,0,0,9,11,8,0,10,5,2] [] Required := by
  refine priced 9999 [(136,p 0x1f3d8b1ec50f624cae51cc4cf34618830c2),(408,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(136,p 0x1f3d8b1ec50c624bae51cc44f34618830c2),(544,p 0xc63099e39cc2c91c318818c2),(69,p 0x318c2239ce2c91c318818c2),(136,p 0x739c2108)] ?_
  decide +kernel

theorem step6963 : Forces 16 158 12 [1,3,0,0,0,6,0,0,9,0,8,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3119 : Forces 16 158 11 [1,3,0,0,0,6,0,0,9,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step6956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6957⟩, step6958⟩, step6959⟩, True.intro⟩, step6960⟩, step6961⟩, True.intro⟩, step6962⟩, True.intro⟩, step6963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1335 : Forces 16 158 10 [1,3,0,0,0,6,0,0,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step3111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3112⟩, step3113⟩, step3114⟩, True.intro⟩, step3115⟩, step3116⟩, True.intro⟩, step3117⟩, True.intro⟩, step3118⟩, step3119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1336 : Forces 16 158 10 [1,3,0,0,0,6,0,0,0,9,8,0,0,5,2] [] Required := by
  refine priced 10000 [(127,p 0xfbe7b163d8a3ecae59cc4d13c718838c2),(28,p 0xfbe7b163d8a3acae59cc44f34618830c2),(534,p 0xfbe7b163d8a32bae51cc44f34618830c2),(28,p 0x7d9318b2e9a239cc34924418820c2),(42,p 0x1f318c2a8a239cc2c91c318818c2),(310,p 0x1f318c2a89e39cc2c91c318818c2),(42,p 0x7cc6309a278e73091c318818c2),(28,p 0x6b5a44739c2108)] ?_
  decide +kernel

theorem step1337 : Forces 16 158 10 [1,3,0,0,0,6,0,0,0,0,8,9,0,5,2] [] Required := by
  refine priced 9999 [(71,p 0xf9ed60f6acfb6cae51cc4cf34618830c2),(24,p 0xf9ed60f6acfb2cae51cc4cf34618830c2),(72,p 0xf9ed60f6acfb2bae51cc4cf34618830c2),(23,p 0xf9ed60f6acfb2bae51cc44f34618830c2),(572,p 0xf9ed60f6acdb2baa49cc44f34518828c2),(71,p 0xf9ed60f6accb2aa649cc44d24418820c2),(72,p 0xf9ed60f6accaeaa649cc44b24418820c2),(71,p 0xf9ed60f6accaeaa649cc3cb24418820c2),(95,p 0x2a9a278e73091c318818c2)] ?_
  decide +kernel

end Pure16L158
