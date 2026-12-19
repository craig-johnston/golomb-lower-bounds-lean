import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3921 : Forces 16 158 11 [1,3,9,0,0,0,0,0,6,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524baeaa678c41862083102),(4,p 0xfbe7b166cc524baa9a278c41852082902),(4,p 0xfbe63165cb524aa689e58841842082102),(2,p 0xf98c60a52889e6962108)] ?_
  decide +kernel

theorem step3922 : Forces 16 158 11 [1,3,9,10,0,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7df3d8b3e6a9265755320a40e51872883942),(28,p 0x7df3d8b3e62926575531ca40e51872883942),(15,p 0x7df3d8b3e62925d75531ca40e51872883942),(36,p 0x7df3d8b3e62925d75531ca40c51862883142),(12,p 0x7df3d8b3e62925d75511ca40c51862883142),(43,p 0x7df3d8b3662925d75511ca40c51862883142),(130,p 0x7df3d8b3662925d54d11ca40c51862883142),(24,p 0x7df3d8b3662925d54d118a40c51862883142),(131,p 0x7df3d8b3662925d54d118a40c51852882942),(185,p 0x7df358b325a9255344f14a40a51852882942),(130,p 0xfbe631664b524aa689e2948),(24,p 0xfb6631664b524aa689e2948),(131,p 0xfb663165cb524aa689e2948),(370,p 0x3ed98c59729492689e314a),(1103,p 0x366318294a2279a294a)] ?_
  decide +kernel

theorem step3923 : Forces 16 158 11 [1,3,9,0,10,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x7df3d8b3262925d54c831468c41852082902),(1,p 0x6b5a294a1e318c)] ?_
  decide +kernel

theorem step8525 : Forces 16 158 12 [1,3,9,0,0,10,0,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step8526 : Forces 16 158 12 [1,3,9,11,0,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x3ef9ec59931492ea92730f1ca40c51862883142),(667,p 0x7df318b2e5a9255320e61e2948),(667,p 0x7d9318b2e5a924d11ce61a2948)] ?_
  decide +kernel

theorem step8527 : Forces 16 158 12 [1,3,9,0,11,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x3ef9ec59b31492ea92730939478c41862083102),(263,p 0x3ef9ec59931492ea92730839468a41852082902),(790,p 0x1f64c62cb94a4933c73982108)] ?_
  decide +kernel

theorem step20653 : Forces 16 158 15 [1,3,9,0,0,10,11,0,6,0,8,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20654 : Forces 16 158 15 [1,3,9,14,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf62cc98a497290712830f1ca40c51862883142),(555,p 0x3ef98c5972d492a4a0e21061e2948),(556,p 0x7d9318b2e5a924c841c314a)] ?_
  decide +kernel

theorem step22797 : Forces 16 158 16 [1,3,9,0,14,10,11,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22798 : Forces 16 158 16 [1,3,9,15,14,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step22799 : Forces 16 158 16 [1,3,9,0,14,10,11,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step22800 : Forces 16 158 16 [1,3,9,0,14,10,11,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step22801 : Forces 16 158 16 [1,3,9,0,14,10,11,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0xf9ed60f6acf9ea4992d0714830941478e41872083902),(536,p 0xf9ed60f6acc98a497290712830841468a41852082902),(357,p 0x7cf6b07b5664c524b92838941868a41852082902),(59,p 0xf6b4b94a4894202108)] ?_
  decide +kernel

theorem step24580 : Forces 16 158 17 [1,3,9,0,14,10,11,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24581 : Forces 16 158 17 [1,3,9,16,14,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b96838a4184a0a),(4,p 0x3e7b166cc524b948389418420a),(4,p 0x1f318b2e5a9254941c420c),(2,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step24582 : Forces 16 158 17 [1,3,9,0,14,10,11,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24583 : Forces 16 158 17 [1,3,9,0,14,10,11,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step24584 : Forces 16 158 17 [1,3,9,0,14,10,11,0,6,0,8,16,15,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step22802 : Forces 16 158 16 [1,3,9,0,14,10,11,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step24580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24582⟩, True.intro⟩, step24583⟩, True.intro⟩, step24584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20655 : Forces 16 158 15 [1,3,9,0,14,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22799⟩, True.intro⟩, step22800⟩, True.intro⟩, step22801⟩, step22802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20656 : Forces 16 158 15 [1,3,9,0,0,10,11,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xfbe7b1664c5245a9029472268c41852082902),(834,p 0xfb263165ca5246922106)] ?_
  decide +kernel

theorem step20657 : Forces 16 158 15 [1,3,9,0,0,10,11,0,6,14,8,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(119,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(238,p 0x3ed98c59321071a48841842082102),(715,p 0xfb263164c841c6922106)] ?_
  decide +kernel

theorem step20658 : Forces 16 158 15 [1,3,9,0,0,10,11,0,6,0,8,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3dac1ed59931492e520e25061e68a41852082902)] ?_
  decide +kernel

theorem step20659 : Forces 16 158 15 [1,3,9,0,0,10,11,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step18555 : Forces 16 158 14 [1,3,9,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20654⟩, step20655⟩, True.intro⟩, True.intro⟩, step20656⟩, True.intro⟩, step20657⟩, True.intro⟩, step20658⟩, step20659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14192 : Forces 16 158 13 [1,3,9,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18555
  decide +kernel

theorem step8528 : Forces 16 158 12 [1,3,9,0,0,10,11,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step14192
  decide +kernel

theorem step8529 : Forces 16 158 12 [1,3,9,0,0,10,0,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(284,p 0x3ef9ec59b314918a41728e62678c41862083102),(567,p 0x3ef9ec599314916a41524e62268a41852082902),(142,p 0x3ed98c5972d4914a41320e61a58841842082102),(496,p 0x7cc63052941ce7162108)] ?_
  decide +kernel

theorem step8530 : Forces 16 158 12 [1,3,9,0,0,10,0,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 9998 [(118,p 0x3ef9ec58f6287b126572ce62678e41872083902),(166,p 0x3ef9ec58f62873126572ce62678c41862083102),(332,p 0x3ef9ec58f62863125d728e62678c41862083102),(71,p 0xfb263165511ce61a48841842082102),(237,p 0xfb263164cf1ce61a48841842082102),(71,p 0x3ec98c5933c73986922106),(261,p 0x3e63184cf1ce6162108)] ?_
  decide +kernel

theorem step8531 : Forces 16 158 12 [1,3,9,0,0,10,0,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 10000 [(142,p 0x3e7b583dab3e6a9265728e62678c41862083102),(427,p 0x3e7b583dab3662925d524e62278c41852082902),(237,p 0x3e7b583dab3262925d524e62268a41852082902),(189,p 0x3e7b583dab32629255324e61e68a41842082102),(48,p 0x6b5a44739c294a),(379,p 0x39ce)] ?_
  decide +kernel

theorem step8532 : Forces 16 158 12 [1,3,9,0,0,10,0,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step3924 : Forces 16 158 11 [1,3,9,0,0,10,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8526⟩, step8527⟩, True.intro⟩, step8528⟩, step8529⟩, True.intro⟩, step8530⟩, True.intro⟩, step8531⟩, step8532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8533 : Forces 16 158 12 [1,3,9,0,0,0,10,0,6,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step8534 : Forces 16 158 12 [1,3,9,11,0,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(715,p 0x7db318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step8535 : Forces 16 158 12 [1,3,9,0,11,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(161,p 0x3ef9ec59b31492e5a0e4c931478c41862083102),(162,p 0x3ef9ec59b31492e520e4c831478c41862083102),(645,p 0x3ef9ec59931492e520e4c831468a41852082902),(806,p 0x1ad68a528318c),(161,p 0x6b5a)] ?_
  decide +kernel

theorem step20660 : Forces 16 158 15 [1,3,9,0,0,11,10,0,6,0,8,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20661 : Forces 16 158 15 [1,3,9,14,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f6cc62cb96a49325071e2948)] ?_
  decide +kernel

theorem step22803 : Forces 16 158 16 [1,3,9,0,14,11,10,0,6,0,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22804 : Forces 16 158 16 [1,3,9,15,14,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22805 : Forces 16 158 16 [1,3,9,0,14,11,10,15,6,0,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step22806 : Forces 16 158 16 [1,3,9,0,14,11,10,0,6,15,8,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step22807 : Forces 16 158 16 [1,3,9,0,14,11,10,0,6,0,8,15,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0xf9ed60f6acf9ea4992d0714830941478e41872083902),(536,p 0xf9ed60f6acc98a497290712830841468a41852082902),(357,p 0x7cf6b07b5664c524b92838941868a41852082902),(59,p 0xf6b4b94a4894202108)] ?_
  decide +kernel

theorem step24585 : Forces 16 158 17 [1,3,9,0,14,11,10,0,6,0,8,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24586 : Forces 16 158 17 [1,3,9,16,14,11,10,0,6,0,8,0,15,5,2] [] Required := by
  refine collision 2 4 4 6 25 ?_
  decide +kernel

theorem step24587 : Forces 16 158 17 [1,3,9,0,14,11,10,16,6,0,8,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24588 : Forces 16 158 17 [1,3,9,0,14,11,10,0,6,16,8,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step24589 : Forces 16 158 17 [1,3,9,0,14,11,10,0,6,0,8,16,15,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a497290712830841468a41852082902),(555,p 0x64c524b92838941868a41852082902)] ?_
  decide +kernel

theorem step22808 : Forces 16 158 16 [1,3,9,0,14,11,10,0,6,0,8,0,15,5,2] [] Required := by
  refine splitGap ?_ step24585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24587⟩, True.intro⟩, step24588⟩, True.intro⟩, step24589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20662 : Forces 16 158 15 [1,3,9,0,14,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22805⟩, True.intro⟩, step22806⟩, True.intro⟩, step22807⟩, step22808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20663 : Forces 16 158 15 [1,3,9,0,0,11,10,14,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xfbe7b1664c5245a9029472268c41852082902),(834,p 0xfb263165ca5246922106)] ?_
  decide +kernel

theorem step20664 : Forces 16 158 15 [1,3,9,0,0,11,10,0,6,14,8,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f7cf62c7b143d89325a0e2d062678e41872083902),(119,p 0x1f7cf62c7b143589325a0e2d062678e41872083902),(238,p 0x3ed98c59321071a48841842082102),(715,p 0xfb263164c841c6922106)] ?_
  decide +kernel

theorem step20665 : Forces 16 158 15 [1,3,9,0,0,11,10,0,6,0,8,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3dac1ed59931492e520e25061e68a41852082902)] ?_
  decide +kernel

theorem step20666 : Forces 16 158 15 [1,3,9,0,0,11,10,0,6,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step18556 : Forces 16 158 14 [1,3,9,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20661⟩, step20662⟩, True.intro⟩, True.intro⟩, step20663⟩, True.intro⟩, step20664⟩, True.intro⟩, step20665⟩, step20666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14193 : Forces 16 158 13 [1,3,9,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18556
  decide +kernel

theorem step8536 : Forces 16 158 12 [1,3,9,0,0,11,10,0,6,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step14193
  decide +kernel

theorem step8537 : Forces 16 158 12 [1,3,9,0,0,0,10,11,6,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x3ef9cc599314916a40b51c9a268a41852082902),(645,p 0x1f7cc62cb96a48a52099e58a41842082102),(323,p 0xf98c60a5286962108),(645,p 0x318c1a294a)] ?_
  decide +kernel

theorem step8538 : Forces 16 158 12 [1,3,9,0,0,0,10,0,6,11,8,0,0,5,2] [] Required := by
  refine priced 10002 [(345,p 0x3ef9ec58f6287b1264b41cba678e41872083902),(431,p 0x3ef9ac58c62863125ca41c99e68a41852082902),(86,p 0xfb2631654941c79a2108),(517,p 0xf98c6084206962108)] ?_
  decide +kernel

theorem step8539 : Forces 16 158 12 [1,3,9,0,0,0,10,0,6,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b583dab3262925ca41c99e68a41852082902),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step8540 : Forces 16 158 12 [1,3,9,0,0,0,10,0,6,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3925 : Forces 16 158 11 [1,3,9,0,0,0,10,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step8533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8534⟩, step8535⟩, step8536⟩, True.intro⟩, step8537⟩, True.intro⟩, step8538⟩, True.intro⟩, step8539⟩, step8540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3926 : Forces 16 158 11 [1,3,9,0,0,0,0,10,6,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(235,p 0x7df3d8b3262922d482e9a268c41862083102),(471,p 0x7df3d8b3262922d482e9a268a41852082902),(235,p 0x7df3d8b3262922d482a9a268a41852082902),(79,p 0x7d9318b2e5a9229482679a58841842082102),(431,p 0x3e6318294a1e6962108),(78,p 0x79a294a),(79,p 0x1a294a)] ?_
  decide +kernel

theorem step3927 : Forces 16 158 11 [1,3,9,0,0,0,0,0,6,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(408,p 0x7df3d8b1ec50f624caeba678e41872083902),(204,p 0x7df3d8b18c50c624baa99e68a41852082902),(204,p 0x1f64c62cba679a58a41842082102),(204,p 0x7cc63099e6962108),(204,p 0x7cc63089e6962108),(205,p 0x1b318c2279a294a)] ?_
  decide +kernel

theorem step3928 : Forces 16 158 11 [1,3,9,0,0,0,0,0,6,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b07b5664c524baa99e68a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step3929 : Forces 16 158 11 [1,3,9,0,0,0,0,0,6,0,8,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c60a52889e6962108)] ?_
  decide +kernel

theorem step1550 : Forces 16 158 10 [1,3,9,0,0,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step3921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3922⟩, step3923⟩, step3924⟩, step3925⟩, step3926⟩, True.intro⟩, step3927⟩, True.intro⟩, step3928⟩, step3929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1551 : Forces 16 158 10 [1,3,0,9,0,0,0,0,6,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(69,p 0xfbe7b167cf524caeba649483c718838c2),(23,p 0xfbe7b167cd524baeaa6394834618830c2),(115,p 0xfbe7b166cc524baeaa6394834618830c2),(575,p 0xfbe7b1664c524baa99e39482c518828c2),(115,p 0xfbe7b1664b524baa99e39482c518828c2),(137,p 0xfb663165cb524aa679a294824418820c2),(46,p 0x3e63185cb5249a279a294824418820c2),(621,p 0xd6b4318c)] ?_
  decide +kernel

end Pure16L158
