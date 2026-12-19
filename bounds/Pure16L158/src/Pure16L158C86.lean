import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3426 : Forces 16 158 11 [1,3,9,0,0,0,6,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d95cb41caa678c41862083102),(4,p 0xfbe7b166d95ca41c9a278c41852082902),(4,p 0xfbe63165d754941c89e58841842082102),(2,p 0xf98c6154c84206962108)] ?_
  decide +kernel

theorem step3427 : Forces 16 158 11 [1,3,9,10,0,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x7df3d8b36cae520e4d11ca40c51852882942),(75,p 0x7df358b32baa520e4cf1ca40a51852882942),(149,p 0xfbe63165d754941c89e2948),(149,p 0xfb263165d74c841c7962948),(224,p 0xf98c61755121071e294a)] ?_
  decide +kernel

theorem step7591 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ecae5a0e54931478c41862083102),(4,p 0x7df3d8b36cae520e4c831478c41852082902),(4,p 0x7df318b2ebaa4a0e44731458841842082102),(2,p 0x1f318c2a99084063182108)] ?_
  decide +kernel

theorem step7592 : Forces 16 158 12 [1,3,9,11,10,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f6572d072a498a1cc40c61863083182),(4,p 0xfbe7b166d95ca41c99062873103186),(4,p 0x3ef98c5975d5250722398a),(2,p 0xf98c6154c8420318c)] ?_
  decide +kernel

theorem step7593 : Forces 16 158 12 [1,3,9,0,10,11,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(44,p 0x3ef9ec59f6572d0714830941488e41872083902),(305,p 0x3ef9ec59f6572d0714830941478c41862083102),(44,p 0x3ef9ec59b6572d0714830941478c41862083102),(393,p 0x3ef9ec59b657290712830841478c41852082902),(262,p 0x3e631855344841c2108),(131,p 0xf98c6154c84202108),(262,p 0x6cc630aa64210)] ?_
  decide +kernel

theorem step7594 : Forces 16 158 12 [1,3,9,0,10,0,6,11,0,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(139,p 0x3ef9ec59f64c4a05a4e54931488e41872083902),(833,p 0x3ef9ec5995cb4a0524e4c831468a41852082902),(139,p 0x1f318c2e4a523c63142108),(417,p 0x3663185494a4318c),(555,p 0x5294)] ?_
  decide +kernel

theorem step20226 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,0,8,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20227 : Forces 16 158 15 [1,3,9,14,10,0,6,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step20228 : Forces 16 158 15 [1,3,9,0,10,14,6,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x1f7cf62cf98a4972d0714830941478e41872083902),(371,p 0x1f7cf62cc98a497290712830841478c41852082902),(1481,p 0xd98c60a5284210)] ?_
  decide +kernel

theorem step20229 : Forces 16 158 15 [1,3,9,0,10,0,6,14,11,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(256,p 0x1f7cf62cc98a48b5205a8e4c931478c41852082902),(257,p 0x1f7cf62cc98a48b520528e4c831478a41852082902),(256,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(257,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(769,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22387 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,14,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22388 : Forces 16 158 16 [1,3,9,15,10,0,6,0,11,14,8,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step22389 : Forces 16 158 16 [1,3,9,0,10,15,6,0,11,14,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step22390 : Forces 16 158 16 [1,3,9,0,10,0,6,15,11,14,8,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x3ef9ec58d62863124c831478c41852082902),(217,p 0x3e63183c63142108)] ?_
  decide +kernel

theorem step22391 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,14,8,15,0,5,2] [] Required := by
  refine priced 10001 [(220,p 0xf9ed60f6ac7b5435a9325a0e54931478e41872083902),(549,p 0x7cf6b07b5635aa2e520e4c831478a41852082902),(110,p 0x7cf6b07b5635aa2a520e44831468a41852082902),(550,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step22392 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,14,8,0,15,5,2] [] Required := by
  refine collision 9 11 12 15 22 ?_
  decide +kernel

theorem step20230 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,14,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22388⟩, True.intro⟩, step22389⟩, True.intro⟩, step22390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22391⟩, step22392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20231 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,0,8,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1f3dac1ed59931492e520e4c831478a41852082902),(527,p 0x1f3dac1ed59931492a520e4c831468a41852082902),(526,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22393 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,0,8,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22394 : Forces 16 158 16 [1,3,9,15,10,0,6,0,11,0,8,0,14,5,2] [] Required := by
  refine priced 10004 [(233,p 0x7cf62cf98a4972d072a418a1cc40c61863083182),(232,p 0x1f3d8b3662925ca41c99062873103186),(233,p 0xf9ec59b2d492e520e4c73143988),(232,p 0xf98c5972d492a4a0e4473143188),(233,p 0xe98c5972d492a4a0e4473143188)] ?_
  decide +kernel

theorem step22395 : Forces 16 158 16 [1,3,9,0,10,15,6,0,11,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step22396 : Forces 16 158 16 [1,3,9,0,10,0,6,15,11,0,8,0,14,5,2] [] Required := by
  refine collision 6 8 12 15 21 ?_
  decide +kernel

theorem step24189 : Forces 16 158 17 [1,3,9,0,10,0,6,0,11,15,8,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24190 : Forces 16 158 17 [1,3,9,16,10,0,6,0,11,15,8,0,14,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step24191 : Forces 16 158 17 [1,3,9,0,10,16,6,0,11,15,8,0,14,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step24192 : Forces 16 158 17 [1,3,9,0,10,0,6,16,11,15,8,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step24193 : Forces 16 158 17 [1,3,9,0,10,0,6,0,11,15,8,16,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x2a520e44731458a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step22397 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,15,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step24189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24190⟩, True.intro⟩, step24191⟩, True.intro⟩, step24192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22398 : Forces 16 158 16 [1,3,9,0,10,0,6,0,11,0,8,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20232 : Forces 16 158 15 [1,3,9,0,10,0,6,0,11,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step22393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22394⟩, True.intro⟩, step22395⟩, True.intro⟩, step22396⟩, True.intro⟩, step22397⟩, True.intro⟩, step22398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18019 : Forces 16 158 14 [1,3,9,0,10,0,6,0,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20227⟩, True.intro⟩, step20228⟩, True.intro⟩, step20229⟩, True.intro⟩, step20230⟩, True.intro⟩, step20231⟩, step20232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13199 : Forces 16 158 13 [1,3,9,0,10,0,6,0,11,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18019
  decide +kernel

theorem step7595 : Forces 16 158 12 [1,3,9,0,10,0,6,0,11,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13199
  decide +kernel

theorem step7596 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,11,8,0,0,5,2] [] Required := by
  refine priced 9997 [(208,p 0x3ef9ec58f628cae5a0e4c831478c41862083102),(625,p 0x3ef9ec58d628cae5a0e4c831478c41852082902),(417,p 0x7cc630aa2420e3c63142108)] ?_
  decide +kernel

theorem step7597 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,0,8,11,0,5,2] [] Required := by
  refine priced 10001 [(893,p 0x3e7b583dab36cae520e4c831478c41852082902),(178,p 0x1f35ac2eaa6420e3c73142108),(179,p 0x1ad6954c8420398c),(179,p 0xd6b4aa64210),(178,p 0xaa64210)] ?_
  decide +kernel

theorem step7598 : Forces 16 158 12 [1,3,9,0,10,0,6,0,0,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a99084063182108)] ?_
  decide +kernel

theorem step3428 : Forces 16 158 11 [1,3,9,0,10,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step7591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7592⟩, True.intro⟩, step7593⟩, True.intro⟩, step7594⟩, step7595⟩, step7596⟩, True.intro⟩, step7597⟩, step7598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3429 : Forces 16 158 11 [1,3,9,0,0,10,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185532108162108)] ?_
  decide +kernel

theorem step3430 : Forces 16 158 11 [1,3,9,0,0,0,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x7df3d8b32b96940a49c9a268a41852082902),(1,p 0x3663185494a47962108)] ?_
  decide +kernel

theorem step7599 : Forces 16 158 12 [1,3,9,0,0,0,6,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step7600 : Forces 16 158 12 [1,3,9,11,0,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(690,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(344,p 0x7df318b2e5a9254941c89e2948),(345,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step20233 : Forces 16 158 15 [1,3,9,0,11,0,6,0,10,0,8,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20234 : Forces 16 158 15 [1,3,9,14,11,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x1f7cf62cf98a4972d072a418a1cc40c61863083182),(232,p 0x7df3d8b3662925ca41c99062873103186),(233,p 0x3ef9ec59b2d492e520e4c73143988),(232,p 0x3ef98c5972d492a4a0e4473143188),(233,p 0x3ee98c5972d492a4a0e4473143188)] ?_
  decide +kernel

theorem step22399 : Forces 16 158 16 [1,3,9,0,11,14,6,0,10,0,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22400 : Forces 16 158 16 [1,3,9,15,11,14,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22401 : Forces 16 158 16 [1,3,9,0,11,14,6,15,10,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step22402 : Forces 16 158 16 [1,3,9,0,11,14,6,0,10,15,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step22403 : Forces 16 158 16 [1,3,9,0,11,14,6,0,10,0,8,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xf9ed60f6acc98a497290712830841478a41852082902),(1,p 0xd6b45294)] ?_
  decide +kernel

theorem step22404 : Forces 16 158 16 [1,3,9,0,11,14,6,0,10,0,8,0,15,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step20235 : Forces 16 158 15 [1,3,9,0,11,14,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22401⟩, True.intro⟩, step22402⟩, True.intro⟩, step22403⟩, step22404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20236 : Forces 16 158 15 [1,3,9,0,11,0,6,14,10,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(256,p 0x1f7cf62cc98a48b5205a8e4c931478c41852082902),(257,p 0x1f7cf62cc98a48b520528e4c831478a41852082902),(256,p 0x1f7cf62cc98a48b520528e4c831468a41852082902),(257,p 0x1f7cf62cc96a48b520528e4c831468a41852082902),(769,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22405 : Forces 16 158 16 [1,3,9,0,11,0,6,0,10,14,8,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22406 : Forces 16 158 16 [1,3,9,15,11,0,6,0,10,14,8,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step22407 : Forces 16 158 16 [1,3,9,0,11,15,6,0,10,14,8,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step22408 : Forces 16 158 16 [1,3,9,0,11,0,6,15,10,14,8,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x3ef9ec58d62863124c831478c41852082902),(217,p 0x3e63183c63142108)] ?_
  decide +kernel

theorem step22409 : Forces 16 158 16 [1,3,9,0,11,0,6,0,10,14,8,15,0,5,2] [] Required := by
  refine priced 10001 [(220,p 0xf9ed60f6ac7b5435a9325a0e54931478e41872083902),(549,p 0x7cf6b07b5635aa2e520e4c831478a41852082902),(110,p 0x7cf6b07b5635aa2a520e44831468a41852082902),(550,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step22410 : Forces 16 158 16 [1,3,9,0,11,0,6,0,10,14,8,0,15,5,2] [] Required := by
  refine collision 9 11 12 15 22 ?_
  decide +kernel

theorem step20237 : Forces 16 158 15 [1,3,9,0,11,0,6,0,10,14,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step22405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22406⟩, True.intro⟩, step22407⟩, True.intro⟩, step22408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22409⟩, step22410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20238 : Forces 16 158 15 [1,3,9,0,11,0,6,0,10,0,8,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1f3dac1ed59931492e520e4c831478a41852082902),(527,p 0x1f3dac1ed59931492a520e4c831468a41852082902),(526,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22411 : Forces 16 158 16 [1,3,9,0,11,0,6,0,10,0,8,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22412 : Forces 16 158 16 [1,3,9,15,11,0,6,0,10,0,8,0,14,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9aa4992d072a498a20c40e61873083982),(28,p 0x7cf62cf98a4992d072a498a1cc40e61873083982),(15,p 0x7cf62cf98a4972d072a498a1cc40e61873083982),(36,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(12,p 0x7cf62cf98a4972d072a418a1cc40c61863083182),(43,p 0x7cf62cd98a4972d072a418a1cc40c61863083182),(130,p 0x7cf62cd98a497290726418a1cc40c61863083182),(24,p 0x7cf62cd98a497290726418a18c40c61863083182),(131,p 0x1f3d8b3662925ca41c99062863103186),(185,p 0x7cd62cc96a495250722398a),(130,p 0x7cc62cc96a495250722398a),(24,p 0x6cc62cc96a495250722398a),(131,p 0x6cc62cb96a495250722398a),(370,p 0x6cc62cb94a49321071e318a),(1103,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step22413 : Forces 16 158 16 [1,3,9,0,11,15,6,0,10,0,8,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step22414 : Forces 16 158 16 [1,3,9,0,11,0,6,15,10,0,8,0,14,5,2] [] Required := by
  refine collision 6 8 12 15 21 ?_
  decide +kernel

theorem step24194 : Forces 16 158 17 [1,3,9,0,11,0,6,0,10,15,8,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24195 : Forces 16 158 17 [1,3,9,16,11,0,6,0,10,15,8,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step24196 : Forces 16 158 17 [1,3,9,0,11,16,6,0,10,15,8,0,14,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24197 : Forces 16 158 17 [1,3,9,0,11,0,6,16,10,15,8,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step24198 : Forces 16 158 17 [1,3,9,0,11,0,6,0,10,15,8,16,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x2a520e44731458a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step22415 : Forces 16 158 16 [1,3,9,0,11,0,6,0,10,15,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step24194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24195⟩, True.intro⟩, step24196⟩, True.intro⟩, step24197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22416 : Forces 16 158 16 [1,3,9,0,11,0,6,0,10,0,8,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20239 : Forces 16 158 15 [1,3,9,0,11,0,6,0,10,0,8,0,14,5,2] [] Required := by
  refine splitGap ?_ step22411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22412⟩, True.intro⟩, step22413⟩, True.intro⟩, step22414⟩, True.intro⟩, step22415⟩, True.intro⟩, step22416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18020 : Forces 16 158 14 [1,3,9,0,11,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20234⟩, True.intro⟩, step20235⟩, True.intro⟩, step20236⟩, True.intro⟩, step20237⟩, True.intro⟩, step20238⟩, step20239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13200 : Forces 16 158 13 [1,3,9,0,11,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18020
  decide +kernel

theorem step7601 : Forces 16 158 12 [1,3,9,0,11,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13200
  decide +kernel

theorem step20240 : Forces 16 158 15 [1,3,9,0,0,11,6,0,10,0,8,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20241 : Forces 16 158 15 [1,3,9,14,0,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f6cc62cb96a49325071e2948)] ?_
  decide +kernel

theorem step20242 : Forces 16 158 15 [1,3,9,0,14,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x1f7cf62cf98a4972d0714830941478e41872083902),(371,p 0x1f7cf62cc98a497290712830841478c41852082902),(1481,p 0xd98c60a5284210)] ?_
  decide +kernel

theorem step20243 : Forces 16 158 15 [1,3,9,0,0,11,6,14,10,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step20244 : Forces 16 158 15 [1,3,9,0,0,11,6,0,10,14,8,0,0,5,2] [] Required := by
  refine priced 10003 [(488,p 0x1f7cf62c7b143989325a0e2d062678e41872083902),(244,p 0x7db318b264a0e21061e58841842082102),(244,p 0xfb2631644841c5922106),(487,p 0x3ec98c5912107162108)] ?_
  decide +kernel

theorem step20245 : Forces 16 158 15 [1,3,9,0,0,11,6,0,10,0,8,14,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1f3dac1ed59f3549325a0e2d062678e41872083902),(435,p 0x1f3dac1ed59931492e520e25062278a41852082902),(435,p 0x1f3dac1ad5992d49264a0e21061e58841842082102),(217,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step20246 : Forces 16 158 15 [1,3,9,0,0,11,6,0,10,0,8,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step18021 : Forces 16 158 14 [1,3,9,0,0,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step20240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20241⟩, step20242⟩, True.intro⟩, True.intro⟩, step20243⟩, True.intro⟩, step20244⟩, True.intro⟩, step20245⟩, step20246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13201 : Forces 16 158 13 [1,3,9,0,0,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step18021
  decide +kernel

theorem step7602 : Forces 16 158 12 [1,3,9,0,0,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step13201
  decide +kernel

theorem step7603 : Forces 16 158 12 [1,3,9,0,0,0,6,11,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(377,p 0x3ef9ec59b314916a40b51caa678c41852082902),(378,p 0x3ef9ec599314916a40a51c9a278a41852082902),(377,p 0x1f7cc62cb96a48a52089e58841842082102),(189,p 0xf98c60a5286962108)] ?_
  decide +kernel

theorem step7604 : Forces 16 158 12 [1,3,9,0,0,0,6,0,10,11,8,0,0,5,2] [] Required := by
  refine priced 10004 [(213,p 0x3ef9ec58f6287b1264b41cba678e41872083902),(425,p 0x3ef9ec58d62863125cb41c9a278c41852082902),(107,p 0x3ef9ec58c62863125ca41c99e68a41852082902),(106,p 0xfb263164c841c79a58841842082102),(426,p 0x3e631844841c7962108),(106,p 0x294a)] ?_
  decide +kernel

theorem step7605 : Forces 16 158 12 [1,3,9,0,0,0,6,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 9998 [(72,p 0x3e7b583dab3e7a9264c41cba678e41872083902),(397,p 0x3e7b583dab3662925ca41c9a278c41852082902),(397,p 0x3e7b583dab3262925ca41c9a268a41852082902),(181,p 0x3e7b5835ab325a924c941c89e58841842082102),(108,p 0x6b5a294a1a294a),(542,p 0x318c)] ?_
  decide +kernel

theorem step7606 : Forces 16 158 12 [1,3,9,0,0,0,6,0,10,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3431 : Forces 16 158 11 [1,3,9,0,0,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step7599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7600⟩, step7601⟩, step7602⟩, True.intro⟩, step7603⟩, True.intro⟩, step7604⟩, True.intro⟩, step7605⟩, step7606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3432 : Forces 16 158 11 [1,3,9,0,0,0,6,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(263,p 0x7df3d8b1ec5195cb41caa278e41862083102),(526,p 0x7df3d8b1ac5195cb41c9a278c41852082902),(264,p 0x3ec98c59544841c7962108),(263,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step3433 : Forces 16 158 11 [1,3,9,0,0,0,6,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 10004 [(30,p 0x7cf6b07b567d95cb41c9a678c41852082902),(763,p 0x7cf6b07b566d95ca41c9a278c41852082902),(30,p 0x7cf6b07b566d95ca41c9a268a41852082902),(31,p 0x7cf6b07b566595ca41c9a268a41852082902),(183,p 0x7cf6b06b566574c941c89e48841842082102),(152,p 0x1ad6954d121071e294a),(335,p 0x5494a4318c)] ?_
  decide +kernel

theorem step3434 : Forces 16 158 11 [1,3,9,0,0,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6154c84206962108)] ?_
  decide +kernel

theorem step1410 : Forces 16 158 10 [1,3,9,0,0,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step3426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step3427⟩, step3428⟩, step3429⟩, True.intro⟩, step3430⟩, step3431⟩, step3432⟩, True.intro⟩, step3433⟩, step3434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3435 : Forces 16 158 11 [1,3,0,9,0,0,6,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d95cb41caa6394834618830c2),(4,p 0xfbe7b166d95ca41c9a2394834518828c2),(4,p 0xfbe63165d754941c89e294824418820c2),(2,p 0x3e631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step3436 : Forces 16 158 11 [1,3,10,9,0,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(746,p 0x7df3d8b36cae520e4d11ca40c51852882942),(75,p 0x7df358b32baa520e4cf1ca40a51852882942),(149,p 0xfbe63165d754941c89e2948),(149,p 0xfb263165d74c841c7962948),(224,p 0xf98c61755121071e294a)] ?_
  decide +kernel

theorem step3437 : Forces 16 158 11 [1,3,0,9,10,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(10,p 0x7df3d8b3ecae5a0e54931441883c718838c2),(138,p 0x7df3d8b3ecae5a0e549314398834618830c2),(10,p 0x7df3d8b36cae5a0e549314398834618830c2),(700,p 0x7df3d8b36cae520e4c8314398834518828c2),(10,p 0x7df398b32bae520e4c8314398834518828c2),(79,p 0x7d9318b2ebae520e44731431882c518828c2),(29,p 0x1f318c2ebaa520e44731431882c518828c2)] ?_
  decide +kernel

theorem step7607 : Forces 16 158 12 [1,3,0,9,0,10,6,0,0,0,8,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ecae5a0e290626394834618830c2),(4,p 0x7df3d8b36cae520e250622394834518828c2),(4,p 0x7df318b2ebaa4a0e21061e294824418820c2),(2,p 0xf98c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step7608 : Forces 16 158 12 [1,3,11,9,0,10,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3ef9ec59b65729071283111ca40c51852882942),(1,p 0xfb263165d54c841c314a)] ?_
  decide +kernel

theorem step7609 : Forces 16 158 12 [1,3,0,9,11,10,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cfb2b96838a4184a0a34618830c2),(4,p 0x1f7cf62cdb2b948389418420a34518828c2),(4,p 0xfbe63165d754941c420c24418820c2),(2,p 0x7cc630aa642101c318818c2)] ?_
  decide +kernel

theorem step7610 : Forces 16 158 12 [1,3,0,9,0,10,6,11,0,0,8,0,0,5,2] [] Required := by
  refine priced 9999 [(200,p 0x3ef9ec59f64c4a05a4e2d262641483c718838c2),(200,p 0x3ef9ec59f64b4a05a4e29262241483c618830c2),(600,p 0x3ef9ac5995ca4a04a4e25261e314824418820c2),(133,p 0xfb663165d525281a294824418820c2)] ?_
  decide +kernel

theorem step13202 : Forces 16 158 13 [1,3,0,9,0,10,6,0,11,0,8,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13203 : Forces 16 158 13 [1,3,12,9,0,10,6,0,11,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step13204 : Forces 16 158 13 [1,3,0,9,12,10,6,0,11,0,8,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(4,p 0xfbe7b166cc524b948389418420a34518828c2),(4,p 0x7df318b2e5a9254941c420c24418820c2),(2,p 0xf98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step13205 : Forces 16 158 13 [1,3,0,9,0,10,6,12,11,0,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7cf62cf9aa48c5205a8e2d462649483c718838c2),(2,p 0x7df358b2e5a9229481e314824418820c2),(1,p 0x7df318b2e5a9229481e294824418820c2)] ?_
  decide +kernel

theorem step13206 : Forces 16 158 13 [1,3,0,9,0,10,6,0,11,12,8,0,0,5,2] [] Required := by
  refine priced 9998 [(476,p 0x1f7cf62c7b143d89325a0e2d062641483c718838c2),(159,p 0xfbe6b16318a2e4a0e25061e314824418820c2),(159,p 0x1f6cc62c9908388418314a24418820c2),(158,p 0xfb263164c841c314a24418820c2)] ?_
  decide +kernel

theorem step13207 : Forces 16 158 13 [1,3,0,9,0,10,6,0,11,0,8,12,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x1f3dac1ed59b31492e520e250622394834518828c2),(1,p 0x1f3dac1ed59931492e520e25061e314824418820c2)] ?_
  decide +kernel

theorem step18022 : Forces 16 158 14 [1,3,0,9,0,10,6,0,11,0,8,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18023 : Forces 16 158 14 [1,3,13,9,0,10,6,0,11,0,8,0,12,5,2] [] Required := by
  refine collision 0 3 12 14 17 ?_
  decide +kernel

theorem step18024 : Forces 16 158 14 [1,3,0,9,13,10,6,0,11,0,8,0,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18025 : Forces 16 158 14 [1,3,0,9,0,10,6,13,11,0,8,0,12,5,2] [] Required := by
  refine collision 6 8 12 15 19 ?_
  decide +kernel

theorem step18026 : Forces 16 158 14 [1,3,0,9,0,10,6,0,11,13,8,0,12,5,2] [] Required := by
  refine priced 51 [(2,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(1,p 0x7cf62c6b1431892e520e25061e39482c518828c2),(2,p 0x1b318b264a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step18027 : Forces 16 158 14 [1,3,0,9,0,10,6,0,11,0,8,13,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step13208 : Forces 16 158 13 [1,3,0,9,0,10,6,0,11,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step18022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18023⟩, True.intro⟩, step18024⟩, True.intro⟩, True.intro⟩, step18025⟩, True.intro⟩, step18026⟩, True.intro⟩, step18027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7611 : Forces 16 158 12 [1,3,0,9,0,10,6,0,11,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step13202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13203⟩, True.intro⟩, step13204⟩, True.intro⟩, True.intro⟩, step13205⟩, True.intro⟩, step13206⟩, True.intro⟩, step13207⟩, step13208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7612 : Forces 16 158 12 [1,3,0,9,0,10,6,0,0,11,8,0,0,5,2] [] Required := by
  refine priced 10004 [(293,p 0x3ef9ec58f628db25a0e2d062641483c718838c2),(90,p 0x3ef9ec58f628dae5a0e2d062241483c718838c2),(293,p 0x3ef9ec58f628cae5a0e29062239482c518828c2),(270,p 0x3ec98c59544841c294a24418820c2)] ?_
  decide +kernel

theorem step7613 : Forces 16 158 12 [1,3,0,9,0,10,6,0,0,0,8,11,0,5,2] [] Required := by
  refine priced 10006 [(71,p 0x3e7b583dab3efb2620e2d062239483c718838c2),(714,p 0x3e7b583dab36cae520e250622394834518828c2),(53,p 0x3e7b5835ab32baa4a0e21061e294824418820c2),(167,p 0x1f3dac2ebaa4a0e21061e294824418820c2),(53,p 0x1f3dac2eba6420e210616294824418820c2),(27,p 0x3e6b585d544841c294a24418820c2)] ?_
  decide +kernel

theorem step7614 : Forces 16 158 12 [1,3,0,9,0,10,6,0,0,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 12 14 16 ?_
  decide +kernel

theorem step3438 : Forces 16 158 11 [1,3,0,9,0,10,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step7607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7608⟩, True.intro⟩, step7609⟩, True.intro⟩, True.intro⟩, step7610⟩, step7611⟩, step7612⟩, True.intro⟩, step7613⟩, step7614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3439 : Forces 16 158 11 [1,3,0,9,0,0,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x7df3d8b3ec96940b49caa2414834518828c2),(192,p 0x7df3d8b36c96940a49c9a2394834518828c2),(192,p 0x7df3d8b32b96940a49c9a2394834518828c2),(385,p 0x7db318b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step3440 : Forces 16 158 11 [1,3,0,9,0,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x7df3d8b3e7a9264b41cba641483c718838c2),(75,p 0x7df3d8b3662925cb41c99e39482c518828c2),(682,p 0x7df3d8b325a925ca41c99e39482c518828c2),(76,p 0x7db318b2e5a924c941c89a294824418820c2),(76,p 0x7db318b2e5a924c941c79a294824418820c2),(227,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step3441 : Forces 16 158 11 [1,3,0,9,0,0,6,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 9998 [(182,p 0x7df3d8b1ec51b5cb41caa641483c718838c2),(36,p 0x7df3d8b1ec5195cb41caa2414834618830c2),(509,p 0x7df3d8b1ec5195cb41caa2394834518828c2),(37,p 0x3ed98c5974c841c79a294824418820c2),(254,p 0xf98c6154c841c796294824418820c2)] ?_
  decide +kernel

theorem step3442 : Forces 16 158 11 [1,3,0,9,0,0,6,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x7cf6b07b566d95ca41c9a2394834518828c2),(385,p 0x3e7b585d754941c89e294824418820c2)] ?_
  decide +kernel

theorem step7615 : Forces 16 158 12 [1,3,0,9,0,0,6,0,0,0,8,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d95cb41caa6394834618830c2),(4,p 0x3e7b166d95ca41c9a2394834518828c2),(4,p 0x3e63165d754941c89e294824418820c2),(2,p 0x631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step7616 : Forces 16 158 12 [1,3,11,9,0,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7617 : Forces 16 158 12 [1,3,0,9,11,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine priced 10004 [(24,p 0x1f3d8b36cae5a0e54931441883c718838c2),(95,p 0x1f3d8b36cae5a0e4c8314398834518828c2),(717,p 0x1f3d8b36cae520e4c8314398834518828c2),(24,p 0x1f3d8b32bae520e4c8314398834518828c2),(96,p 0x1f318b2ebae520e4c8314398834518828c2),(36,p 0x1b318b2ebaa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step7618 : Forces 16 158 12 [1,3,0,9,0,11,6,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7619 : Forces 16 158 12 [1,3,0,9,0,0,6,11,0,0,8,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step7620 : Forces 16 158 12 [1,3,0,9,0,0,6,0,11,0,8,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step7621 : Forces 16 158 12 [1,3,0,9,0,0,6,0,0,11,8,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x1f3d8b1ec51b5cb41cba641483c718838c2),(3,p 0x1f3d8b1ec5195cb41caa2394834618830c2),(3,p 0x1f3d8b1ac5195cb41c9a239482c518828c2),(1,p 0x1f3d8b1ac5175ca41c99e39482c518828c2),(3,p 0x631855121071e294a24318818c2)] ?_
  decide +kernel

theorem step7622 : Forces 16 158 12 [1,3,0,9,0,0,6,0,0,0,8,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7d95cb41caa6394834618830c2),(4,p 0x6d95ca41c9a2394834518828c2),(4,p 0x5d754941c89e294824418820c2),(2,p 0x55321081a294a1c318818c2)] ?_
  decide +kernel

theorem step3443 : Forces 16 158 11 [1,3,0,9,0,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step7615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7616⟩, True.intro⟩, step7617⟩, step7618⟩, True.intro⟩, step7619⟩, step7620⟩, step7621⟩, True.intro⟩, step7622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1411 : Forces 16 158 10 [1,3,0,9,0,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step3435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3436⟩, True.intro⟩, step3437⟩, step3438⟩, True.intro⟩, step3439⟩, step3440⟩, step3441⟩, True.intro⟩, step3442⟩, step3443⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
