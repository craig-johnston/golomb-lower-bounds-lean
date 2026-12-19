import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91826 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,0,12,9,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step91827 : Forces 17 181 15 [1,6,4,14,0,0,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b31492e520e4d11ca40c51852882942),(769,p 0x216cd6b0b94a49321071e314a)] ?_
  decide +kernel

theorem step116185 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,0,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step116186 : Forces 17 181 16 [1,6,4,15,14,0,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step116187 : Forces 17 181 16 [1,6,4,0,14,15,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(588,p 0x2135ad14a5084202108),(1177,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step147329 : Forces 17 181 17 [1,6,4,0,14,0,8,15,13,0,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step147330 : Forces 17 181 17 [1,6,4,16,14,0,8,15,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x218506b083566cc52462902d472a498a1cc40c61863083182),(4,p 0x218506b083566cc5245a902d472a418a1cc40c61863083182),(12,p 0x86141ac1cd59b314916a40a51c99062873103186),(8,p 0x86135ac325a92294822398a),(4,p 0x109ad69729491e318a),(2,p 0x109ad68a528318c)] ?_
  decide +kernel

theorem step147331 : Forces 17 181 17 [1,6,4,0,14,16,8,15,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x86141ac20d59b314918a40b51c78e41862083102),(172,p 0x109ad68a5282108),(345,p 0x74d6b45294)] ?_
  decide +kernel

theorem step147332 : Forces 17 181 17 [1,6,4,0,14,0,8,15,13,16,12,9,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 28 ?_
  decide +kernel

theorem step147333 : Forces 17 181 17 [1,6,4,0,14,0,8,15,13,0,12,9,16,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41862083102),(416,p 0x2141cd20e61072cd98a48b520528e4c831468c41852082902)] ?_
  decide +kernel

theorem step147334 : Forces 17 181 17 [1,6,4,0,14,0,8,15,13,0,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116188 : Forces 17 181 16 [1,6,4,0,14,0,8,15,13,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147330⟩, True.intro⟩, step147331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147332⟩, True.intro⟩, True.intro⟩, step147333⟩, step147334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147335 : Forces 17 181 17 [1,6,4,0,14,0,8,0,13,15,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147336 : Forces 17 181 17 [1,6,4,16,14,0,8,0,13,15,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step169115 : Forces 17 181 18 [1,6,4,0,14,16,8,0,13,15,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad5192d0714830941478c41862083102),(4,p 0x10c2835841ab1ad5172d0714830841478c41862083102),(12,p 0x10c2835839ab1ad517290712830841478c41852082902),(8,p 0x2184d6b0a92838841858841842082102),(4,p 0x426b5a44841c2108),(2,p 0x109ad6884202108)] ?_
  decide +kernel

theorem step169116 : Forces 17 181 18 [1,6,4,17,14,16,8,0,13,15,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169117 : Forces 17 181 18 [1,6,4,0,14,16,8,17,13,15,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 30 ?_
  decide +kernel

theorem step169118 : Forces 17 181 18 [1,6,4,0,14,16,8,0,13,15,12,9,17,0,3,2] [] Required := by
  refine collision 4 7 10 13 38 ?_
  decide +kernel

theorem step176355 : Forces 17 181 19 [1,6,4,0,14,16,8,0,13,15,12,9,0,17,3,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step176356 : Forces 17 181 19 [1,6,4,18,14,16,8,0,13,15,12,9,0,17,3,2] [] Required := by
  refine collision 2 4 13 16 22 ?_
  decide +kernel

theorem step177565 : Forces 17 181 20 [1,6,4,0,14,16,8,18,13,15,12,9,0,17,3,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177566 : Forces 17 181 20 [1,6,4,19,14,16,8,18,13,15,12,9,0,17,3,2] [] Required := by
  refine collision 3 6 8 12 49 ?_
  decide +kernel

theorem step177567 : Forces 17 181 20 [1,6,4,0,14,16,8,18,13,15,12,9,19,17,3,2] [] Required := by
  refine collision 6 9 12 15 39 ?_
  decide +kernel

theorem step176357 : Forces 17 181 19 [1,6,4,0,14,16,8,18,13,15,12,9,0,17,3,2] [] Required := by
  refine splitGap ?_ step177565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176358 : Forces 17 181 19 [1,6,4,0,14,16,8,0,13,15,12,9,18,17,3,2] [] Required := by
  refine collision 8 11 12 16 40 ?_
  decide +kernel

theorem step169119 : Forces 17 181 18 [1,6,4,0,14,16,8,0,13,15,12,9,0,17,3,2] [] Required := by
  refine splitGap ?_ step176355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147337 : Forces 17 181 17 [1,6,4,0,14,16,8,0,13,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169118⟩, step169119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169120 : Forces 17 181 18 [1,6,4,0,14,0,8,16,13,15,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169121 : Forces 17 181 18 [1,6,4,17,14,0,8,16,13,15,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step176359 : Forces 17 181 19 [1,6,4,0,14,17,8,16,13,15,12,9,0,0,3,2] [18] Required := by
  refine priced 282 [(8,p 0x86141ac20d58d6a878c41862083102),(12,p 0x86141ac1cd58d6a878c41852082902),(8,p 0x2184d6b058841842082102),(6,p 0x84d6b42108)] ?_
  decide +kernel

theorem step176360 : Forces 17 181 19 [1,6,4,18,14,17,8,16,13,15,12,9,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 36 ?_
  decide +kernel

theorem step176361 : Forces 17 181 19 [1,6,4,0,14,17,8,16,13,15,12,9,18,0,3,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step176362 : Forces 17 181 19 [1,6,4,0,14,17,8,16,13,15,12,9,0,18,3,2] [] Required := by
  refine collision 10 12 13 15 21 ?_
  decide +kernel

theorem step169122 : Forces 17 181 18 [1,6,4,0,14,17,8,16,13,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step176359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176361⟩, step176362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169123 : Forces 17 181 18 [1,6,4,0,14,0,8,16,13,15,12,9,17,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x10a0e690730839654931478e41862083102),(624,p 0x10a0e69073073964c831468a41852082902)] ?_
  decide +kernel

theorem step169124 : Forces 17 181 18 [1,6,4,0,14,0,8,16,13,15,12,9,0,17,3,2] [] Required := by
  refine priced 16 [(1,p 0x8506b06b5644731458a41852082902),(1,p 0x84e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step147338 : Forces 17 181 17 [1,6,4,0,14,0,8,16,13,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169121⟩, True.intro⟩, step169122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169123⟩, step169124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147339 : Forces 17 181 17 [1,6,4,0,14,0,8,0,13,15,12,9,16,0,3,2] [] Required := by
  refine priced 9998 [(577,p 0x850734839841cb325a0e4c831478e41862083102),(192,p 0x850734839841cb2e520e4c831468c41852082902),(769,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step147340 : Forces 17 181 17 [1,6,4,0,14,0,8,0,13,15,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116189 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147336⟩, True.intro⟩, step147337⟩, True.intro⟩, step147338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147339⟩, step147340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116190 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,0,12,9,15,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x42839a41cc20e59d3549325a0e54931478e41862083102),(285,p 0x42839a41cc20e59b31492e520e4c831478c41852082902),(286,p 0x42839a41cc1ce59b31492e520e4c831468c41852082902)] ?_
  decide +kernel

theorem step116191 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,0,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step91828 : Forces 17 181 15 [1,6,4,0,14,0,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116186⟩, True.intro⟩, step116187⟩, True.intro⟩, step116188⟩, True.intro⟩, step116189⟩, True.intro⟩, True.intro⟩, step116190⟩, step116191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116192 : Forces 17 181 16 [1,6,4,0,0,14,8,0,13,0,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e29062678c41862083102),(4,p 0x86141ac20d59b31492e5a0e29062278c41862083102),(12,p 0x86141ac1cd59b31492e520e25062278c41852082902),(8,p 0x4309ad6192d492a4a0e21061e58841842082102),(4,p 0x84d6b4b94a49121071a2108),(2,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step116193 : Forces 17 181 16 [1,6,4,15,0,14,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d60e6acd98a49729071283111ca40c51852882942),(769,p 0x85b35ac2e52924c841c314a)] ?_
  decide +kernel

theorem step116194 : Forces 17 181 16 [1,6,4,0,15,14,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(588,p 0x2135ad14a5084202108),(1177,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step116195 : Forces 17 181 16 [1,6,4,0,0,14,8,15,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x430a0d6106acd9aa48c5205a8e29462678e41862083102),(2,p 0x10b66b5854a5245922106),(1,p 0x426b5a294a162108)] ?_
  decide +kernel

theorem step116196 : Forces 17 181 16 [1,6,4,0,0,14,8,0,13,15,12,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x430a0d6106ac6b5435a9325a0e29062678e41862083102),(2,p 0x10b66b5844841c5922106),(1,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step116197 : Forces 17 181 16 [1,6,4,0,0,14,8,0,13,0,12,9,15,0,3,2] [] Required := by
  refine priced 40 [(2,p 0x42839a41cc20e59b3549325a0e29062678e41862083102),(1,p 0x2141cd20e6192d492a4a0e21061e58a41842082102),(1,p 0x2141cd1ce6192d492a4a0e21061e58a41842082102)] ?_
  decide +kernel

theorem step116198 : Forces 17 181 16 [1,6,4,0,0,14,8,0,13,0,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step91829 : Forces 17 181 15 [1,6,4,0,0,14,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116193⟩, step116194⟩, True.intro⟩, True.intro⟩, step116195⟩, True.intro⟩, step116196⟩, True.intro⟩, True.intro⟩, step116197⟩, step116198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116199 : Forces 17 181 16 [1,6,4,0,0,0,8,14,13,0,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b314918a40b51caa678c41862083102),(4,p 0x86141ac20d59b314916a40b51caa278c41862083102),(12,p 0x86141ac1cd59b314916a40a51c9a278c41852082902),(8,p 0x2184d6b0c96a48a52089e58841842082102),(4,p 0x426b5a5ca52479a2108),(2,p 0x109ad68a5286962108)] ?_
  decide +kernel

theorem step116200 : Forces 17 181 16 [1,6,4,15,0,0,8,14,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d60e6acd98a48b520528e4d11ca40c51852882942),(769,p 0x42d9ad61729491e314a)] ?_
  decide +kernel

theorem step147341 : Forces 17 181 17 [1,6,4,0,15,0,8,14,13,0,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step147342 : Forces 17 181 17 [1,6,4,16,15,0,8,14,13,0,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step147343 : Forces 17 181 17 [1,6,4,0,15,16,8,14,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x10c2835841ab366a92314816a38a51878e41862083102),(666,p 0x109ad68a5282108)] ?_
  decide +kernel

theorem step147344 : Forces 17 181 17 [1,6,4,0,15,0,8,14,13,16,12,9,0,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x86141ac20d58d6a86b5254931478e41862083102),(334,p 0x430a0d60d6ac6b544c831468c41852082902),(1000,p 0x10b66b581cc6122106)] ?_
  decide +kernel

theorem step147345 : Forces 17 181 17 [1,6,4,0,15,0,8,14,13,0,12,9,16,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41862083102),(416,p 0x2141cd20e61072cd98a48b520528e4c831468c41852082902)] ?_
  decide +kernel

theorem step147346 : Forces 17 181 17 [1,6,4,0,15,0,8,14,13,0,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116201 : Forces 17 181 16 [1,6,4,0,15,0,8,14,13,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147342⟩, True.intro⟩, step147343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147344⟩, True.intro⟩, True.intro⟩, step147345⟩, step147346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116202 : Forces 17 181 16 [1,6,4,0,0,15,8,14,13,0,12,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x430a0d6106acd9aa48c5205a8e29462678e41862083102),(2,p 0x10b66b5854a5245922106),(1,p 0x426b5a294a162108)] ?_
  decide +kernel

theorem step116203 : Forces 17 181 16 [1,6,4,0,0,0,8,14,13,15,12,9,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step116204 : Forces 17 181 16 [1,6,4,0,0,0,8,14,13,0,12,9,15,0,3,2] [] Required := by
  refine priced 10004 [(448,p 0x42839a41cc20e59b354918a40b51caa678e41862083102),(149,p 0x42839a41cc1ce59b314916a40a51c9a278c41852082902),(299,p 0x10a0e690730c96a48a52089e58a41842082102),(149,p 0x20e71729491e5922106)] ?_
  decide +kernel

theorem step116205 : Forces 17 181 16 [1,6,4,0,0,0,8,14,13,0,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68a5286962108)] ?_
  decide +kernel

theorem step91830 : Forces 17 181 15 [1,6,4,0,0,0,8,14,13,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116200⟩, step116201⟩, step116202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116203⟩, True.intro⟩, True.intro⟩, step116204⟩, step116205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116206 : Forces 17 181 16 [1,6,4,0,0,0,8,0,13,14,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step116207 : Forces 17 181 16 [1,6,4,15,0,0,8,0,13,14,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 26 ?_
  decide +kernel

theorem step147347 : Forces 17 181 17 [1,6,4,0,15,0,8,0,13,14,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147348 : Forces 17 181 17 [1,6,4,16,15,0,8,0,13,14,12,9,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 35 ?_
  decide +kernel

theorem step147349 : Forces 17 181 17 [1,6,4,0,15,16,8,0,13,14,12,9,0,0,3,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step147350 : Forces 17 181 17 [1,6,4,0,15,0,8,16,13,14,12,9,0,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x86141ac20d58d6a86b5254931478e41862083102),(334,p 0x430a0d60d6ac6b544c831468c41852082902),(1000,p 0x10b66b581cc6122106)] ?_
  decide +kernel

theorem step147351 : Forces 17 181 17 [1,6,4,0,15,0,8,0,13,14,12,9,16,0,3,2] [] Required := by
  refine priced 9998 [(577,p 0x850734839841cb325a0e4c831478e41862083102),(192,p 0x850734839841cb2e520e4c831468c41852082902),(769,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step147352 : Forces 17 181 17 [1,6,4,0,15,0,8,0,13,14,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116208 : Forces 17 181 16 [1,6,4,0,15,0,8,0,13,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147348⟩, True.intro⟩, step147349⟩, True.intro⟩, step147350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147351⟩, step147352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116209 : Forces 17 181 16 [1,6,4,0,0,15,8,0,13,14,12,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x430a0d6106ac6b5435a9325a0e29062678e41862083102),(2,p 0x10b66b5844841c5922106),(1,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step116210 : Forces 17 181 16 [1,6,4,0,0,0,8,15,13,14,12,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x86141ac1ad58d6a89a268c41852082902),(834,p 0x85b35ac1e5922106)] ?_
  decide +kernel

theorem step116211 : Forces 17 181 16 [1,6,4,0,0,0,8,0,13,14,12,9,15,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x2141cd20e61072c7b9464c41caa678e41872083902),(2,p 0x85073483985ca41c9a268a41852082902),(2,p 0x850734839854a41c89e58a41852082902),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step116212 : Forces 17 181 16 [1,6,4,0,0,0,8,0,13,14,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884206962108)] ?_
  decide +kernel

theorem step91831 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116207⟩, step116208⟩, step116209⟩, True.intro⟩, step116210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116211⟩, step116212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91832 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,0,12,9,14,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0x850734839841cb366a9264b41caa678e41862083102),(769,p 0x42839a39cc325a9254941c89e58a41842082102),(384,p 0x1a294a)] ?_
  decide +kernel

theorem step91833 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,0,12,9,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084206962108)] ?_
  decide +kernel

theorem step72148 : Forces 17 181 14 [1,6,4,0,0,0,8,0,13,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step91826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91827⟩, step91828⟩, step91829⟩, True.intro⟩, step91830⟩, True.intro⟩, step91831⟩, True.intro⟩, True.intro⟩, step91832⟩, step91833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91834 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,13,12,9,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad51964b41caa678c41862083102),(4,p 0x10c2835841ab1ad5195cb41caa278c41862083102),(12,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(8,p 0x4309ad61754941c89e58841842082102),(4,p 0x109ad69544841c79a2108),(2,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step91835 : Forces 17 181 15 [1,6,4,14,0,0,8,0,0,13,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step116213 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,13,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step116214 : Forces 17 181 16 [1,6,4,15,14,0,8,0,0,13,12,9,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step116215 : Forces 17 181 16 [1,6,4,0,14,15,8,0,0,13,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac83546d9310714830941488e41872083902),(527,p 0x426b5a5512107122106),(526,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step147353 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,13,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step147354 : Forces 17 181 17 [1,6,4,16,14,0,8,15,0,13,12,9,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step147355 : Forces 17 181 17 [1,6,4,0,14,16,8,15,0,13,12,9,0,0,3,2] [] Required := by
  refine priced 9996 [(286,p 0x218506b0835641aa366250312714930949488e41872083902),(285,p 0x218506b083563daa366250312714930949478e41872083902),(572,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step169125 : Forces 17 181 18 [1,6,4,0,14,0,8,15,16,13,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169126 : Forces 17 181 18 [1,6,4,17,14,0,8,15,16,13,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169127 : Forces 17 181 18 [1,6,4,0,14,17,8,15,16,13,12,9,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step169128 : Forces 17 181 18 [1,6,4,0,14,0,8,15,16,13,12,9,17,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x10a0e690730839654931478e41862083102),(624,p 0x10a0e69073073964c831468a41852082902)] ?_
  decide +kernel

theorem step169129 : Forces 17 181 18 [1,6,4,0,14,0,8,15,16,13,12,9,0,17,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step147356 : Forces 17 181 17 [1,6,4,0,14,0,8,15,16,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169126⟩, True.intro⟩, step169127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169128⟩, step169129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147357 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,13,12,9,16,0,3,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step147358 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,13,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116216 : Forces 17 181 16 [1,6,4,0,14,0,8,15,0,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147354⟩, True.intro⟩, step147355⟩, True.intro⟩, True.intro⟩, step147356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147357⟩, step147358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147359 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,13,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147360 : Forces 17 181 17 [1,6,4,16,14,0,8,0,15,13,12,9,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step147361 : Forces 17 181 17 [1,6,4,0,14,16,8,0,15,13,12,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x218506b083563daa1ad499310714830941478e41872083902),(555,p 0x42d9ad6112107122106),(556,p 0xe7384210)] ?_
  decide +kernel

theorem step169130 : Forces 17 181 18 [1,6,4,0,14,0,8,16,15,13,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169131 : Forces 17 181 18 [1,6,4,17,14,0,8,16,15,13,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169132 : Forces 17 181 18 [1,6,4,0,14,17,8,16,15,13,12,9,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step169133 : Forces 17 181 18 [1,6,4,0,14,0,8,16,15,13,12,9,17,0,3,2] [] Required := by
  refine priced 9998 [(313,p 0x10a0e690730839654931478e41862083102),(624,p 0x10a0e69073073964c831468a41852082902)] ?_
  decide +kernel

theorem step169134 : Forces 17 181 18 [1,6,4,0,14,0,8,16,15,13,12,9,0,17,3,2] [] Required := by
  refine priced 16 [(1,p 0x8506b06b5644731458a41852082902),(1,p 0x84e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step147362 : Forces 17 181 17 [1,6,4,0,14,0,8,16,15,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169131⟩, True.intro⟩, step169132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169133⟩, step169134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147363 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,13,12,9,16,0,3,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step147364 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,13,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116217 : Forces 17 181 16 [1,6,4,0,14,0,8,0,15,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147360⟩, True.intro⟩, step147361⟩, True.intro⟩, step147362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147363⟩, step147364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116218 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,13,12,9,15,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x10a0e690730caa520e44831468c41852082902),(1,p 0x7b9c4c8420318c),(3,p 0x4c8420318c)] ?_
  decide +kernel

theorem step116219 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,13,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step91836 : Forces 17 181 15 [1,6,4,0,14,0,8,0,0,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116214⟩, True.intro⟩, step116215⟩, True.intro⟩, step116216⟩, step116217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116218⟩, step116219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91837 : Forces 17 181 15 [1,6,4,0,0,14,8,0,0,13,12,9,0,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x86141ac20d58e6a8db25a0e29062678e41872083902),(454,p 0x42d9ad61544841c6922106),(909,p 0x42d9ad61544841c5922106),(455,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step116220 : Forces 17 181 16 [1,6,4,0,0,0,8,14,0,13,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98940b49caa678c41862083102),(4,p 0x86141ac20d58d6a8c96940b49caa278c41862083102),(12,p 0x86141ac1cd58d6a8c96940a49c9a278c41852082902),(8,p 0x2184d6b0b94940949c89e58841842082102),(4,p 0x109ad68a4a479a2108),(2,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step116221 : Forces 17 181 16 [1,6,4,15,0,0,8,14,0,13,12,9,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step147365 : Forces 17 181 17 [1,6,4,0,15,0,8,14,0,13,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step147366 : Forces 17 181 17 [1,6,4,16,15,0,8,14,0,13,12,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d272a498a1cc40c61863083182),(4,p 0x218506b0835635aa325a502d272a418a1cc40c61863083182),(12,p 0x86141ac1cd58d6a8c96940a49c99062873103186),(8,p 0x86135ac2e5250252722398a),(4,p 0x426b5a29291e318a),(2,p 0x109ad6894a4318c)] ?_
  decide +kernel

theorem step147367 : Forces 17 181 17 [1,6,4,0,15,16,8,14,0,13,12,9,0,0,3,2] [] Required := by
  refine priced 9996 [(286,p 0x218506b0835641aa366250312714930949488e41872083902),(285,p 0x218506b083563daa366250312714930949478e41872083902),(572,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step169135 : Forces 17 181 18 [1,6,4,0,15,0,8,14,16,13,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169136 : Forces 17 181 18 [1,6,4,17,15,0,8,14,16,13,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169137 : Forces 17 181 18 [1,6,4,0,15,17,8,14,16,13,12,9,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step169138 : Forces 17 181 18 [1,6,4,0,15,0,8,14,16,13,12,9,17,0,3,2] [] Required := by
  refine collision 6 9 10 13 38 ?_
  decide +kernel

theorem step169139 : Forces 17 181 18 [1,6,4,0,15,0,8,14,16,13,12,9,0,17,3,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step147368 : Forces 17 181 17 [1,6,4,0,15,0,8,14,16,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169136⟩, True.intro⟩, step169137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169138⟩, step169139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147369 : Forces 17 181 17 [1,6,4,0,15,0,8,14,0,13,12,9,16,0,3,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step147370 : Forces 17 181 17 [1,6,4,0,15,0,8,14,0,13,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116222 : Forces 17 181 16 [1,6,4,0,15,0,8,14,0,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147366⟩, True.intro⟩, step147367⟩, True.intro⟩, True.intro⟩, step147368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147369⟩, step147370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116223 : Forces 17 181 16 [1,6,4,0,0,15,8,14,0,13,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x430a0d6106ac73546cc4a0624e29262688e41872083902),(541,p 0x42d9ad61525281a48841842082102),(1621,p 0x42d9ad6094a45922106),(1622,p 0x1ad6894a4294a),(811,p 0x94a4294a)] ?_
  decide +kernel

theorem step116224 : Forces 17 181 16 [1,6,4,0,0,0,8,14,15,13,12,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x86141ac1ad58d6a89a268c41852082902),(834,p 0x85b35ac1e5922106)] ?_
  decide +kernel

theorem step116225 : Forces 17 181 16 [1,6,4,0,0,0,8,14,0,13,12,9,15,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x2141cd20e60e72cc96940a49c9a278c41852082902),(1,p 0x2141cd20e60e72cc96940a49c9a268a41852082902)] ?_
  decide +kernel

theorem step116226 : Forces 17 181 16 [1,6,4,0,0,0,8,14,0,13,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a46962108)] ?_
  decide +kernel

theorem step91838 : Forces 17 181 15 [1,6,4,0,0,0,8,14,0,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116221⟩, step116222⟩, step116223⟩, True.intro⟩, True.intro⟩, step116224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116225⟩, step116226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91839 : Forces 17 181 15 [1,6,4,0,0,0,8,0,14,13,12,9,0,0,3,2] [] Required := by
  refine priced 10003 [(313,p 0x86141ac20d58f6a86b5264c41caa678e41872083902),(312,p 0x430a0d60d6ac6b545ca41c9a268c41852082902),(312,p 0x42d9ad61321071e5922106),(625,p 0x42d9ad61121071e5922106)] ?_
  decide +kernel

theorem step91840 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,13,12,9,14,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x850734839841cb20e51b64b41caa678e41872083902),(357,p 0x2141cd1ce61754941c89e58a41842082102),(357,p 0x10a0e69754941c89e58a41842082102),(358,p 0x1321081a294a)] ?_
  decide +kernel

theorem step91841 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,13,12,9,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c84206962108)] ?_
  decide +kernel

theorem step72149 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,13,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step91834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91835⟩, step91836⟩, step91837⟩, True.intro⟩, step91838⟩, step91839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91840⟩, step91841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72150 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,0,12,9,13,0,3,2] [] Required := by
  refine priced 5001 [(135,p 0x10a0e690730839675b64c41caa678e41872083902),(203,p 0x10a0e69073083966d95ca41c9a268c41852082902),(135,p 0x42839a65754941c89e58a41842082102)] ?_
  decide +kernel

theorem step72151 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,0,12,9,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6954c84206962108)] ?_
  decide +kernel

theorem step54033 : Forces 17 181 13 [1,6,4,0,0,0,8,0,0,0,0,9,12,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x2141cd20e61d6d95ca41c9a278c41852082902),(1,p 0x2141cd20e61d6d954a41c9a268a41852082902),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step54034 : Forces 17 181 13 [1,6,4,0,0,0,8,0,0,0,0,9,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a5d54c84206962108)] ?_
  decide +kernel

theorem step4180 : Forces 17 181 10 [1,6,4,0,0,0,8,0,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(316,p 0x42839a8616db5cb41caa678e41862083102),(210,p 0x42839a85b6d754a41c9a268a41852082902),(527,p 0x42839a75b65754941c89e58a41842082102),(105,p 0x42839a6db65754941c89e58841842082102),(105,p 0x1755321081a294a),(105,p 0x2e529421081a294a),(106,p 0x17294a1a294a),(105,p 0xa528318c)] ?_
  decide +kernel

theorem step4181 : Forces 17 181 10 [1,6,4,0,0,0,8,0,0,0,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(18,p 0x2186175b64b41caa689041872083902),(114,p 0x218616db64b41caa678e41872083902),(18,p 0x218616d964b41caa678e41872083902),(246,p 0x2185d6d95ca41caa268c41862083102),(13,p 0x2185d6d95ca41c9a268c41852082902),(42,p 0x2175b6575c941c89e68a41852082902),(464,p 0x2175b65754941c89e58a41842082102),(41,p 0x216db65754941c89e58a41842082102),(5,p 0x1d6d96554c841c79a58a41842082102),(36,p 0x1b6d96554c841c79a58a41842082102),(5,p 0x1b6d95d54c841c79a58a41842082102),(39,p 0x1b6595d54c841c79a58a41842082102),(4,p 0x1b6595d54c841c79a48841842082102),(41,p 0x1b6595d54c841c79648841842082102),(91,p 0x1b6595d344841c69648841842082102),(5,p 0x1b65955344841c69648841842082102),(986,p 0x1b65755321081a294a),(135,p 0x195d54c8420318c)] ?_
  decide +kernel

theorem step4182 : Forces 17 181 10 [1,6,4,0,0,0,0,8,0,0,0,0,0,0,3,2] [9] Required := by
  refine priced 282 [(4,p 0x8618616d931282eaa678c41862083102),(4,p 0x8618616d92d282eaa278c41862083102),(12,p 0x86185d6d92d282a9a278c41852082902),(8,p 0x8616d965729282689e58841842082102),(4,p 0x216d965729292279a2108),(2,p 0x216d95d525291e6962108)] ?_
  decide +kernel

theorem step4183 : Forces 17 181 10 [1,6,4,9,0,0,0,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(27,p 0x430c30c2d9a94195d320a41051872883942),(154,p 0x430c30b6c9894175531ca40c51862883142),(401,p 0x430c2eb6c9694154d118a40c51852882942),(222,p 0x430c2db2b9694154d118a40c51852882942),(120,p 0x8616d965729282689e2948),(51,p 0x8616d965529282289a2948),(212,p 0x216d96574c94a08a2314a),(7,p 0x1f6d95ca52889a294a),(27,p 0x3e6b5a5ca52889a294a),(7,p 0x739c5ca52879a294a),(229,p 0x2e5294)] ?_
  decide +kernel

theorem step4184 : Forces 17 181 10 [1,6,4,0,9,0,0,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(55,p 0x430c30b6c98941754931478e41862083102),(236,p 0x430c30b6c9894174c931478c41862083102),(55,p 0x430c2db6c9694154c831468c41862082902),(164,p 0x430c2db6c9694154c831468c41852082902),(146,p 0x430c2db6b9694154c831468c41852082902),(164,p 0x430c2db2b9694154c831468c41852082902),(91,p 0x430b6db2b96941344831468a41852082902),(546,p 0x1f6d95d525291e318c),(109,p 0x739c657294a1e318c),(347,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step54035 : Forces 17 181 13 [1,6,4,0,0,9,0,8,0,0,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x430c30b6c98941728e62678c41862083102),(4,p 0x430c30b6c96941728e62278c41862083102),(12,p 0x430c2eb6c96941524e62278c41852082902),(8,p 0x430b6cb2b94941320e61e58841842082102),(4,p 0x10b6cb2b9494911ce61a2108),(2,p 0x42db2baa4a521ce7162108)] ?_
  decide +kernel

theorem step54036 : Forces 17 181 13 [1,6,4,12,0,9,0,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(27,p 0x218618616cd4a0c96731320a41051872883942),(154,p 0x2186185b64c4a0b9473131ca40c51862883142),(401,p 0x2186175b64b4a0a92731118a40c51852882942),(222,p 0x218616d95cb4a0a92731118a40c51852882942),(120,p 0x430b6cb2b94941320e61e2948),(51,p 0x430b6cb2a94941120e61a2948),(212,p 0x10b6cb2ba64a50448398314a),(7,p 0x3edb2b94a50839c294a),(27,p 0x7cd6b4b94a50839c294a),(7,p 0xe738b94a50739c294a),(229,p 0x2e5294)] ?_
  decide +kernel

theorem step54037 : Forces 17 181 13 [1,6,4,0,12,9,0,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(255,p 0x2186185b64c4a0b94730939478e41862083102),(63,p 0x2186185b64c4a0b94730939478c41862083102),(192,p 0x2186185b64b4a0a94730939478c41862083102),(63,p 0x218616db5cb4a0a94730939478c41862083102),(191,p 0x218616db5cb4a0a92730839468c41862083102),(765,p 0x7db6575494a439ce),(63,p 0xe9ad6975494a439ce)] ?_
  decide +kernel

theorem step54038 : Forces 17 181 13 [1,6,4,0,0,9,12,8,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(260,p 0x2186185b64c4a05a4e29262688e41872083902),(259,p 0x218616db5cb4a0524e25262268c41852082902),(304,p 0x8616d95d525281e48841842082102),(865,p 0x216db6575494a06922106),(44,p 0x216d95d525291a2108),(476,p 0xdb2baa4a52),(260,p 0x35ad2e5294)] ?_
  decide +kernel

theorem step54039 : Forces 17 181 13 [1,6,4,0,0,9,0,8,12,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(139,p 0x2186185b354918a41728e62678e41862083102),(694,p 0x218616d9314916a41524e62268c41852082902),(278,p 0x2185b6572d4914a41320e61a48841842082102),(417,p 0x3adb2b94a50739c294a),(416,p 0x325ad6)] ?_
  decide +kernel

end Pure17L181
