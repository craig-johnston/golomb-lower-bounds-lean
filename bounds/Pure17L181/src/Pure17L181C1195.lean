import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72341 : Forces 17 181 14 [1,6,4,0,0,0,9,0,0,8,0,12,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b109ab51964b41caa678c41862083102),(4,p 0x218506b109ab5195cb41caa278c41862083102),(12,p 0x218506b0e9ab5195ca41c9a278c41852082902),(8,p 0x2184d6b0c98b51754941c89e58841842082102),(4,p 0x84d6b4c96b51544841c79a2108),(2,p 0x84d6b45ad64c84206962108)] ?_
  decide +kernel

theorem step72342 : Forces 17 181 14 [1,6,4,13,0,0,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8cae520e4d11ca40c51852882942),(769,p 0x85b35ac325ad455321071e314a)] ?_
  decide +kernel

theorem step92210 : Forces 17 181 15 [1,6,4,0,13,0,9,0,0,8,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step92211 : Forces 17 181 15 [1,6,4,14,13,0,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step116752 : Forces 17 181 16 [1,6,4,0,13,14,9,0,0,8,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step116753 : Forces 17 181 16 [1,6,4,15,13,14,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32c96838a4184a0a),(4,p 0x430a0d621356a32b96838a418420a),(12,p 0x430a0d61d356a32b948389418420a),(8,p 0x2184d6b0c98b51754941c420c),(4,p 0x426b5a64b5a8aa2420e),(2,p 0x426b5a2d6b264210)] ?_
  decide +kernel

theorem step147971 : Forces 17 181 17 [1,6,4,0,13,14,9,15,0,8,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step147972 : Forces 17 181 17 [1,6,4,16,13,14,9,15,0,8,0,12,0,0,3,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step147973 : Forces 17 181 17 [1,6,4,0,13,14,9,15,16,8,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step147974 : Forces 17 181 17 [1,6,4,0,13,14,9,15,0,8,16,12,0,0,3,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step147975 : Forces 17 181 17 [1,6,4,0,13,14,9,15,0,8,0,12,16,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step147976 : Forces 17 181 17 [1,6,4,0,13,14,9,15,0,8,0,12,0,16,3,2] [] Required := by
  refine priced 9997 [(714,p 0x8506b0d9ab5192d2814938949878e41862083102),(2857,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step116754 : Forces 17 181 16 [1,6,4,0,13,14,9,15,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147973⟩, True.intro⟩, step147974⟩, True.intro⟩, step147975⟩, step147976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116755 : Forces 17 181 16 [1,6,4,0,13,14,9,0,15,8,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step116756 : Forces 17 181 16 [1,6,4,0,13,14,9,0,0,8,15,12,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step116757 : Forces 17 181 16 [1,6,4,0,13,14,9,0,0,8,0,12,15,0,3,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step116758 : Forces 17 181 16 [1,6,4,0,13,14,9,0,0,8,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step92212 : Forces 17 181 15 [1,6,4,0,13,14,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116754⟩, step116755⟩, True.intro⟩, step116756⟩, True.intro⟩, step116757⟩, step116758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92213 : Forces 17 181 15 [1,6,4,0,13,0,9,14,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x86141ac366ad464b4a0524e4c831468c41852082902),(477,p 0x109ad6972d6a1294873182108),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step92214 : Forces 17 181 15 [1,6,4,0,13,0,9,0,14,8,0,12,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x86141ac366ad431692e520e4c831468c41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step116759 : Forces 17 181 16 [1,6,4,0,13,0,9,0,0,8,14,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step116760 : Forces 17 181 16 [1,6,4,15,13,0,9,0,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step147977 : Forces 17 181 17 [1,6,4,0,13,15,9,0,0,8,14,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b546592d0714830941478c41862083102),(4,p 0x430a0d6106ac6b546572d0714830841478c41862083102),(12,p 0x430a0d60e6ac6b54657290712830841478c41852082902),(8,p 0x86135ac2ea92838841858841842082102),(4,p 0x109ad69544841c2108),(2,p 0x426b5a4c84202108)] ?_
  decide +kernel

theorem step147978 : Forces 17 181 17 [1,6,4,16,13,15,9,0,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step169560 : Forces 17 181 18 [1,6,4,0,13,15,9,16,0,8,14,12,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step169561 : Forces 17 181 18 [1,6,4,17,13,15,9,16,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step169562 : Forces 17 181 18 [1,6,4,0,13,15,9,16,17,8,14,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step169563 : Forces 17 181 18 [1,6,4,0,13,15,9,16,0,8,14,12,17,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730c96940a49c68c41852082902),(1,p 0xe7384a52)] ?_
  decide +kernel

theorem step169564 : Forces 17 181 18 [1,6,4,0,13,15,9,16,0,8,14,12,0,17,3,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step147979 : Forces 17 181 17 [1,6,4,0,13,15,9,16,0,8,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step169560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169563⟩, step169564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147980 : Forces 17 181 17 [1,6,4,0,13,15,9,0,16,8,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step147981 : Forces 17 181 17 [1,6,4,0,13,15,9,0,0,8,14,12,16,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step147982 : Forces 17 181 17 [1,6,4,0,13,15,9,0,0,8,14,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c84202108)] ?_
  decide +kernel

theorem step116761 : Forces 17 181 16 [1,6,4,0,13,15,9,0,0,8,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147979⟩, step147980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147981⟩, step147982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116762 : Forces 17 181 16 [1,6,4,0,13,0,9,15,0,8,14,12,0,0,3,2] [] Required := by
  refine priced 9996 [(625,p 0x430a0d60d6ac6b5464b4a0524e4c831468c41852082902),(312,p 0x430a0d60d6ac6b5464b4a0524e44831468c41852082902),(313,p 0x2135ad14948f18c5122106),(312,p 0xf9ad6894a4318c)] ?_
  decide +kernel

theorem step116763 : Forces 17 181 16 [1,6,4,0,13,0,9,0,15,8,14,12,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x218506b06b5635aa2e520e4c831468c41852082902),(454,p 0x218506b06b5635aa2e520e44831468c41852082902),(455,p 0x84d6b4890838f18c5122106),(454,p 0xe9ad688420318c)] ?_
  decide +kernel

theorem step116764 : Forces 17 181 16 [1,6,4,0,13,0,9,0,0,8,14,12,15,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x10a0e690730caa520e44831468c41852082902),(1,p 0x7b9c4c8420318c),(3,p 0x4c8420318c)] ?_
  decide +kernel

theorem step116765 : Forces 17 181 16 [1,6,4,0,13,0,9,0,0,8,14,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step92215 : Forces 17 181 15 [1,6,4,0,13,0,9,0,0,8,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116760⟩, True.intro⟩, step116761⟩, True.intro⟩, step116762⟩, step116763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116764⟩, step116765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92216 : Forces 17 181 15 [1,6,4,0,13,0,9,0,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x85073483986cd5a8caa520e44831468c41852082902),(1,p 0xe7385ad64c8420318c),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step92217 : Forces 17 181 15 [1,6,4,0,13,0,9,0,0,8,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step72343 : Forces 17 181 14 [1,6,4,0,13,0,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step92210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92211⟩, True.intro⟩, step92212⟩, True.intro⟩, step92213⟩, step92214⟩, True.intro⟩, step92215⟩, True.intro⟩, step92216⟩, step92217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92218 : Forces 17 181 15 [1,6,4,0,0,13,9,0,0,8,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step92219 : Forces 17 181 15 [1,6,4,14,0,13,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step116766 : Forces 17 181 16 [1,6,4,0,14,13,9,0,0,8,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step116767 : Forces 17 181 16 [1,6,4,15,14,13,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32c96838a4184a0a),(4,p 0x430a0d621356a32b96838a418420a),(12,p 0x430a0d61d356a32b948389418420a),(8,p 0x2184d6b0c98b51754941c420c),(4,p 0x426b5a64b5a8aa2420e),(2,p 0x426b5a2d6b264210)] ?_
  decide +kernel

theorem step147983 : Forces 17 181 17 [1,6,4,0,14,13,9,15,0,8,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step147984 : Forces 17 181 17 [1,6,4,16,14,13,9,15,0,8,0,12,0,0,3,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step147985 : Forces 17 181 17 [1,6,4,0,14,13,9,15,16,8,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step147986 : Forces 17 181 17 [1,6,4,0,14,13,9,15,0,8,16,12,0,0,3,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step147987 : Forces 17 181 17 [1,6,4,0,14,13,9,15,0,8,0,12,16,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step147988 : Forces 17 181 17 [1,6,4,0,14,13,9,15,0,8,0,12,0,16,3,2] [] Required := by
  refine priced 9997 [(714,p 0x8506b0d9ab5192d2814938949878e41862083102),(2857,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step116768 : Forces 17 181 16 [1,6,4,0,14,13,9,15,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147985⟩, True.intro⟩, step147986⟩, True.intro⟩, step147987⟩, step147988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147989 : Forces 17 181 17 [1,6,4,0,14,13,9,0,15,8,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step147990 : Forces 17 181 17 [1,6,4,16,14,13,9,0,15,8,0,12,0,0,3,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step147991 : Forces 17 181 17 [1,6,4,0,14,13,9,16,15,8,0,12,0,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x430a0d61b356a18b48b5a078e41862083102),(2857,p 0x74d6b45ad6),(715,p 0xe7385ad6)] ?_
  decide +kernel

theorem step147992 : Forces 17 181 17 [1,6,4,0,14,13,9,0,15,8,16,12,0,0,3,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step147993 : Forces 17 181 17 [1,6,4,0,14,13,9,0,15,8,0,12,16,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e61b356a18b495290712830841468c41852082902),(1,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step147994 : Forces 17 181 17 [1,6,4,0,14,13,9,0,15,8,0,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step116769 : Forces 17 181 16 [1,6,4,0,14,13,9,0,15,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147991⟩, True.intro⟩, True.intro⟩, step147992⟩, True.intro⟩, step147993⟩, step147994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116770 : Forces 17 181 16 [1,6,4,0,14,13,9,0,0,8,15,12,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step116771 : Forces 17 181 16 [1,6,4,0,14,13,9,0,0,8,0,12,15,0,3,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step116772 : Forces 17 181 16 [1,6,4,0,14,13,9,0,0,8,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step92220 : Forces 17 181 15 [1,6,4,0,14,13,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116768⟩, step116769⟩, True.intro⟩, step116770⟩, True.intro⟩, step116771⟩, step116772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116773 : Forces 17 181 16 [1,6,4,0,0,13,9,14,0,8,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step116774 : Forces 17 181 16 [1,6,4,15,0,13,9,14,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step147995 : Forces 17 181 17 [1,6,4,0,15,13,9,14,0,8,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step147996 : Forces 17 181 17 [1,6,4,16,15,13,9,14,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab519312816938a4984a4a),(4,p 0x10c2835884d5a8c96940b49c524c),(12,p 0x10c2835874d5a8c96940a49c4a4c),(8,p 0x86135ac3262d45ca4a04a4e),(4,p 0x426b5a64b5a85252),(2,p 0x109ad68b5ac4a52)] ?_
  decide +kernel

theorem step147997 : Forces 17 181 17 [1,6,4,0,15,13,9,14,16,8,0,12,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d61b356a18b48b5a068c41852082902),(1,p 0x2184d6b0c98b50b5a458a41842082102),(1,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step147998 : Forces 17 181 17 [1,6,4,0,15,13,9,14,0,8,16,12,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step147999 : Forces 17 181 17 [1,6,4,0,15,13,9,14,0,8,0,12,16,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step148000 : Forces 17 181 17 [1,6,4,0,15,13,9,14,0,8,0,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step116775 : Forces 17 181 16 [1,6,4,0,15,13,9,14,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147997⟩, True.intro⟩, step147998⟩, True.intro⟩, step147999⟩, step148000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116776 : Forces 17 181 16 [1,6,4,0,0,13,9,14,15,8,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step116777 : Forces 17 181 16 [1,6,4,0,0,13,9,14,0,8,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step148001 : Forces 17 181 17 [1,6,4,0,0,13,9,14,0,8,0,12,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc426ad464c4a05a4e29262678c41862083102),(4,p 0x42839a41cc426ad464b4a05a4e29262278c41862083102),(12,p 0x42839a41cc3a6ad464b4a0524e25262278c41852082902),(8,p 0x10a0e699316a2e525025271e58841842082102),(4,p 0x41ce325ad429291a2108),(2,p 0x107385ad62529162108)] ?_
  decide +kernel

theorem step148002 : Forces 17 181 17 [1,6,4,16,0,13,9,14,0,8,0,12,15,0,3,2] [] Required := by
  refine collision 0 4 11 13 27 ?_
  decide +kernel

theorem step148003 : Forces 17 181 17 [1,6,4,0,16,13,9,14,0,8,0,12,15,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step148004 : Forces 17 181 17 [1,6,4,0,0,13,9,14,16,8,0,12,15,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x85073483986cd5a862d22d682268c41852082902),(385,p 0x42839a39cc3662d42d691e58a41842082102),(384,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step148005 : Forces 17 181 17 [1,6,4,0,0,13,9,14,0,8,16,12,15,0,3,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step148006 : Forces 17 181 17 [1,6,4,0,0,13,9,14,0,8,0,12,15,16,3,2] [] Required := by
  refine collision 5 8 12 16 36 ?_
  decide +kernel

theorem step116778 : Forces 17 181 16 [1,6,4,0,0,13,9,14,0,8,0,12,15,0,3,2] [] Required := by
  refine splitGap ?_ step148001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148002⟩, step148003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148004⟩, True.intro⟩, step148005⟩, True.intro⟩, True.intro⟩, step148006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116779 : Forces 17 181 16 [1,6,4,0,0,13,9,14,0,8,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step92221 : Forces 17 181 15 [1,6,4,0,0,13,9,14,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116774⟩, step116775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116776⟩, True.intro⟩, step116777⟩, True.intro⟩, step116778⟩, step116779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92222 : Forces 17 181 15 [1,6,4,0,0,13,9,0,14,8,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step92223 : Forces 17 181 15 [1,6,4,0,0,13,9,0,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step116780 : Forces 17 181 16 [1,6,4,0,0,13,9,0,0,8,0,12,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x850734839884d5a8cb25a0e29062678c41862083102),(4,p 0x850734839884d5a8cae5a0e29062278c41862083102),(12,p 0x850734839874d5a8cae520e25062278c41852082902),(8,p 0x42839a64c5a8baa4a0e21061e58841842082102),(4,p 0x41ce325ad455121071a2108),(2,p 0x41ce16b5932108162108)] ?_
  decide +kernel

theorem step116781 : Forces 17 181 16 [1,6,4,15,0,13,9,0,0,8,0,12,14,0,3,2] [] Required := by
  refine collision 0 4 11 13 26 ?_
  decide +kernel

theorem step116782 : Forces 17 181 16 [1,6,4,0,15,13,9,0,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x42839a41cc366ad4655290712830841468c41852082902),(1,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step116783 : Forces 17 181 16 [1,6,4,0,0,13,9,15,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc366ad464b4a0524e25262268c41852082902),(1,p 0x2141cd1ce61b316a2e525025271e58a41842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step116784 : Forces 17 181 16 [1,6,4,0,0,13,9,0,15,8,0,12,14,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x42839a41cc366ad431692e520e25062268c41852082902),(527,p 0x42839a41cc366ad431692a520e25061e68a41852082902),(526,p 0x39ce16b588420294a)] ?_
  decide +kernel

theorem step148007 : Forces 17 181 17 [1,6,4,0,0,13,9,0,0,8,15,12,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072ccb25a0e29062678c41862083102),(4,p 0x2141cd20e61072ccae5a0e29062278c41862083102),(12,p 0x2141cd20e60e72ccae520e25062278c41852082902),(8,p 0x850734baa4a0e21061e58841842082102),(4,p 0x839c55121071a2108),(2,p 0x20e7132108162108)] ?_
  decide +kernel

theorem step148008 : Forces 17 181 17 [1,6,4,16,0,13,9,0,0,8,15,12,14,0,3,2] [] Required := by
  refine collision 1 4 11 13 26 ?_
  decide +kernel

theorem step148009 : Forces 17 181 17 [1,6,4,0,16,13,9,0,0,8,15,12,14,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x2141cd20e61072c83946d92d0714830941478e41872083902),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step169565 : Forces 17 181 18 [1,6,4,0,0,13,9,16,0,8,15,12,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step169566 : Forces 17 181 18 [1,6,4,17,0,13,9,16,0,8,15,12,14,0,3,2] [] Required := by
  refine collision 1 4 10 12 27 ?_
  decide +kernel

theorem step176463 : Forces 17 181 19 [1,6,4,0,17,13,9,16,0,8,15,12,14,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step176464 : Forces 17 181 19 [1,6,4,18,17,13,9,16,0,8,15,12,14,0,3,2] [] Required := by
  refine collision 3 5 9 12 35 ?_
  decide +kernel

theorem step176465 : Forces 17 181 19 [1,6,4,0,17,13,9,16,18,8,15,12,14,0,3,2] [] Required := by
  refine collision 8 10 11 13 26 ?_
  decide +kernel

theorem step176466 : Forces 17 181 19 [1,6,4,0,17,13,9,16,0,8,15,12,14,18,3,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step169567 : Forces 17 181 18 [1,6,4,0,17,13,9,16,0,8,15,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step176463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169568 : Forces 17 181 18 [1,6,4,0,0,13,9,16,17,8,15,12,14,0,3,2] [] Required := by
  refine collision 7 10 10 13 41 ?_
  decide +kernel

theorem step169569 : Forces 17 181 18 [1,6,4,0,0,13,9,16,0,8,15,12,14,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step148010 : Forces 17 181 17 [1,6,4,0,0,13,9,16,0,8,15,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step169565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169566⟩, step169567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148011 : Forces 17 181 17 [1,6,4,0,0,13,9,0,16,8,15,12,14,0,3,2] [] Required := by
  refine priced 9999 [(238,p 0x10a0e690730839641ca325a0e29062678e41872083902),(476,p 0x42839a41cc2e520e25062268c41852082902),(715,p 0x839c44841c5922106),(476,p 0x8420294a)] ?_
  decide +kernel

theorem step148012 : Forces 17 181 17 [1,6,4,0,0,13,9,0,0,8,15,12,14,16,3,2] [] Required := by
  refine collision 9 12 12 16 35 ?_
  decide +kernel

theorem step116785 : Forces 17 181 16 [1,6,4,0,0,13,9,0,0,8,15,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step148007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148008⟩, step148009⟩, True.intro⟩, True.intro⟩, step148010⟩, step148011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116786 : Forces 17 181 16 [1,6,4,0,0,13,9,0,0,8,0,12,14,15,3,2] [] Required := by
  refine priced 10000 [(18,p 0x84e5a8db25a0e29062689041872083902),(114,p 0x84d5a8db25a0e29062678e41872083902),(18,p 0x84d5a8cb25a0e29062678e41872083902),(246,p 0x74d5a8cae520e29062268c41862083102),(13,p 0x74d5a8cae520e25062268c41852082902),(42,p 0x6cc5a8bae4a0e21061e68a41852082902),(505,p 0x6cc5a8baa4a0e21061e58a41842082102),(41,p 0x3262d455321071a58a41842082102),(44,p 0x325ad455321071a58a41842082102),(4,p 0x325ad455321071a48841842082102),(41,p 0x325ad455321071648841842082102),(91,p 0x325ad44d121071648841842082102),(5,p 0x62d64d121071648841842082102),(986,p 0x5ad64c8420294a),(135,p 0x2d6b264210)] ?_
  decide +kernel

theorem step92224 : Forces 17 181 15 [1,6,4,0,0,13,9,0,0,8,0,12,14,0,3,2] [] Required := by
  refine splitGap ?_ step116780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116781⟩, step116782⟩, True.intro⟩, True.intro⟩, step116783⟩, step116784⟩, True.intro⟩, step116785⟩, True.intro⟩, True.intro⟩, step116786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92225 : Forces 17 181 15 [1,6,4,0,0,13,9,0,0,8,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step72344 : Forces 17 181 14 [1,6,4,0,0,13,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step92218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92219⟩, step92220⟩, True.intro⟩, True.intro⟩, step92221⟩, step92222⟩, True.intro⟩, step92223⟩, True.intro⟩, step92224⟩, step92225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92226 : Forces 17 181 15 [1,6,4,0,0,0,9,13,0,8,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step92227 : Forces 17 181 15 [1,6,4,14,0,0,9,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step92228 : Forces 17 181 15 [1,6,4,0,14,0,9,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x86141ac366ad464b4a0524e4c831468c41852082902),(477,p 0x109ad6972d6a1294873182108),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step116787 : Forces 17 181 16 [1,6,4,0,0,14,9,13,0,8,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step116788 : Forces 17 181 16 [1,6,4,15,0,14,9,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step116789 : Forces 17 181 16 [1,6,4,0,15,14,9,13,0,8,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x218506b0d9ab5192d2814938949868c41852082902),(477,p 0x84d6b4b96b5094a42108)] ?_
  decide +kernel

theorem step116790 : Forces 17 181 16 [1,6,4,0,0,14,9,13,15,8,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step116791 : Forces 17 181 16 [1,6,4,0,0,14,9,13,0,8,15,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step116792 : Forces 17 181 16 [1,6,4,0,0,14,9,13,0,8,0,12,15,0,3,2] [] Required := by
  refine priced 10000 [(926,p 0x42839a41cc366ad464b4a0524e25262268c41852082902),(185,p 0x850734c98b51525281a48841842082102),(185,p 0x3dce16b5894a4294a),(185,p 0x1ce70b5ac294a)] ?_
  decide +kernel

theorem step116793 : Forces 17 181 16 [1,6,4,0,0,14,9,13,0,8,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step92229 : Forces 17 181 15 [1,6,4,0,0,14,9,13,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116788⟩, step116789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116790⟩, True.intro⟩, step116791⟩, True.intro⟩, step116792⟩, step116793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92230 : Forces 17 181 15 [1,6,4,0,0,0,9,13,14,8,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step92231 : Forces 17 181 15 [1,6,4,0,0,0,9,13,0,8,14,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step92232 : Forces 17 181 15 [1,6,4,0,0,0,9,13,0,8,0,12,14,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x85073483986cd5a8c96940a49c9a268c41852082902),(1,p 0x85073473986cc5a8b94940949c89e58a41842082102),(1,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step92233 : Forces 17 181 15 [1,6,4,0,0,0,9,13,0,8,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step72345 : Forces 17 181 14 [1,6,4,0,0,0,9,13,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step92226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92227⟩, step92228⟩, step92229⟩, True.intro⟩, True.intro⟩, step92230⟩, True.intro⟩, step92231⟩, True.intro⟩, step92232⟩, step92233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72346 : Forces 17 181 14 [1,6,4,0,0,0,9,0,13,8,0,12,0,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d25ca41c9a268c41852082902),(477,p 0x84d6b4b96b5084207962108),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step92234 : Forces 17 181 15 [1,6,4,0,0,0,9,0,0,8,13,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad51964b41caa678c41862083102),(4,p 0x10c2835841ab1ad5195cb41caa278c41862083102),(12,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(8,p 0x4309ad61754941c89e58841842082102),(4,p 0x109ad69544841c79a2108),(2,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step92235 : Forces 17 181 15 [1,6,4,14,0,0,9,0,0,8,13,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 25 ?_
  decide +kernel

theorem step116794 : Forces 17 181 16 [1,6,4,0,14,0,9,0,0,8,13,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step116795 : Forces 17 181 16 [1,6,4,15,14,0,9,0,0,8,13,12,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 25 ?_
  decide +kernel

theorem step116796 : Forces 17 181 16 [1,6,4,0,14,15,9,0,0,8,13,12,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac83546d9310714830941488e41872083902),(527,p 0x426b5a5512107122106),(526,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step116797 : Forces 17 181 16 [1,6,4,0,14,0,9,15,0,8,13,12,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0d60d6ac6b5464b4a0524e4c831468c41852082902),(476,p 0x430a0d60d6ac6b5464b4a0524e44831468a41852082902),(477,p 0x84d6b452521cc6122106)] ?_
  decide +kernel

theorem step116798 : Forces 17 181 16 [1,6,4,0,14,0,9,0,15,8,13,12,0,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x218506b06b5635aa2e520e4c831468c41852082902),(154,p 0x218506b06b5635aa2a520e44731468a41852082902),(462,p 0x2135ad22420e1cc6122106),(307,p 0xe9ad688420318c)] ?_
  decide +kernel

theorem step116799 : Forces 17 181 16 [1,6,4,0,14,0,9,0,0,8,13,12,15,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x42839a41cc20e590728db25a0e54931478e41872083902),(714,p 0x850734baa4a0e44731458a41842082102),(358,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step116800 : Forces 17 181 16 [1,6,4,0,14,0,9,0,0,8,13,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step92236 : Forces 17 181 15 [1,6,4,0,14,0,9,0,0,8,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step116794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116795⟩, True.intro⟩, step116796⟩, True.intro⟩, step116797⟩, step116798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116799⟩, step116800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92237 : Forces 17 181 15 [1,6,4,0,0,14,9,0,0,8,13,12,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(476,p 0x42d9ad61544841c6922106),(477,p 0x42d9ad61544841c5922106)] ?_
  decide +kernel

theorem step92238 : Forces 17 181 15 [1,6,4,0,0,0,9,14,0,8,13,12,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x86141ac1ad58d6a8c96940a49c9a268c41852082902),(834,p 0x426b5a29291e5922106),(833,p 0x35ad1a294a)] ?_
  decide +kernel

theorem step92239 : Forces 17 181 15 [1,6,4,0,0,0,9,0,14,8,13,12,0,0,3,2] [] Required := by
  refine priced 10004 [(290,p 0x86141ac20d5906a86b5264c41caa678e41872083902),(290,p 0x430a0d60d6ac6b545ca41c9a268c41852082902),(145,p 0x430a0d60d6ac6b545ca41c9a268a41852082902),(579,p 0x109ad69121071e5922106),(145,p 0x6b5a21081a294a)] ?_
  decide +kernel

theorem step92240 : Forces 17 181 15 [1,6,4,0,0,0,9,0,0,8,13,12,14,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x850734839841cb20e51b64b41caa678e41872083902),(357,p 0x2141cd1ce61754941c89e58a41842082102),(357,p 0x10a0e69754941c89e58a41842082102),(358,p 0x1321081a294a)] ?_
  decide +kernel

theorem step92241 : Forces 17 181 15 [1,6,4,0,0,0,9,0,0,8,13,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c84206962108)] ?_
  decide +kernel

theorem step72347 : Forces 17 181 14 [1,6,4,0,0,0,9,0,0,8,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step92234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92235⟩, step92236⟩, step92237⟩, True.intro⟩, step92238⟩, step92239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92240⟩, step92241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72348 : Forces 17 181 14 [1,6,4,0,0,0,9,0,0,8,0,12,13,0,3,2] [] Required := by
  refine priced 10003 [(109,p 0x10a0e6907310a0b51b64b41caa678e41872083902),(434,p 0x10a0e690730d9ab5195ca41c9a268c41852082902),(327,p 0x10a0e690730d9ab51754a41c89e58a41852082902),(217,p 0x10a0e68e730d98b51754941c89e58a41842082102),(435,p 0x16b59321081a294a),(108,p 0x16b588420318c)] ?_
  decide +kernel

theorem step72349 : Forces 17 181 14 [1,6,4,0,0,0,9,0,0,8,0,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step54092 : Forces 17 181 13 [1,6,4,0,0,0,9,0,0,8,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step72341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72342⟩, step72343⟩, step72344⟩, True.intro⟩, step72345⟩, step72346⟩, True.intro⟩, step72347⟩, True.intro⟩, step72348⟩, step72349⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
