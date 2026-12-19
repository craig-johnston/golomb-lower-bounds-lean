import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91810 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,12,13,9,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad51964b41caa678c41862083102),(4,p 0x10c2835841ab1ad5195cb41caa278c41862083102),(12,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(8,p 0x4309ad61754941c89e58841842082102),(4,p 0x109ad69544841c79a2108),(2,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step91811 : Forces 17 181 15 [1,6,4,14,0,0,8,0,0,12,13,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step116157 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,12,13,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step116158 : Forces 17 181 16 [1,6,4,15,14,0,8,0,0,12,13,9,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step116159 : Forces 17 181 16 [1,6,4,0,14,15,8,0,0,12,13,9,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac83546d9310714830941488e41872083902),(527,p 0x426b5a5512107122106),(526,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step147293 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,12,13,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step147294 : Forces 17 181 17 [1,6,4,16,14,0,8,15,0,12,13,9,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step169080 : Forces 17 181 18 [1,6,4,0,14,16,8,15,0,12,13,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step169081 : Forces 17 181 18 [1,6,4,17,14,16,8,15,0,12,13,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad519312816938a4984a4a),(4,p 0x86141ac20d58d6a8c96940b49c524c),(12,p 0x86141ac1cd58d6a8c96940a49c4a4c),(8,p 0x10c26b585ca4a04a4e),(4,p 0x84d6b45252),(2,p 0x84d6b44a52)] ?_
  decide +kernel

theorem step176351 : Forces 17 181 19 [1,6,4,0,14,16,8,15,17,12,13,9,0,0,3,2] [18] Required := by
  refine priced 282 [(8,p 0x86141ac20d58d6a878c41862083102),(12,p 0x86141ac1cd58d6a878c41852082902),(8,p 0x2184d6b058841842082102),(6,p 0x84d6b42108)] ?_
  decide +kernel

theorem step176352 : Forces 17 181 19 [1,6,4,18,14,16,8,15,17,12,13,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 22 ?_
  decide +kernel

theorem step176353 : Forces 17 181 19 [1,6,4,0,14,16,8,15,17,12,13,9,18,0,3,2] [] Required := by
  refine collision 6 9 10 13 40 ?_
  decide +kernel

theorem step176354 : Forces 17 181 19 [1,6,4,0,14,16,8,15,17,12,13,9,0,18,3,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step169082 : Forces 17 181 18 [1,6,4,0,14,16,8,15,17,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step176351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176353⟩, step176354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169083 : Forces 17 181 18 [1,6,4,0,14,16,8,15,0,12,13,9,17,0,3,2] [] Required := by
  refine collision 5 8 10 13 39 ?_
  decide +kernel

theorem step169084 : Forces 17 181 18 [1,6,4,0,14,16,8,15,0,12,13,9,0,17,3,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step147295 : Forces 17 181 17 [1,6,4,0,14,16,8,15,0,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169083⟩, step169084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169085 : Forces 17 181 18 [1,6,4,0,14,0,8,15,16,12,13,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169086 : Forces 17 181 18 [1,6,4,17,14,0,8,15,16,12,13,9,0,0,3,2] [] Required := by
  refine collision 1 5 8 11 41 ?_
  decide +kernel

theorem step169087 : Forces 17 181 18 [1,6,4,0,14,17,8,15,16,12,13,9,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step169088 : Forces 17 181 18 [1,6,4,0,14,0,8,15,16,12,13,9,17,0,3,2] [] Required := by
  refine collision 6 9 10 13 39 ?_
  decide +kernel

theorem step169089 : Forces 17 181 18 [1,6,4,0,14,0,8,15,16,12,13,9,0,17,3,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step147296 : Forces 17 181 17 [1,6,4,0,14,0,8,15,16,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169086⟩, True.intro⟩, step169087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169088⟩, step169089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147297 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,12,13,9,16,0,3,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step147298 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,12,13,9,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step116160 : Forces 17 181 16 [1,6,4,0,14,0,8,15,0,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147294⟩, True.intro⟩, step147295⟩, True.intro⟩, True.intro⟩, step147296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147297⟩, step147298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147299 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,12,13,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147300 : Forces 17 181 17 [1,6,4,16,14,0,8,0,15,12,13,9,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step147301 : Forces 17 181 17 [1,6,4,0,14,16,8,0,15,12,13,9,0,0,3,2] [] Required := by
  refine priced 10006 [(556,p 0x218506b083563daa1ad499310714830941478e41872083902),(555,p 0x42d9ad6112107122106),(556,p 0xe7384210)] ?_
  decide +kernel

theorem step169090 : Forces 17 181 18 [1,6,4,0,14,0,8,16,15,12,13,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169091 : Forces 17 181 18 [1,6,4,17,14,0,8,16,15,12,13,9,0,0,3,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step169092 : Forces 17 181 18 [1,6,4,0,14,17,8,16,15,12,13,9,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step169093 : Forces 17 181 18 [1,6,4,0,14,0,8,16,15,12,13,9,17,0,3,2] [] Required := by
  refine collision 6 9 10 13 39 ?_
  decide +kernel

theorem step169094 : Forces 17 181 18 [1,6,4,0,14,0,8,16,15,12,13,9,0,17,3,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step147302 : Forces 17 181 17 [1,6,4,0,14,0,8,16,15,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169091⟩, True.intro⟩, step169092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169093⟩, step169094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147303 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,12,13,9,16,0,3,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step147304 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,12,13,9,0,16,3,2] [] Required := by
  refine priced 10 [(1,p 0x42835835ab2a520e44731458a41852082902),(1,p 0x35ad22420e1cc6122106),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step116161 : Forces 17 181 16 [1,6,4,0,14,0,8,0,15,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147300⟩, True.intro⟩, step147301⟩, True.intro⟩, step147302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147303⟩, step147304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116162 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,12,13,9,15,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x10a0e690730caa520e44831468c41852082902),(1,p 0x7b9c4c8420318c),(3,p 0x4c8420318c)] ?_
  decide +kernel

theorem step116163 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,12,13,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step91812 : Forces 17 181 15 [1,6,4,0,14,0,8,0,0,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116158⟩, True.intro⟩, step116159⟩, True.intro⟩, step116160⟩, step116161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116162⟩, step116163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91813 : Forces 17 181 15 [1,6,4,0,0,14,8,0,0,12,13,9,0,0,3,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step91814 : Forces 17 181 15 [1,6,4,0,0,0,8,14,0,12,13,9,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step91815 : Forces 17 181 15 [1,6,4,0,0,0,8,0,14,12,13,9,0,0,3,2] [] Required := by
  refine priced 10003 [(313,p 0x86141ac20d58f6a86b5264c41caa678e41872083902),(312,p 0x430a0d60d6ac6b545ca41c9a268c41852082902),(312,p 0x42d9ad61321071e5922106),(625,p 0x42d9ad61121071e5922106)] ?_
  decide +kernel

theorem step91816 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,12,13,9,14,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x850734839841cb20e51b64b41caa678e41872083902),(357,p 0x2141cd1ce61754941c89e58a41842082102),(357,p 0x10a0e69754941c89e58a41842082102),(358,p 0x1321081a294a)] ?_
  decide +kernel

theorem step91817 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,12,13,9,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c84206962108)] ?_
  decide +kernel

theorem step72140 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,12,13,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step91810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91811⟩, step91812⟩, step91813⟩, True.intro⟩, step91814⟩, step91815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91816⟩, step91817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72141 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,12,0,9,13,0,3,2] [] Required := by
  refine priced 10003 [(109,p 0x10a0e6907310a0b51b64b41caa678e41872083902),(434,p 0x10a0e690730d9ab5195ca41c9a268c41852082902),(327,p 0x10a0e690730d9ab51754a41c89e58a41852082902),(217,p 0x10a0e68e730d98b51754941c89e58a41842082102),(435,p 0x16b59321081a294a),(108,p 0x16b588420318c)] ?_
  decide +kernel

theorem step72142 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,12,0,9,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step72143 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,0,12,9,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b083566d964b41caa678c41862083102),(4,p 0x218506b083566d95cb41caa278c41862083102),(12,p 0x218506b073566d95ca41c9a278c41852082902),(8,p 0x10c26b5865754941c89e58841842082102),(4,p 0x426b5a5d544841c79a2108),(2,p 0x109ad6954c84206962108)] ?_
  decide +kernel

theorem step72144 : Forces 17 181 14 [1,6,4,13,0,0,8,0,0,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835839ab36cae520e4d11ca40c51852882942),(769,p 0x42d9ad61755321071e314a)] ?_
  decide +kernel

theorem step91818 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,0,12,9,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36cb25a0e54931478c41862083102),(4,p 0x10c2835841ab36cae5a0e54831478c41862083102),(12,p 0x10c2835839ab36cae520e4c831478c41852082902),(8,p 0x86135ac32baa4a0e44731458841842082102),(4,p 0x2135ad2eaa2420e3c63142108),(2,p 0x2135ad2a99084063182108)] ?_
  decide +kernel

theorem step91819 : Forces 17 181 15 [1,6,4,14,13,0,8,0,0,0,12,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b6592d072a498a1cc40c61863083182),(4,p 0x86141ac20d59b6572d072a418a1cc40c61863083182),(12,p 0x218506b073566d95ca41c99062873103186),(8,p 0x4309ad6195d5250722398a),(4,p 0x109ad69755121071e318a),(2,p 0x109ad6954c8420318c)] ?_
  decide +kernel

theorem step91820 : Forces 17 181 15 [1,6,4,0,13,14,8,0,0,0,12,9,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x86141ac20d59b6572d0712830841478e41862083102),(666,p 0x109ad6954c84202108),(2000,p 0xaa64210)] ?_
  decide +kernel

theorem step116164 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,0,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b64c4a05a4e54931478c41862083102),(4,p 0x86141ac20d59b64b4a05a4e54831478c41862083102),(12,p 0x86141ac1cd59b64b4a0524e4c831478c41852082902),(8,p 0x4309ad6195ca4a04a4e44731458841842082102),(4,p 0x2135ad2e52523c63142108),(2,p 0x84d6b4a9294863182108)] ?_
  decide +kernel

theorem step116165 : Forces 17 181 16 [1,6,4,15,13,0,8,14,0,0,12,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acdb262502d272a498a1cc40c61863083182),(4,p 0x430a0d6106acdb25a502d272a418a1cc40c61863083182),(12,p 0x10c2835839ab36c96940a49c99062873103186),(8,p 0x2184d6b0cae5250252722398a),(4,p 0x109ad69729291e318a),(2,p 0x426b5a5494a4318c)] ?_
  decide +kernel

theorem step116166 : Forces 17 181 16 [1,6,4,0,13,15,8,14,0,0,12,9,0,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0x430a0d6106acdb662502d2714930949488e41872083902),(322,p 0x218506b073566d92d2814938949878c41852082902),(968,p 0x426b5a5494a42108),(968,p 0x35ad2a4a52)] ?_
  decide +kernel

theorem step116167 : Forces 17 181 16 [1,6,4,0,13,0,8,14,15,0,12,9,0,0,3,2] [] Required := by
  refine priced 137 [(8,p 0x430a0d6106acd98a48c5205a8e4c931478e41862083102),(2,p 0x430a0d6106acd98a48b520528e4c831468c41852082902),(5,p 0x2135ad14a5063182108),(2,p 0xe9ad68a528318c)] ?_
  decide +kernel

theorem step147305 : Forces 17 181 17 [1,6,4,0,13,0,8,14,0,15,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step147306 : Forces 17 181 17 [1,6,4,16,13,0,8,14,0,15,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step147307 : Forces 17 181 17 [1,6,4,0,13,16,8,14,0,15,12,9,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x10c2835841ab1ad5192d2814938949878e41862083102),(172,p 0x109ad6894a42108),(345,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step169095 : Forces 17 181 18 [1,6,4,0,13,0,8,14,16,15,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169096 : Forces 17 181 18 [1,6,4,17,13,0,8,14,16,15,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169097 : Forces 17 181 18 [1,6,4,0,13,17,8,14,16,15,12,9,0,0,3,2] [] Required := by
  refine collision 4 8 8 12 52 ?_
  decide +kernel

theorem step169098 : Forces 17 181 18 [1,6,4,0,13,0,8,14,16,15,12,9,17,0,3,2] [] Required := by
  refine collision 6 9 10 13 38 ?_
  decide +kernel

theorem step169099 : Forces 17 181 18 [1,6,4,0,13,0,8,14,16,15,12,9,0,17,3,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step147308 : Forces 17 181 17 [1,6,4,0,13,0,8,14,16,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169096⟩, True.intro⟩, step169097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169098⟩, step169099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147309 : Forces 17 181 17 [1,6,4,0,13,0,8,14,0,15,12,9,16,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x10a0e690730739664b4a0524e4c831478c41852082902),(1,p 0x10a0e690730739664b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step147310 : Forces 17 181 17 [1,6,4,0,13,0,8,14,0,15,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116168 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147306⟩, True.intro⟩, step147307⟩, True.intro⟩, True.intro⟩, step147308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147309⟩, step147310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116169 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,0,12,9,15,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a41cc1ee59b64b4a0524e4c831478c41852082902),(476,p 0x42839a41cc1ce59b64b4a0524e4c831468c41852082902),(477,p 0x5494a4318c)] ?_
  decide +kernel

theorem step116170 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,0,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4a9294863182108)] ?_
  decide +kernel

theorem step91821 : Forces 17 181 15 [1,6,4,0,13,0,8,14,0,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116165⟩, True.intro⟩, step116166⟩, True.intro⟩, True.intro⟩, step116167⟩, step116168⟩, True.intro⟩, True.intro⟩, step116169⟩, step116170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116171 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,0,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step116172 : Forces 17 181 16 [1,6,4,15,13,0,8,0,14,0,12,9,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step116173 : Forces 17 181 16 [1,6,4,0,13,15,8,0,14,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(588,p 0x2135ad14a5084202108),(1177,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step116174 : Forces 17 181 16 [1,6,4,0,13,0,8,15,14,0,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(408,p 0x430a0d6106acd98a48c5205a8e4c931478e41862083102),(408,p 0x430a0d60e6acd98a48b520528e4c831468c41852082902),(204,p 0x2135ad14a5063182108),(409,p 0x1ce70a528318c)] ?_
  decide +kernel

theorem step147311 : Forces 17 181 17 [1,6,4,0,13,0,8,0,14,15,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147312 : Forces 17 181 17 [1,6,4,16,13,0,8,0,14,15,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step147313 : Forces 17 181 17 [1,6,4,0,13,16,8,0,14,15,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 29 ?_
  decide +kernel

theorem step169100 : Forces 17 181 18 [1,6,4,0,13,0,8,16,14,15,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169101 : Forces 17 181 18 [1,6,4,17,13,0,8,16,14,15,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169102 : Forces 17 181 18 [1,6,4,0,13,17,8,16,14,15,12,9,0,0,3,2] [] Required := by
  refine collision 5 8 8 11 41 ?_
  decide +kernel

theorem step169103 : Forces 17 181 18 [1,6,4,0,13,0,8,16,14,15,12,9,17,0,3,2] [] Required := by
  refine collision 6 9 10 13 38 ?_
  decide +kernel

theorem step169104 : Forces 17 181 18 [1,6,4,0,13,0,8,16,14,15,12,9,0,17,3,2] [] Required := by
  refine priced 16 [(1,p 0x8506b06b5644731458a41852082902),(1,p 0x84e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step147314 : Forces 17 181 17 [1,6,4,0,13,0,8,16,14,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169101⟩, True.intro⟩, step169102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169103⟩, step169104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147315 : Forces 17 181 17 [1,6,4,0,13,0,8,0,14,15,12,9,16,0,3,2] [] Required := by
  refine priced 9998 [(577,p 0x850734839841cb325a0e4c831478e41862083102),(192,p 0x850734839841cb2e520e4c831468c41852082902),(769,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step147316 : Forces 17 181 17 [1,6,4,0,13,0,8,0,14,15,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116175 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,15,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147312⟩, True.intro⟩, step147313⟩, True.intro⟩, step147314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147315⟩, step147316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116176 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,0,12,9,15,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x42839a41cc20e59d3549325a0e54931478e41862083102),(285,p 0x42839a41cc20e59b31492e520e4c831478c41852082902),(286,p 0x42839a41cc1ce59b31492e520e4c831468c41852082902)] ?_
  decide +kernel

theorem step116177 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,0,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step91822 : Forces 17 181 15 [1,6,4,0,13,0,8,0,14,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116172⟩, True.intro⟩, step116173⟩, True.intro⟩, step116174⟩, True.intro⟩, step116175⟩, True.intro⟩, True.intro⟩, step116176⟩, step116177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116178 : Forces 17 181 16 [1,6,4,0,13,0,8,0,0,14,12,9,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step116179 : Forces 17 181 16 [1,6,4,15,13,0,8,0,0,14,12,9,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 26 ?_
  decide +kernel

theorem step116180 : Forces 17 181 16 [1,6,4,0,13,15,8,0,0,14,12,9,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac83546d9310714830941488e41872083902),(527,p 0x426b5a5512107122106),(526,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step147317 : Forces 17 181 17 [1,6,4,0,13,0,8,15,0,14,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step147318 : Forces 17 181 17 [1,6,4,16,13,0,8,15,0,14,12,9,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step147319 : Forces 17 181 17 [1,6,4,0,13,16,8,15,0,14,12,9,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x10c2835841ab1ad5192d2814938949878e41862083102),(172,p 0x109ad6894a42108),(345,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step169105 : Forces 17 181 18 [1,6,4,0,13,0,8,15,16,14,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169106 : Forces 17 181 18 [1,6,4,17,13,0,8,15,16,14,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169107 : Forces 17 181 18 [1,6,4,0,13,17,8,15,16,14,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 30 ?_
  decide +kernel

theorem step169108 : Forces 17 181 18 [1,6,4,0,13,0,8,15,16,14,12,9,17,0,3,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step169109 : Forces 17 181 18 [1,6,4,0,13,0,8,15,16,14,12,9,0,17,3,2] [] Required := by
  refine priced 16 [(1,p 0x8506b06b5644731458a41852082902),(1,p 0x84e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step147320 : Forces 17 181 17 [1,6,4,0,13,0,8,15,16,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169106⟩, True.intro⟩, step169107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169108⟩, step169109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147321 : Forces 17 181 17 [1,6,4,0,13,0,8,15,0,14,12,9,16,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x10a0e690730739664b4a0524e4c831478c41852082902),(1,p 0x10a0e690730739664b4a0524e4c831468a41852082902)] ?_
  decide +kernel

theorem step147322 : Forces 17 181 17 [1,6,4,0,13,0,8,15,0,14,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116181 : Forces 17 181 16 [1,6,4,0,13,0,8,15,0,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147318⟩, True.intro⟩, step147319⟩, True.intro⟩, True.intro⟩, step147320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147321⟩, step147322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147323 : Forces 17 181 17 [1,6,4,0,13,0,8,0,15,14,12,9,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147324 : Forces 17 181 17 [1,6,4,16,13,0,8,0,15,14,12,9,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step147325 : Forces 17 181 17 [1,6,4,0,13,16,8,0,15,14,12,9,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 29 ?_
  decide +kernel

theorem step169110 : Forces 17 181 18 [1,6,4,0,13,0,8,16,15,14,12,9,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step169111 : Forces 17 181 18 [1,6,4,17,13,0,8,16,15,14,12,9,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step169112 : Forces 17 181 18 [1,6,4,0,13,17,8,16,15,14,12,9,0,0,3,2] [] Required := by
  refine collision 5 8 8 11 41 ?_
  decide +kernel

theorem step169113 : Forces 17 181 18 [1,6,4,0,13,0,8,16,15,14,12,9,17,0,3,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step169114 : Forces 17 181 18 [1,6,4,0,13,0,8,16,15,14,12,9,0,17,3,2] [] Required := by
  refine priced 16 [(1,p 0x8506b06b5644731458a41852082902),(1,p 0x84e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step147326 : Forces 17 181 17 [1,6,4,0,13,0,8,16,15,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step169110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169111⟩, True.intro⟩, step169112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169113⟩, step169114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147327 : Forces 17 181 17 [1,6,4,0,13,0,8,0,15,14,12,9,16,0,3,2] [] Required := by
  refine priced 9998 [(577,p 0x850734839841cb325a0e4c831478e41862083102),(192,p 0x850734839841cb2e520e4c831468c41852082902),(769,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step147328 : Forces 17 181 17 [1,6,4,0,13,0,8,0,15,14,12,9,0,16,3,2] [] Required := by
  refine collision 10 12 13 16 21 ?_
  decide +kernel

theorem step116182 : Forces 17 181 16 [1,6,4,0,13,0,8,0,15,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147324⟩, True.intro⟩, step147325⟩, True.intro⟩, step147326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147327⟩, step147328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116183 : Forces 17 181 16 [1,6,4,0,13,0,8,0,0,14,12,9,15,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x10a0e690730caa520e44831468c41852082902),(1,p 0x7b9c4c8420318c),(3,p 0x4c8420318c)] ?_
  decide +kernel

theorem step116184 : Forces 17 181 16 [1,6,4,0,13,0,8,0,0,14,12,9,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step91823 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,14,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step116178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116179⟩, True.intro⟩, step116180⟩, True.intro⟩, step116181⟩, step116182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116183⟩, step116184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91824 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,0,12,9,14,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x850734839839cb36cae520e4c831478c41852082902),(1,p 0x1ce7154c8420318c)] ?_
  decide +kernel

theorem step91825 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,0,12,9,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2a99084063182108)] ?_
  decide +kernel

theorem step72145 : Forces 17 181 14 [1,6,4,0,13,0,8,0,0,0,12,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step91818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91819⟩, True.intro⟩, step91820⟩, True.intro⟩, step91821⟩, step91822⟩, step91823⟩, True.intro⟩, True.intro⟩, step91824⟩, step91825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72146 : Forces 17 181 14 [1,6,4,0,0,13,8,0,0,0,12,9,0,0,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step72147 : Forces 17 181 14 [1,6,4,0,0,0,8,13,0,0,12,9,0,0,3,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

end Pure17L181
