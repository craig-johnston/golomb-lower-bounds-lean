import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87938 : Forces 17 181 15 [1,3,0,0,0,8,0,0,12,10,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87939 : Forces 17 181 15 [1,3,14,0,0,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step108555 : Forces 17 181 16 [1,3,0,14,0,8,0,0,12,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step108556 : Forces 17 181 16 [1,3,15,14,0,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c294a)] ?_
  decide +kernel

theorem step108557 : Forces 17 181 16 [1,3,0,14,15,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step136847 : Forces 17 181 17 [1,3,0,14,0,8,15,0,12,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136848 : Forces 17 181 17 [1,3,16,14,0,8,15,0,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d692a420e21061e3148),(2857,p 0x16b588420294a)] ?_
  decide +kernel

theorem step136849 : Forces 17 181 17 [1,3,0,14,16,8,15,0,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b109ab50c5a4b94838a418420a34618830c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step161059 : Forces 17 181 18 [1,3,0,14,0,8,15,16,12,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161060 : Forces 17 181 18 [1,3,17,14,0,8,15,16,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 31 ?_
  decide +kernel

theorem step161061 : Forces 17 181 18 [1,3,0,14,17,8,15,16,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step161062 : Forces 17 181 18 [1,3,0,14,0,8,15,16,12,10,17,9,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step161063 : Forces 17 181 18 [1,3,0,14,0,8,15,16,12,10,0,9,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step136850 : Forces 17 181 17 [1,3,0,14,0,8,15,16,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161060⟩, True.intro⟩, step161061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161062⟩, True.intro⟩, step161063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136851 : Forces 17 181 17 [1,3,0,14,0,8,15,0,12,10,16,9,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x8506b0835635aa32520e290622394834618830c2),(476,p 0x2141ac2a4a0e21061e314824418820c2),(1429,p 0x10840529418c6)] ?_
  decide +kernel

theorem step136852 : Forces 17 181 17 [1,3,0,14,0,8,15,0,12,10,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step108558 : Forces 17 181 16 [1,3,0,14,0,8,15,0,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136848⟩, True.intro⟩, step136849⟩, True.intro⟩, True.intro⟩, step136850⟩, True.intro⟩, True.intro⟩, step136851⟩, True.intro⟩, step136852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108559 : Forces 17 181 16 [1,3,0,14,0,8,0,15,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x2141ac426ad4316918b41528e622394834618830c2),(1,p 0x109ed619316a16b49320e61e314824418820c2),(2,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step108560 : Forces 17 181 16 [1,3,0,14,0,8,0,0,12,10,15,9,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735465528e622394834618830c2),(715,p 0x88e738529418c6),(714,p 0x44739c18c6)] ?_
  decide +kernel

theorem step108561 : Forces 17 181 16 [1,3,0,14,0,8,0,0,12,10,0,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step87940 : Forces 17 181 15 [1,3,0,14,0,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108556⟩, True.intro⟩, step108557⟩, True.intro⟩, step108558⟩, step108559⟩, True.intro⟩, True.intro⟩, step108560⟩, True.intro⟩, step108561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87941 : Forces 17 181 15 [1,3,0,0,14,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step87942 : Forces 17 181 15 [1,3,0,0,0,8,14,0,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step108562 : Forces 17 181 16 [1,3,0,0,0,8,0,14,12,10,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108563 : Forces 17 181 16 [1,3,15,0,0,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step136853 : Forces 17 181 17 [1,3,0,15,0,8,0,14,12,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136854 : Forces 17 181 17 [1,3,16,15,0,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x109ed619316a16b49320e61e3148),(769,p 0x109cd619316a16b49120e61a3148),(2308,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step136855 : Forces 17 181 17 [1,3,0,15,16,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step161064 : Forces 17 181 18 [1,3,0,15,0,8,16,14,12,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161065 : Forces 17 181 18 [1,3,17,15,0,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 36 ?_
  decide +kernel

theorem step173471 : Forces 17 181 19 [1,3,0,15,17,8,16,14,12,10,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173472 : Forces 17 181 19 [1,3,18,15,17,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step173473 : Forces 17 181 19 [1,3,0,15,17,8,16,14,12,10,18,9,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 40 ?_
  decide +kernel

theorem step173474 : Forces 17 181 19 [1,3,0,15,17,8,16,14,12,10,0,9,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step161066 : Forces 17 181 18 [1,3,0,15,17,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173473⟩, True.intro⟩, step173474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161067 : Forces 17 181 18 [1,3,0,15,0,8,16,14,12,10,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161068 : Forces 17 181 18 [1,3,0,15,0,8,16,14,12,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136856 : Forces 17 181 17 [1,3,0,15,0,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161065⟩, True.intro⟩, step161066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161067⟩, True.intro⟩, step161068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136857 : Forces 17 181 17 [1,3,0,15,0,8,0,14,12,10,16,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step136858 : Forces 17 181 17 [1,3,0,15,0,8,0,14,12,10,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step108564 : Forces 17 181 16 [1,3,0,15,0,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136854⟩, True.intro⟩, step136855⟩, True.intro⟩, step136856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136857⟩, True.intro⟩, step136858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136859 : Forces 17 181 17 [1,3,0,0,15,8,0,14,12,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136860 : Forces 17 181 17 [1,3,16,0,15,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(454,p 0x8506b0c98b50b5a4990730739468841842082102),(1364,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step136861 : Forces 17 181 17 [1,3,0,16,15,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step161069 : Forces 17 181 18 [1,3,0,0,15,8,16,14,12,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step173475 : Forces 17 181 19 [1,3,17,0,15,8,16,14,12,10,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173476 : Forces 17 181 19 [1,3,17,18,15,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 5 5 9 50 ?_
  decide +kernel

theorem step177105 : Forces 17 181 20 [1,3,17,0,15,8,16,14,12,10,18,9,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177106 : Forces 17 181 20 [1,3,17,19,15,8,16,14,12,10,18,9,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 40 ?_
  decide +kernel

theorem step177107 : Forces 17 181 20 [1,3,17,0,15,8,16,14,12,10,18,9,19,6,5,2] [] Required := by
  refine collision 6 8 12 15 30 ?_
  decide +kernel

theorem step173477 : Forces 17 181 19 [1,3,17,0,15,8,16,14,12,10,18,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step177105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173478 : Forces 17 181 19 [1,3,17,0,15,8,16,14,12,10,0,9,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step161070 : Forces 17 181 18 [1,3,17,0,15,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173477⟩, True.intro⟩, step173478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161071 : Forces 17 181 18 [1,3,0,17,15,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b109ab50c5a462d034618830c2)] ?_
  decide +kernel

theorem step161072 : Forces 17 181 18 [1,3,0,0,15,8,16,14,12,10,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161073 : Forces 17 181 18 [1,3,0,0,15,8,16,14,12,10,0,9,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136862 : Forces 17 181 17 [1,3,0,0,15,8,16,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161070⟩, step161071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161072⟩, True.intro⟩, step161073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136863 : Forces 17 181 17 [1,3,0,0,15,8,0,14,12,10,16,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step136864 : Forces 17 181 17 [1,3,0,0,15,8,0,14,12,10,0,9,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step108565 : Forces 17 181 16 [1,3,0,0,15,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136860⟩, step136861⟩, True.intro⟩, True.intro⟩, step136862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136863⟩, True.intro⟩, step136864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136865 : Forces 17 181 17 [1,3,0,0,0,8,15,14,12,10,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136866 : Forces 17 181 17 [1,3,16,0,0,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x2141ac3262d42d691e68841842082102),(589,p 0x1ad6992d6a1a2108),(2353,p 0x2d6b162108)] ?_
  decide +kernel

theorem step161074 : Forces 17 181 18 [1,3,0,16,0,8,15,14,12,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step161075 : Forces 17 181 18 [1,3,17,16,0,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 36 ?_
  decide +kernel

theorem step161076 : Forces 17 181 18 [1,3,0,16,17,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step161077 : Forces 17 181 18 [1,3,0,16,0,8,15,14,12,10,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161078 : Forces 17 181 18 [1,3,0,16,0,8,15,14,12,10,0,9,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136867 : Forces 17 181 17 [1,3,0,16,0,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161075⟩, True.intro⟩, step161076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161077⟩, True.intro⟩, step161078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161079 : Forces 17 181 18 [1,3,0,0,16,8,15,14,12,10,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step173479 : Forces 17 181 19 [1,3,17,0,16,8,15,14,12,10,0,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step173480 : Forces 17 181 19 [1,3,17,18,16,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 51 ?_
  decide +kernel

theorem step173481 : Forces 17 181 19 [1,3,17,0,16,8,15,14,12,10,18,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step173482 : Forces 17 181 19 [1,3,17,0,16,8,15,14,12,10,0,9,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step161080 : Forces 17 181 18 [1,3,17,0,16,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step173479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173481⟩, True.intro⟩, step173482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161081 : Forces 17 181 18 [1,3,0,17,16,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step161082 : Forces 17 181 18 [1,3,0,0,16,8,15,14,12,10,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step161083 : Forces 17 181 18 [1,3,0,0,16,8,15,14,12,10,0,9,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136868 : Forces 17 181 17 [1,3,0,0,16,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step161079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161080⟩, step161081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161082⟩, True.intro⟩, step161083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136869 : Forces 17 181 17 [1,3,0,0,0,8,15,14,12,10,16,9,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step136870 : Forces 17 181 17 [1,3,0,0,0,8,15,14,12,10,0,9,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step108566 : Forces 17 181 16 [1,3,0,0,0,8,15,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136866⟩, step136867⟩, step136868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136869⟩, True.intro⟩, step136870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108567 : Forces 17 181 16 [1,3,0,0,0,8,0,14,12,10,15,9,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x8506b0835639aa2e51cc44f34618830c2),(344,p 0x35ad2239cc3491c318818c2),(345,p 0x739c59218c6),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step108568 : Forces 17 181 16 [1,3,0,0,0,8,0,14,12,10,0,9,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step87943 : Forces 17 181 15 [1,3,0,0,0,8,0,14,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108563⟩, step108564⟩, step108565⟩, True.intro⟩, step108566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108567⟩, True.intro⟩, step108568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87944 : Forces 17 181 15 [1,3,0,0,0,8,0,0,12,10,14,9,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d58e6a8caa51cc44f34618830c2),(263,p 0x10a0d60d6acaa649cc3cd24418820c2),(264,p 0xd6b499e39cc3491c318818c2),(1315,p 0x44739c59218c6)] ?_
  decide +kernel

theorem step87945 : Forces 17 181 15 [1,3,0,0,0,8,0,0,12,10,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71371 : Forces 17 181 14 [1,3,0,0,0,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step87938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87939⟩, step87940⟩, step87941⟩, True.intro⟩, step87942⟩, step87943⟩, True.intro⟩, True.intro⟩, step87944⟩, True.intro⟩, step87945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52556 : Forces 17 181 13 [1,3,0,0,0,8,0,0,12,10,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71371
  decide +kernel

theorem step52557 : Forces 17 181 13 [1,3,0,0,0,8,0,0,0,10,12,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc44f34618830c2),(666,p 0x2a89e39cc2c91c318818c2),(667,p 0x111ce7162108)] ?_
  decide +kernel

theorem step52558 : Forces 17 181 13 [1,3,0,0,0,8,0,0,0,10,0,9,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11701 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,10,9,0,6,5,2] [] Required := by
  refine priced 9998 [(51,p 0x10a0d6106ad0b2cae51cc4d134618830c2),(153,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(102,p 0x10a0d6106acdb2cae51cc4cf34618830c2),(153,p 0x10a0d6106acdb2cae51cc44f34618830c2),(230,p 0x10a0d6106acdb2bae51cc44f34618830c2),(25,p 0x10a0d6106acdb2baa49cc44f34518828c2),(408,p 0xd6b4aa689e39cc2c91c318818c2),(256,p 0x154d11ce71218c6),(51,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step11702 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,0,9,10,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db2cae51cc4cf34618830c2),(4,p 0x42db2bae51cc44f34618830c2),(12,p 0x3adb2baa49cc44f34518828c2),(8,p 0x32caeaa641cc3cb24418820c2),(4,p 0x32baa8a239cc3491c318818c2),(2,p 0xbaa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3991 : Forces 17 181 10 [1,3,0,0,0,8,0,0,0,0,0,0,9,6,5,2] [] Required := by
  refine priced 10000 [(135,p 0x10c2db2bae51cc4cf34618830c2),(336,p 0x10c2db2bae51cc44f34618830c2),(135,p 0x10c2db2baa51cc44f34618830c2),(135,p 0x10b6caeaa649cc3cd24418820c2),(67,p 0xdb2caeaa641cc3cb24418820c2),(135,p 0xdb2baeaa641cc3cb24418820c2),(67,p 0xcb2baaaa239cc34b1c318818c2),(67,p 0xcb2baa8a239cc3491c318818c2),(68,p 0xcaebaa89e39cc3491c318818c2),(33,p 0x32baa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step3992 : Forces 17 181 10 [1,3,0,0,0,0,8,0,0,0,0,0,0,6,5,2] [9] Required := by
  refine priced 282 [(4,p 0x430c2db2c9683954cf34618830c2),(4,p 0x430c2db2b96839544f34618830c2),(12,p 0x430badb2b94839344f34518828c2),(8,p 0x42db2caea9283913cb24418820c2),(4,p 0x36cb2baa890838f3491c318818c2),(2,p 0xdb2baa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3993 : Forces 17 181 10 [1,3,9,0,0,0,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 13 16 13 ?_
  decide +kernel

theorem step11703 : Forces 17 181 11 [1,3,0,9,0,0,8,0,0,0,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x218616d964b41caa6394834618830c2),(4,p 0x218616d95cb41caa2394834618830c2),(12,p 0x2185d6d95ca41c9a2394834518828c2),(8,p 0x216d965754941c89e294824418820c2),(4,p 0x6d965755121071e314a1c318818c2),(2,p 0x1b65755321081a294a1c318818c2)] ?_
  decide +kernel

theorem step11704 : Forces 17 181 11 [1,3,10,9,0,0,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11705 : Forces 17 181 11 [1,3,0,9,10,0,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(50,p 0x10c2fb6cb25a0e54931449883c718830c2),(744,p 0x10c2eb6cae520e4c8314398834518828c2),(199,p 0x10bacb2baa520e44831439882c518828c2),(24,p 0x6d965755121071e318a1c318818c2),(124,p 0xcaeaa64210),(249,p 0xbaa4a52)] ?_
  decide +kernel

theorem step11706 : Forces 17 181 11 [1,3,0,9,0,10,8,0,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(217,p 0x10c30b6cae5a0e29062241483c618830c2),(44,p 0x10c30b6cae520e25062239482c518828c2),(261,p 0x10c2eb2caa520e25062239482c518828c2),(304,p 0x10bacb2baa4a0e21061e314824418820c2),(131,p 0x10b6cb2baa4a0e21061e314824418820c2),(304,p 0x10b6cb2ba64a0e21061e314824418820c2),(261,p 0xcaeaa64210),(217,p 0x32baa4a52),(261,p 0xcae5294)] ?_
  decide +kernel

theorem step11707 : Forces 17 181 11 [1,3,0,9,0,0,8,10,0,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(398,p 0x10c2eb2c96940a49c9a239482c518828c2),(113,p 0x10c2db2c96940a49c9a239482c518828c2),(398,p 0x10c2db2b96940a49c9a239482c518828c2),(114,p 0x10bacb2b94940949c89a29482c418820c2),(113,p 0x10b6caea92940949c89a294824418820c2),(57,p 0x7d96575494a0796294824418820c2),(796,p 0x195ca528318c),(227,p 0x2e5294),(625,p 0x5ad6)] ?_
  decide +kernel

theorem step11708 : Forces 17 181 11 [1,3,0,9,0,0,8,0,10,0,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x10c2fb262925ca41c9a2394834518828c2),(98,p 0x10c2eb262925ca41c9a2394834518828c2),(196,p 0x10c2eb262925ca41c99e39482c518828c2),(294,p 0x10c2db262925ca41c99e39482c518828c2),(98,p 0x10bedb262925ca41c99e39482c518828c2),(294,p 0x10b6cae5a9254941c89e314824418820c2),(589,p 0x195ca528318c)] ?_
  decide +kernel

theorem step52559 : Forces 17 181 13 [1,3,0,9,0,0,8,0,0,10,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41caa6394834618830c2),(4,p 0x10c309ab5195cb41caa2394834618830c2),(12,p 0x10c2e9ab5195ca41c9a2394834518828c2),(8,p 0x10b6c98b51754941c89e294824418820c2),(4,p 0x36cb25ad455121071e314a1c318818c2),(2,p 0x36c96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step52560 : Forces 17 181 13 [1,3,12,9,0,0,8,0,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x86184e5a8db25a0e55320a41051872883942),(114,p 0x86184d5a8db25a0e5531ca40e51872883942),(18,p 0x86184d5a8cb25a0e5531ca40e51872883942),(246,p 0x86174d5a8cae520e55118a40c51862883142),(13,p 0x86174d5a8cae520e4d118a40c51852882942),(42,p 0x85d6cc5a8bae4a0e44f18a40a51852882942),(464,p 0x2175b316a2ea9283913c52902946),(41,p 0x216db316a2ea9283913c52902946),(5,p 0x1d6d9316a2a990838f3452902946),(36,p 0x1b6d9316a2a990838f3452902946),(5,p 0x1b6d92d6a2a990838f3452902946),(39,p 0x1b6592d6a2a990838f3452902946),(4,p 0x36cb25ad455321071e314a),(41,p 0x36cb25ad455321071e294a),(91,p 0x36cb25ad44d121071a294a),(5,p 0xdb262d64d121071a294a),(986,p 0x36c96b59321081a294a),(135,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step52561 : Forces 17 181 13 [1,3,0,9,12,0,8,0,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(143,p 0x86184e5a8cae5a0e54931441883c718838c2),(143,p 0x86174d5a8cae520e4c8314398834518828c2),(714,p 0x8616cc5a8cae520e44831439882c518828c2),(143,p 0x5ad64c8420318c),(143,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step52562 : Forces 17 181 13 [1,3,0,9,0,12,8,0,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x86184f5a8cb25a0e29062241483c718838c2),(3,p 0x85d64c5a8baa4a0e21061e314824418820c2),(1,p 0x325ad64c8420294a),(1,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step52563 : Forces 17 181 13 [1,3,0,9,0,0,8,12,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x86174c5a8c96940a49c9a239482c518828c2),(1,p 0x85d64c5a8b94940949c89e31482c418820c2),(1,p 0x64b5ac318c),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step52564 : Forces 17 181 13 [1,3,0,9,0,0,8,0,12,10,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x8616cc5a862d254a41c89e39482c518828c2),(953,p 0x85d64c5a85ad254941c89e314824418820c2),(952,p 0x325ad621081a294a),(952,p 0x5ad6)] ?_
  decide +kernel

theorem step87946 : Forces 17 181 15 [1,3,0,9,0,0,8,0,0,10,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step87947 : Forces 17 181 15 [1,3,14,9,0,0,8,0,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c61321081a294a)] ?_
  decide +kernel

theorem step87948 : Forces 17 181 15 [1,3,0,9,14,0,8,0,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(128,p 0x430a0c590628cb25a0e54931441883c718838c2),(641,p 0x4309cc58c628cae520e4c831439882c518828c2),(257,p 0x42e98c58c628baa4a0e44731439882c518828c2),(128,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step87949 : Forces 17 181 15 [1,3,0,9,0,14,8,0,0,10,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step87950 : Forces 17 181 15 [1,3,0,9,0,0,8,14,0,10,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step108569 : Forces 17 181 16 [1,3,0,9,0,0,8,0,14,10,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step108570 : Forces 17 181 16 [1,3,15,9,0,0,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step108571 : Forces 17 181 16 [1,3,0,9,15,0,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step136871 : Forces 17 181 17 [1,3,0,9,0,15,8,0,14,10,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step136872 : Forces 17 181 17 [1,3,16,9,0,15,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071a3148)] ?_
  decide +kernel

theorem step161084 : Forces 17 181 18 [1,3,0,9,16,15,8,0,14,10,12,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step161085 : Forces 17 181 18 [1,3,17,9,16,15,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x2185062c73143589325a0e29061282884104206),(114,p 0x861418b1ac50d624c96838a4184a0a),(18,p 0x861418b1ac50c624c96838a4184a0a),(246,p 0x861398b1ac50c624b94838a418420a),(13,p 0x861398b1ac50c624b948389418420a),(42,p 0x2174d62c63145c941c420c),(464,p 0x2174d62c631454941c420c),(41,p 0x216cd62c631454941c420c),(5,p 0xeb66316318a26420e),(36,p 0xdb66316318a26420e),(5,p 0x6db318b26420e),(84,p 0x6d9318b26420e),(96,p 0x6d9318b22420e),(986,p 0x6cc6304210),(135,p 0xc6304210)] ?_
  decide +kernel

theorem step161086 : Forces 17 181 18 [1,3,0,9,16,15,8,17,14,10,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 31 ?_
  decide +kernel

theorem step161087 : Forces 17 181 18 [1,3,0,9,16,15,8,0,14,10,12,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step161088 : Forces 17 181 18 [1,3,0,9,16,15,8,0,14,10,12,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136873 : Forces 17 181 17 [1,3,0,9,16,15,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step161084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161087⟩, step161088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136874 : Forces 17 181 17 [1,3,0,9,0,15,8,16,14,10,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step161089 : Forces 17 181 18 [1,3,0,9,0,15,8,0,14,10,12,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161090 : Forces 17 181 18 [1,3,17,9,0,15,8,0,14,10,12,16,0,6,5,2] [] Required := by
  refine priced 10000 [(1667,p 0x20d69321071a2948),(1666,p 0x1cd69321071a2948)] ?_
  decide +kernel

theorem step173483 : Forces 17 181 19 [1,3,0,9,17,15,8,0,14,10,12,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173484 : Forces 17 181 19 [1,3,18,9,17,15,8,0,14,10,12,16,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step173485 : Forces 17 181 19 [1,3,0,9,17,15,8,18,14,10,12,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 32 ?_
  decide +kernel

theorem step173486 : Forces 17 181 19 [1,3,0,9,17,15,8,0,14,10,12,16,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step161091 : Forces 17 181 18 [1,3,0,9,17,15,8,0,14,10,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161092 : Forces 17 181 18 [1,3,0,9,0,15,8,17,14,10,12,16,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac1e314824418820c2)] ?_
  decide +kernel

theorem step161093 : Forces 17 181 18 [1,3,0,9,0,15,8,0,14,10,12,16,17,6,5,2] [] Required := by
  refine collision 10 12 12 15 28 ?_
  decide +kernel

theorem step136875 : Forces 17 181 17 [1,3,0,9,0,15,8,0,14,10,12,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step161089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161090⟩, True.intro⟩, step161091⟩, True.intro⟩, True.intro⟩, step161092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136876 : Forces 17 181 17 [1,3,0,9,0,15,8,0,14,10,12,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step108572 : Forces 17 181 16 [1,3,0,9,0,15,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step136871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136872⟩, True.intro⟩, step136873⟩, True.intro⟩, True.intro⟩, step136874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136875⟩, step136876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108573 : Forces 17 181 16 [1,3,0,9,0,0,8,15,14,10,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x861358b18c50c6249a239482c518828c2),(666,p 0x42e98c58c62889e314824418820c2)] ?_
  decide +kernel

theorem step108574 : Forces 17 181 16 [1,3,0,9,0,0,8,0,14,10,12,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b565ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step108575 : Forces 17 181 16 [1,3,0,9,0,0,8,0,14,10,12,0,15,6,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0c58d62863125cb41c9a239482c518828c2),(800,p 0x74c62c631454941c89e314824418820c2),(267,p 0x3663164c841c79a294824418820c2),(800,p 0x1a294a)] ?_
  decide +kernel

theorem step87951 : Forces 17 181 15 [1,3,0,9,0,0,8,0,14,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108570⟩, True.intro⟩, step108571⟩, step108572⟩, True.intro⟩, step108573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108574⟩, step108575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108576 : Forces 17 181 16 [1,3,0,9,0,0,8,0,0,10,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51964b41caa6394834618830c2),(4,p 0x42835841ab1ad5195cb41caa2394834618830c2),(12,p 0x42835839ab1ad5195ca41c9a2394834518828c2),(8,p 0x109ad61754941c89e294824418820c2),(4,p 0x6b5a55121071e314a1c318818c2),(2,p 0x1ad69321081a294a1c318818c2)] ?_
  decide +kernel

theorem step108577 : Forces 17 181 16 [1,3,15,9,0,0,8,0,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad69321081a294a)] ?_
  decide +kernel

theorem step108578 : Forces 17 181 16 [1,3,0,9,15,0,8,0,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 10005 [(183,p 0x2141ac20d5906a8cb25a0e54931441883c718838c2),(776,p 0x10a0d60d6accaa520e44731439882c518828c2),(46,p 0x735a55121071e318a24418820c2),(1141,p 0x4c8420318c)] ?_
  decide +kernel

theorem step136877 : Forces 17 181 17 [1,3,0,9,0,15,8,0,0,10,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step136878 : Forces 17 181 17 [1,3,16,9,0,15,8,0,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step136879 : Forces 17 181 17 [1,3,0,9,16,15,8,0,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106ac83546592d0714830941442083c718838c2),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step161094 : Forces 17 181 18 [1,3,0,9,0,15,8,16,0,10,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161095 : Forces 17 181 18 [1,3,17,9,0,15,8,16,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step161096 : Forces 17 181 18 [1,3,0,9,17,15,8,16,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step161097 : Forces 17 181 18 [1,3,0,9,0,15,8,16,17,10,12,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step161098 : Forces 17 181 18 [1,3,0,9,0,15,8,16,0,10,12,14,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136880 : Forces 17 181 17 [1,3,0,9,0,15,8,16,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161095⟩, True.intro⟩, step161096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136881 : Forces 17 181 17 [1,3,0,9,0,15,8,0,16,10,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step136882 : Forces 17 181 17 [1,3,0,9,0,15,8,0,0,10,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step108579 : Forces 17 181 16 [1,3,0,9,0,15,8,0,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136878⟩, True.intro⟩, step136879⟩, True.intro⟩, True.intro⟩, step136880⟩, step136881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136883 : Forces 17 181 17 [1,3,0,9,0,0,8,15,0,10,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step136884 : Forces 17 181 17 [1,3,16,9,0,0,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a25291a294a)] ?_
  decide +kernel

theorem step161099 : Forces 17 181 18 [1,3,0,9,16,0,8,15,0,10,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e549314398834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e548314398834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e4c8314398834518828c2),(8,p 0x2135ac2e5250252722398a24418820c2),(4,p 0x6b5a29291e318a1c318818c2),(2,p 0x1ad6894a4318c1c318818c2)] ?_
  decide +kernel

theorem step161100 : Forces 17 181 18 [1,3,17,9,16,0,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step161101 : Forces 17 181 18 [1,3,0,9,16,17,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step161102 : Forces 17 181 18 [1,3,0,9,16,0,8,15,17,10,12,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735644831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step161103 : Forces 17 181 18 [1,3,0,9,16,0,8,15,0,10,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step136885 : Forces 17 181 17 [1,3,0,9,16,0,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161100⟩, True.intro⟩, True.intro⟩, step161101⟩, True.intro⟩, True.intro⟩, step161102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161104 : Forces 17 181 18 [1,3,0,9,0,16,8,15,0,10,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step161105 : Forces 17 181 18 [1,3,17,9,0,16,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step161106 : Forces 17 181 18 [1,3,0,9,17,16,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step161107 : Forces 17 181 18 [1,3,0,9,0,16,8,15,17,10,12,14,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step161108 : Forces 17 181 18 [1,3,0,9,0,16,8,15,0,10,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step136886 : Forces 17 181 17 [1,3,0,9,0,16,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161105⟩, True.intro⟩, step161106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136887 : Forces 17 181 17 [1,3,0,9,0,0,8,15,16,10,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step136888 : Forces 17 181 17 [1,3,0,9,0,0,8,15,0,10,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step108580 : Forces 17 181 16 [1,3,0,9,0,0,8,15,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136884⟩, True.intro⟩, step136885⟩, step136886⟩, True.intro⟩, True.intro⟩, step136887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136889 : Forces 17 181 17 [1,3,0,9,0,0,8,0,15,10,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41caa6394834618830c2),(4,p 0x10a0d6106ac6b545cb41caa2394834618830c2),(12,p 0x10a0d60e6ac6b545ca41c9a2394834518828c2),(8,p 0x426b5854941c89e294824418820c2),(4,p 0x1ad69121071e314a1c318818c2),(2,p 0x6b5a21081a294a1c318818c2)] ?_
  decide +kernel

theorem step136890 : Forces 17 181 17 [1,3,16,9,0,0,8,0,15,10,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step136891 : Forces 17 181 17 [1,3,0,9,16,0,8,0,15,10,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step161109 : Forces 17 181 18 [1,3,0,9,0,16,8,0,15,10,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step161110 : Forces 17 181 18 [1,3,17,9,0,16,8,0,15,10,12,14,0,6,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step161111 : Forces 17 181 18 [1,3,0,9,17,16,8,0,15,10,12,14,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step161112 : Forces 17 181 18 [1,3,0,9,0,16,8,17,15,10,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step161113 : Forces 17 181 18 [1,3,0,9,0,16,8,0,15,10,12,14,17,6,5,2] [] Required := by
  refine collision 8 11 11 14 37 ?_
  decide +kernel

theorem step136892 : Forces 17 181 17 [1,3,0,9,0,16,8,0,15,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step161109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161110⟩, True.intro⟩, step161111⟩, True.intro⟩, True.intro⟩, step161112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136893 : Forces 17 181 17 [1,3,0,9,0,0,8,16,15,10,12,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0d60d6ac89e39482c518828c2)] ?_
  decide +kernel

theorem step136894 : Forces 17 181 17 [1,3,0,9,0,0,8,0,15,10,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step108581 : Forces 17 181 16 [1,3,0,9,0,0,8,0,15,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136890⟩, True.intro⟩, step136891⟩, step136892⟩, True.intro⟩, step136893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108582 : Forces 17 181 16 [1,3,0,9,0,0,8,0,0,10,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step87952 : Forces 17 181 15 [1,3,0,9,0,0,8,0,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108577⟩, True.intro⟩, step108578⟩, step108579⟩, True.intro⟩, step108580⟩, step108581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87953 : Forces 17 181 15 [1,3,0,9,0,0,8,0,0,10,12,0,14,6,5,2] [] Required := by
  refine priced 9999 [(1176,p 0x21358b18c51754a41c89e39482c418820c2),(589,p 0x18c61544841c79629481c318818c2),(588,p 0x1321081a294a)] ?_
  decide +kernel

theorem step71372 : Forces 17 181 14 [1,3,0,9,0,0,8,0,0,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87947⟩, True.intro⟩, step87948⟩, step87949⟩, True.intro⟩, step87950⟩, step87951⟩, True.intro⟩, True.intro⟩, step87952⟩, step87953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52565 : Forces 17 181 13 [1,3,0,9,0,0,8,0,0,10,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71372
  decide +kernel

theorem step52566 : Forces 17 181 13 [1,3,0,9,0,0,8,0,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b0d98b51954a41c89e39482c518828c2),(1,p 0x5ad64c8420318c),(1,p 0x16b588420318c)] ?_
  decide +kernel

theorem step52567 : Forces 17 181 13 [1,3,0,9,0,0,8,0,0,10,0,0,12,6,5,2] [] Required := by
  refine priced 10003 [(350,p 0x42e9ab5195ca41c9a2394834518828c2),(209,p 0x42d98b51754941c89e39482c518828c2),(350,p 0x42d98b51754941c89e314824418820c2),(210,p 0x3ac98b51754941c89e314824418820c2),(210,p 0x36c96b51754941c89e294824418820c2),(629,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step28719 : Forces 17 181 12 [1,3,0,9,0,0,8,0,0,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52560⟩, True.intro⟩, step52561⟩, step52562⟩, True.intro⟩, step52563⟩, step52564⟩, True.intro⟩, step52565⟩, step52566⟩, step52567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11709 : Forces 17 181 11 [1,3,0,9,0,0,8,0,0,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28719
  decide +kernel

end Pure17L181
