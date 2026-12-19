import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87706 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,12,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87707 : Forces 17 181 15 [1,3,14,0,0,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step108030 : Forces 17 181 16 [1,3,0,14,0,8,0,0,9,12,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step108031 : Forces 17 181 16 [1,3,15,14,0,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c294a)] ?_
  decide +kernel

theorem step108032 : Forces 17 181 16 [1,3,0,14,15,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step136103 : Forces 17 181 17 [1,3,0,14,0,8,15,0,9,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136104 : Forces 17 181 17 [1,3,16,14,0,8,15,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step136105 : Forces 17 181 17 [1,3,0,14,16,8,15,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x8506b109ab50c5a4c94838a4184a0a34618830c2),(139,p 0x8506b109ab50c5a4b94838a418420a34618830c2),(277,p 0x8506b0e98b50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step160414 : Forces 17 181 18 [1,3,0,14,0,8,15,16,9,12,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160415 : Forces 17 181 18 [1,3,17,14,0,8,15,16,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160416 : Forces 17 181 18 [1,3,0,14,17,8,15,16,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step160417 : Forces 17 181 18 [1,3,0,14,0,8,15,16,9,12,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step160418 : Forces 17 181 18 [1,3,0,14,0,8,15,16,9,12,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136106 : Forces 17 181 17 [1,3,0,14,0,8,15,16,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160415⟩, True.intro⟩, step160416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160417⟩, True.intro⟩, step160418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160419 : Forces 17 181 18 [1,3,0,14,0,8,15,0,9,12,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160420 : Forces 17 181 18 [1,3,17,14,0,8,15,0,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step173281 : Forces 17 181 19 [1,3,0,14,17,8,15,0,9,12,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173282 : Forces 17 181 19 [1,3,18,14,17,8,15,0,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step173283 : Forces 17 181 19 [1,3,0,14,17,8,15,18,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step173284 : Forces 17 181 19 [1,3,0,14,17,8,15,0,9,12,16,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step160421 : Forces 17 181 18 [1,3,0,14,17,8,15,0,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160422 : Forces 17 181 18 [1,3,0,14,0,8,15,17,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step160423 : Forces 17 181 18 [1,3,0,14,0,8,15,0,9,12,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step136107 : Forces 17 181 17 [1,3,0,14,0,8,15,0,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160420⟩, True.intro⟩, step160421⟩, True.intro⟩, True.intro⟩, step160422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136108 : Forces 17 181 17 [1,3,0,14,0,8,15,0,9,12,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step108033 : Forces 17 181 16 [1,3,0,14,0,8,15,0,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136104⟩, True.intro⟩, step136105⟩, True.intro⟩, True.intro⟩, step136106⟩, True.intro⟩, True.intro⟩, step136107⟩, True.intro⟩, step136108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136109 : Forces 17 181 17 [1,3,0,14,0,8,0,15,9,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136110 : Forces 17 181 17 [1,3,16,14,0,8,0,15,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c294a)] ?_
  decide +kernel

theorem step136111 : Forces 17 181 17 [1,3,0,14,16,8,0,15,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step136112 : Forces 17 181 17 [1,3,0,14,0,8,16,15,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step160424 : Forces 17 181 18 [1,3,0,14,0,8,0,15,9,12,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step160425 : Forces 17 181 18 [1,3,17,14,0,8,0,15,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160426 : Forces 17 181 18 [1,3,0,14,17,8,0,15,9,12,16,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8a94730839439c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step173285 : Forces 17 181 19 [1,3,0,14,0,8,17,15,9,12,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173286 : Forces 17 181 19 [1,3,18,14,0,8,17,15,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step173287 : Forces 17 181 19 [1,3,0,14,18,8,17,15,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173288 : Forces 17 181 19 [1,3,0,14,0,8,17,15,9,12,16,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 14 24 ?_
  decide +kernel

theorem step160427 : Forces 17 181 18 [1,3,0,14,0,8,17,15,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173286⟩, True.intro⟩, step173287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160428 : Forces 17 181 18 [1,3,0,14,0,8,0,15,9,12,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step136113 : Forces 17 181 17 [1,3,0,14,0,8,0,15,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160425⟩, True.intro⟩, step160426⟩, True.intro⟩, step160427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136114 : Forces 17 181 17 [1,3,0,14,0,8,0,15,9,12,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e626394834618830c2),(4,p 0x426ad4316916b41728e622394834618830c2),(12,p 0x3a6ad4316916b41524e622394834518828c2),(8,p 0x19316a16b49320e61e294824418820c2),(4,p 0x325ad4447398314a1c318818c2),(2,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step108034 : Forces 17 181 16 [1,3,0,14,0,8,0,15,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136110⟩, True.intro⟩, step136111⟩, True.intro⟩, step136112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136113⟩, True.intro⟩, step136114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136115 : Forces 17 181 17 [1,3,0,14,0,8,0,0,9,12,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step136116 : Forces 17 181 17 [1,3,16,14,0,8,0,0,9,12,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a44739c294a)] ?_
  decide +kernel

theorem step136117 : Forces 17 181 17 [1,3,0,14,16,8,0,0,9,12,15,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x8506b0835635aa32a94730839439c834618830c2),(1,p 0x44739c18c6)] ?_
  decide +kernel

theorem step160429 : Forces 17 181 18 [1,3,0,14,0,8,16,0,9,12,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160430 : Forces 17 181 18 [1,3,17,14,0,8,16,0,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160431 : Forces 17 181 18 [1,3,0,14,17,8,16,0,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173289 : Forces 17 181 19 [1,3,0,14,0,8,16,17,9,12,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173290 : Forces 17 181 19 [1,3,18,14,0,8,16,17,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step173291 : Forces 17 181 19 [1,3,0,14,18,8,16,17,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step173292 : Forces 17 181 19 [1,3,0,14,0,8,16,17,9,12,15,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160432 : Forces 17 181 18 [1,3,0,14,0,8,16,17,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173290⟩, True.intro⟩, step173291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160433 : Forces 17 181 18 [1,3,0,14,0,8,16,0,9,12,15,10,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step136118 : Forces 17 181 17 [1,3,0,14,0,8,16,0,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160430⟩, True.intro⟩, step160431⟩, True.intro⟩, True.intro⟩, step160432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136119 : Forces 17 181 17 [1,3,0,14,0,8,0,16,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136120 : Forces 17 181 17 [1,3,0,14,0,8,0,0,9,12,15,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step108035 : Forces 17 181 16 [1,3,0,14,0,8,0,0,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136116⟩, True.intro⟩, step136117⟩, True.intro⟩, step136118⟩, step136119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108036 : Forces 17 181 16 [1,3,0,14,0,8,0,0,9,12,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87708 : Forces 17 181 15 [1,3,0,14,0,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108031⟩, True.intro⟩, step108032⟩, True.intro⟩, step108033⟩, step108034⟩, True.intro⟩, True.intro⟩, step108035⟩, True.intro⟩, step108036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87709 : Forces 17 181 15 [1,3,0,0,14,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835884d5a862d265728e612728f34618830c2),(371,p 0x42835884d5a862d25d528e612728f34618830c2),(370,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step108037 : Forces 17 181 16 [1,3,0,0,0,8,14,0,9,12,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step108038 : Forces 17 181 16 [1,3,15,0,0,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step136121 : Forces 17 181 17 [1,3,0,15,0,8,14,0,9,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136122 : Forces 17 181 17 [1,3,16,15,0,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step160434 : Forces 17 181 18 [1,3,0,15,16,8,14,0,9,12,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160435 : Forces 17 181 18 [1,3,17,15,16,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160436 : Forces 17 181 18 [1,3,0,15,16,8,14,17,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step160437 : Forces 17 181 18 [1,3,0,15,16,8,14,0,9,12,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step160438 : Forces 17 181 18 [1,3,0,15,16,8,14,0,9,12,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step136123 : Forces 17 181 17 [1,3,0,15,16,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160436⟩, True.intro⟩, True.intro⟩, step160437⟩, True.intro⟩, step160438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160439 : Forces 17 181 18 [1,3,0,15,0,8,14,16,9,12,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160440 : Forces 17 181 18 [1,3,17,15,0,8,14,16,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160441 : Forces 17 181 18 [1,3,0,15,17,8,14,16,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step160442 : Forces 17 181 18 [1,3,0,15,0,8,14,16,9,12,17,10,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 39 ?_
  decide +kernel

theorem step160443 : Forces 17 181 18 [1,3,0,15,0,8,14,16,9,12,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136124 : Forces 17 181 17 [1,3,0,15,0,8,14,16,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160440⟩, True.intro⟩, step160441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160442⟩, True.intro⟩, step160443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160444 : Forces 17 181 18 [1,3,0,15,0,8,14,0,9,12,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160445 : Forces 17 181 18 [1,3,17,15,0,8,14,0,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step173293 : Forces 17 181 19 [1,3,0,15,17,8,14,0,9,12,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173294 : Forces 17 181 19 [1,3,18,15,17,8,14,0,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step173295 : Forces 17 181 19 [1,3,0,15,17,8,14,18,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step173296 : Forces 17 181 19 [1,3,0,15,17,8,14,0,9,12,16,10,18,6,5,2] [] Required := by
  refine collision 4 7 11 15 39 ?_
  decide +kernel

theorem step160446 : Forces 17 181 18 [1,3,0,15,17,8,14,0,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160447 : Forces 17 181 18 [1,3,0,15,0,8,14,17,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step160448 : Forces 17 181 18 [1,3,0,15,0,8,14,0,9,12,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step136125 : Forces 17 181 17 [1,3,0,15,0,8,14,0,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160445⟩, True.intro⟩, step160446⟩, True.intro⟩, True.intro⟩, step160447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136126 : Forces 17 181 17 [1,3,0,15,0,8,14,0,9,12,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108039 : Forces 17 181 16 [1,3,0,15,0,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136122⟩, True.intro⟩, step136123⟩, True.intro⟩, True.intro⟩, step136124⟩, True.intro⟩, True.intro⟩, step136125⟩, True.intro⟩, step136126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108040 : Forces 17 181 16 [1,3,0,0,15,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac426ad4316932520e290612828f34618830c2),(370,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136127 : Forces 17 181 17 [1,3,0,0,0,8,14,15,9,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136128 : Forces 17 181 17 [1,3,16,0,0,8,14,15,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step136129 : Forces 17 181 17 [1,3,0,16,0,8,14,15,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(345,p 0x8506b109ab50c5a462d02d6726394834618830c2),(689,p 0x2141ac3262d42d691e314824418820c2),(1725,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step136130 : Forces 17 181 17 [1,3,0,0,16,8,14,15,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step136131 : Forces 17 181 17 [1,3,0,0,0,8,14,15,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 38 ?_
  decide +kernel

theorem step136132 : Forces 17 181 17 [1,3,0,0,0,8,14,15,9,12,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step108041 : Forces 17 181 16 [1,3,0,0,0,8,14,15,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136128⟩, step136129⟩, step136130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136131⟩, True.intro⟩, step136132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136133 : Forces 17 181 17 [1,3,0,0,0,8,14,0,9,12,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step136134 : Forces 17 181 17 [1,3,16,0,0,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step160449 : Forces 17 181 18 [1,3,0,16,0,8,14,0,9,12,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160450 : Forces 17 181 18 [1,3,17,16,0,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step160451 : Forces 17 181 18 [1,3,0,16,17,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173297 : Forces 17 181 19 [1,3,0,16,0,8,14,17,9,12,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173298 : Forces 17 181 19 [1,3,18,16,0,8,14,17,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 37 ?_
  decide +kernel

theorem step173299 : Forces 17 181 19 [1,3,0,16,18,8,14,17,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step173300 : Forces 17 181 19 [1,3,0,16,0,8,14,17,9,12,15,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160452 : Forces 17 181 18 [1,3,0,16,0,8,14,17,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173298⟩, True.intro⟩, step173299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173300⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160453 : Forces 17 181 18 [1,3,0,16,0,8,14,0,9,12,15,10,17,6,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step136135 : Forces 17 181 17 [1,3,0,16,0,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160450⟩, True.intro⟩, step160451⟩, True.intro⟩, True.intro⟩, step160452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160454 : Forces 17 181 18 [1,3,0,0,16,8,14,0,9,12,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step160455 : Forces 17 181 18 [1,3,17,0,16,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step173301 : Forces 17 181 19 [1,3,0,17,16,8,14,0,9,12,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173302 : Forces 17 181 19 [1,3,18,17,16,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step173303 : Forces 17 181 19 [1,3,0,17,16,8,14,18,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step173304 : Forces 17 181 19 [1,3,0,17,16,8,14,0,9,12,15,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step160456 : Forces 17 181 18 [1,3,0,17,16,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160457 : Forces 17 181 18 [1,3,0,0,16,8,14,17,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step160458 : Forces 17 181 18 [1,3,0,0,16,8,14,0,9,12,15,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step136136 : Forces 17 181 17 [1,3,0,0,16,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160455⟩, step160456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136137 : Forces 17 181 17 [1,3,0,0,0,8,14,16,9,12,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step136138 : Forces 17 181 17 [1,3,0,0,0,8,14,0,9,12,15,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step108042 : Forces 17 181 16 [1,3,0,0,0,8,14,0,9,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136134⟩, step136135⟩, step136136⟩, True.intro⟩, True.intro⟩, step136137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108043 : Forces 17 181 16 [1,3,0,0,0,8,14,0,9,12,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87710 : Forces 17 181 15 [1,3,0,0,0,8,14,0,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108038⟩, step108039⟩, step108040⟩, True.intro⟩, True.intro⟩, step108041⟩, True.intro⟩, True.intro⟩, step108042⟩, True.intro⟩, step108043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108044 : Forces 17 181 16 [1,3,0,0,0,8,0,14,9,12,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108045 : Forces 17 181 16 [1,3,15,0,0,8,0,14,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step136139 : Forces 17 181 17 [1,3,0,15,0,8,0,14,9,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136140 : Forces 17 181 17 [1,3,16,15,0,8,0,14,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step136141 : Forces 17 181 17 [1,3,0,15,16,8,0,14,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(277,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step136142 : Forces 17 181 17 [1,3,0,15,0,8,16,14,9,12,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(370,p 0x42835884d5a862d2316826394834618830c2),(371,p 0x2141ac3262d431691e314824418820c2),(370,p 0x2139ac3262d42d691e314824418820c2),(1111,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step160459 : Forces 17 181 18 [1,3,0,15,0,8,0,14,9,12,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step160460 : Forces 17 181 18 [1,3,17,15,0,8,0,14,9,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160461 : Forces 17 181 18 [1,3,0,15,17,8,0,14,9,12,16,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d58d6a8a94730839439c834618830c2),(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step160462 : Forces 17 181 18 [1,3,0,15,0,8,17,14,9,12,16,10,0,6,5,2] [] Required := by
  refine priced 10000 [(345,p 0x8506b0835635aa26394834618830c2),(689,p 0x2141ac1e314824418820c2),(1725,p 0x529418c6)] ?_
  decide +kernel

theorem step160463 : Forces 17 181 18 [1,3,0,15,0,8,0,14,9,12,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step136143 : Forces 17 181 17 [1,3,0,15,0,8,0,14,9,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160460⟩, True.intro⟩, step160461⟩, True.intro⟩, step160462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136144 : Forces 17 181 17 [1,3,0,15,0,8,0,14,9,12,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad4316918b41728e626394834618830c2),(4,p 0x426ad4316916b41728e622394834618830c2),(12,p 0x3a6ad4316916b41524e622394834518828c2),(8,p 0x19316a16b49320e61e294824418820c2),(4,p 0x325ad4447398314a1c318818c2),(2,p 0x16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step108046 : Forces 17 181 16 [1,3,0,15,0,8,0,14,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136140⟩, True.intro⟩, step136141⟩, True.intro⟩, step136142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136143⟩, True.intro⟩, step136144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108047 : Forces 17 181 16 [1,3,0,0,15,8,0,14,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step108048 : Forces 17 181 16 [1,3,0,0,0,8,15,14,9,12,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step108049 : Forces 17 181 16 [1,3,0,0,0,8,0,14,9,12,15,10,0,6,5,2] [] Required := by
  refine priced 10001 [(351,p 0x10a0d6106ac735435a92e51cc4cf34618830c2),(175,p 0x8506b0835635aa2e51cc4cf34618830c2),(176,p 0x42835835ab2a49cc3cd24418820c2),(877,p 0x35ad1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step108050 : Forces 17 181 16 [1,3,0,0,0,8,0,14,9,12,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87711 : Forces 17 181 15 [1,3,0,0,0,8,0,14,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108045⟩, step108046⟩, step108047⟩, True.intro⟩, step108048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108049⟩, True.intro⟩, step108050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108051 : Forces 17 181 16 [1,3,0,0,0,8,0,0,9,12,14,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(4,p 0x2141ac20d58d6a8bae51cc44f34618830c2),(12,p 0x2141ac1cd58d6a8baa49cc44f34518828c2),(8,p 0x84d6b0aa641cc3cb24418820c2),(4,p 0xd6b48a239cc3491c318818c2),(2,p 0x35ad2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step108052 : Forces 17 181 16 [1,3,15,0,0,8,0,0,9,12,14,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6911ce7162108)] ?_
  decide +kernel

theorem step136145 : Forces 17 181 17 [1,3,0,15,0,8,0,0,9,12,14,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step136146 : Forces 17 181 17 [1,3,16,15,0,8,0,0,9,12,14,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step136147 : Forces 17 181 17 [1,3,0,15,16,8,0,0,9,12,14,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step136148 : Forces 17 181 17 [1,3,0,15,0,8,16,0,9,12,14,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step136149 : Forces 17 181 17 [1,3,0,15,0,8,0,16,9,12,14,10,0,6,5,2] [] Required := by
  refine priced 10000 [(513,p 0x8506b0835639aa1ad49728e626394834618830c2),(256,p 0x109cd61320e61e314824418820c2),(769,p 0x6b5a3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step136150 : Forces 17 181 17 [1,3,0,15,0,8,0,0,9,12,14,10,16,6,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step108053 : Forces 17 181 16 [1,3,0,15,0,8,0,0,9,12,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136146⟩, True.intro⟩, step136147⟩, True.intro⟩, step136148⟩, step136149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108054 : Forces 17 181 16 [1,3,0,0,15,8,0,0,9,12,14,10,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x10a0d6106ac735465728e612728f34618830c2),(351,p 0x10a0d6106ac6b5465528e612728f34618830c2),(526,p 0x35ad2278e73091c318818c2),(176,p 0x739c2108)] ?_
  decide +kernel

theorem step108055 : Forces 17 181 16 [1,3,0,0,0,8,15,0,9,12,14,10,0,6,5,2] [] Required := by
  refine priced 9999 [(407,p 0x2141ac20d58e6a86b5264b41c520c4cf34618830c2),(162,p 0x10a0d6106ac735464a41c520c44f34618830c2),(81,p 0x8506b06b5654941c4a0c3cd24418820c2),(895,p 0xd6b44a103491c318818c2)] ?_
  decide +kernel

theorem step108056 : Forces 17 181 16 [1,3,0,0,0,8,0,15,9,12,14,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step108057 : Forces 17 181 16 [1,3,0,0,0,8,0,0,9,12,14,10,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step87712 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,12,14,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108052⟩, step108053⟩, step108054⟩, True.intro⟩, step108055⟩, step108056⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87713 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,12,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71342 : Forces 17 181 14 [1,3,0,0,0,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step87706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87707⟩, step87708⟩, step87709⟩, True.intro⟩, step87710⟩, step87711⟩, True.intro⟩, True.intro⟩, step87712⟩, True.intro⟩, step87713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52457 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,12,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71342
  decide +kernel

theorem step87714 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,0,12,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87715 : Forces 17 181 15 [1,3,14,0,0,8,0,0,9,0,12,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5111ce7162108)] ?_
  decide +kernel

theorem step87716 : Forces 17 181 15 [1,3,0,14,0,8,0,0,9,0,12,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab36629265528e622394834618830c2),(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step87717 : Forces 17 181 15 [1,3,0,0,14,8,0,0,9,0,12,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step87718 : Forces 17 181 15 [1,3,0,0,0,8,14,0,9,0,12,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step87719 : Forces 17 181 15 [1,3,0,0,0,8,0,14,9,0,12,10,0,6,5,2] [] Required := by
  refine priced 9999 [(620,p 0x42835841ab36629231482e51cc4cf34618830c2),(155,p 0x42835839ab3262922d482649cc3cd2c418820c2),(155,p 0x6b5a294a1e39cc2c91c318818c2),(233,p 0x1ad68a52839ce2c91c318818c2),(310,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step87720 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,14,12,10,0,6,5,2] [] Required := by
  refine priced 10007 [(278,p 0x42835841ab20d50d6a4cae51cc4cf34618830c2),(278,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(1111,p 0xd6b499e39cc3491c318818c2),(555,p 0x739c2108)] ?_
  decide +kernel

theorem step87721 : Forces 17 181 15 [1,3,0,0,0,8,0,0,9,0,12,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524cae51cc4cf34618830c2),(4,p 0x6cc524bae51cc44f34618830c2),(12,p 0x6cc524baa49cc44f34518828c2),(8,p 0x64b524aa641cc3cb24418820c2),(4,p 0x5ca5248a239cc3491c318818c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71343 : Forces 17 181 14 [1,3,0,0,0,8,0,0,9,0,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step87714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87715⟩, step87716⟩, step87717⟩, True.intro⟩, step87718⟩, step87719⟩, True.intro⟩, step87720⟩, True.intro⟩, True.intro⟩, step87721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52458 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,0,12,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71343
  decide +kernel

theorem step52459 : Forces 17 181 13 [1,3,0,0,0,8,0,0,9,0,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11672 : Forces 17 181 11 [1,3,0,0,0,8,0,0,9,0,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x86184c524cae51cc4cf34618830c2),(51,p 0x8616cc524bae51cc44f34618830c2),(100,p 0x85f64c524bae49cc44f34518828c2),(244,p 0x85d64c524baa49cc44f34518828c2),(99,p 0x85d64c524baa49cc44f2c518828c2),(300,p 0x75964b524aa641cc3cd24418820c2),(191,p 0x6595ca5249a239cc34b24318818c2),(4,p 0x6595ca5249a239cc34b1c318818c2),(4,p 0x6595ca5248a239cc34b1c318818c2),(144,p 0x6595ca5248a239cc3491c318818c2),(78,p 0x657294a2239ce2c91c318818c2),(27,p 0xcae529444739c59218c6)] ?_
  decide +kernel

theorem step11673 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,9,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32cae51cc4cf34618830c2),(4,p 0x21861356a32bae51cc44f34618830c2),(12,p 0x2185d356a32baa49cc44f34518828c2),(8,p 0x216d9316a2eaa641cc3cb24418820c2),(4,p 0x1b6592d6a2a8a239cc3491c318818c2),(2,p 0x1b64b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11674 : Forces 17 181 11 [1,3,10,0,0,8,0,0,0,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11675 : Forces 17 181 11 [1,3,0,10,0,8,0,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(185,p 0x10c309cb51965728e622414834618830c2),(185,p 0x10c2f9ab5195d524e622394834618830c2),(556,p 0x10bac98b51755320e61e314824418820c2),(370,p 0x10b6c98b51755120e61e314824418820c2),(371,p 0xc96b59344739c294a),(185,p 0xc96b5894a439ce),(185,p 0x6318)] ?_
  decide +kernel

theorem step11676 : Forces 17 181 11 [1,3,0,0,10,8,0,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(230,p 0x10c309cb51965728e612729134618830c2),(460,p 0x10c309ab5195d528e612728f34618830c2),(230,p 0x7595cb5a8aa688e730b1c318818c2),(229,p 0x6d95cb5a8aa278e73091c318818c2),(115,p 0x6d92d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step52460 : Forces 17 181 13 [1,3,0,0,0,8,10,0,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41c520c4cf34618830c2),(4,p 0x10c309ab5195cb41c520c44f34618830c2),(12,p 0x10c2e9ab5195ca41c4a0c44f34518828c2),(8,p 0x10b6c98b51754941c420c3cb24418820c2),(4,p 0x6d964b5a8aa2420e3491c318818c2),(2,p 0x6d92d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step52461 : Forces 17 181 13 [1,3,12,0,0,8,10,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5932108162108)] ?_
  decide +kernel

theorem step52462 : Forces 17 181 13 [1,3,0,12,0,8,10,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x86184f5a8cb25a0e29062241483c718838c2),(3,p 0x85d64c5a8baa4a0e21061e314824418820c2),(1,p 0x325ad64c8420294a),(1,p 0x64b5ac4a52)] ?_
  decide +kernel

theorem step52463 : Forces 17 181 13 [1,3,0,0,12,8,10,0,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 99 [(3,p 0x8618505a8db25a0e29061482913c718838c2),(3,p 0x8616cc5a8caa520e250610828f2c518828c2),(1,p 0x216d92d6a2a990838b1c318818c2),(5,p 0x1d6592d6a2a990838b1c318818c2),(3,p 0x1d6572d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52464 : Forces 17 181 13 [1,3,0,0,0,8,10,12,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x8618505a8c98940b49c5a4c5513c718838c2),(238,p 0x42fb262d45ca4a04a4e44d24418820c2),(714,p 0x42eb262d45ca4a04a4e3cd24418820c2),(239,p 0x6d95cb5a852523491c318818c2),(476,p 0x325ad6)] ?_
  decide +kernel

theorem step52465 : Forces 17 181 13 [1,3,0,0,0,8,10,0,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(123,p 0x8618505a872d264c41c5a0c5533c718838c2),(124,p 0x8618505a872d264b41c5a0c5513c718838c2),(864,p 0x85d64c5a85ad254941c420c3cd24418820c2),(370,p 0x1b64b5ac42103491c318818c2),(124,p 0x192d6b162108),(123,p 0x325ad6),(247,p 0x6318)] ?_
  decide +kernel

theorem step52466 : Forces 17 181 13 [1,3,0,0,0,8,10,0,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(445,p 0x85b318b18c51754941c420c3cb24418820c2),(222,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step87722 : Forces 17 181 15 [1,3,0,0,0,8,10,0,0,9,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step87723 : Forces 17 181 15 [1,3,14,0,0,8,10,0,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step87724 : Forces 17 181 15 [1,3,0,14,0,8,10,0,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(286,p 0x4283588505a8db25a0e29062641483c718838c2),(857,p 0x42735864c5a8baa4a0e21061e314824418820c2),(571,p 0xb5ac990840529418c6)] ?_
  decide +kernel

theorem step87725 : Forces 17 181 15 [1,3,0,0,14,8,10,0,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x4283588505a8db25a0e2d061482913c718838c2),(667,p 0x2139ac3262d45d5250710830d24418820c2),(333,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step108058 : Forces 17 181 16 [1,3,0,0,0,8,10,14,0,9,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108059 : Forces 17 181 16 [1,3,15,0,0,8,10,14,0,9,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step108060 : Forces 17 181 16 [1,3,0,15,0,8,10,14,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 10000 [(290,p 0x2141ac4282d464c4a05a4e2d262a41483c718838c2),(869,p 0x109cd619316a2e525025271e314824418820c2),(145,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step108061 : Forces 17 181 16 [1,3,0,0,15,8,10,14,0,9,0,12,0,6,5,2] [] Required := by
  refine priced 137 [(6,p 0x2141ac4282d464c4a05a4e2d261492913c718838c2),(2,p 0x10a0d61b316a2e5250292712930f2c418820c2),(2,p 0x10a0d619316a2e5250292712930d24418820c2),(2,p 0x6b5a2d6b1494891c318818c2),(5,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step108062 : Forces 17 181 16 [1,3,0,0,0,8,10,14,15,9,0,12,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step108063 : Forces 17 181 16 [1,3,0,0,0,8,10,14,0,9,15,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step108064 : Forces 17 181 16 [1,3,0,0,0,8,10,14,0,9,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step87726 : Forces 17 181 15 [1,3,0,0,0,8,10,14,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108059⟩, step108060⟩, step108061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108062⟩, True.intro⟩, step108063⟩, True.intro⟩, step108064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87727 : Forces 17 181 15 [1,3,0,0,0,8,10,0,14,9,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x4283588505a86ad264b41c5a0c5513c718838c2),(833,p 0x42735864c5a85ad254941c420c3cd24418820c2),(278,p 0x6b5a5cb5a842103491c318818c2)] ?_
  decide +kernel

theorem step87728 : Forces 17 181 15 [1,3,0,0,0,8,10,0,0,9,14,12,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x42835841ab20d51b64b41c5a0c4d13c718838c2),(667,p 0x109cd61754941c420c3cd24418820c2),(333,p 0xd6b4aa2420e3491c318818c2)] ?_
  decide +kernel

theorem step87729 : Forces 17 181 15 [1,3,0,0,0,8,10,0,0,9,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71344 : Forces 17 181 14 [1,3,0,0,0,8,10,0,0,9,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step87722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87723⟩, step87724⟩, step87725⟩, True.intro⟩, True.intro⟩, step87726⟩, step87727⟩, True.intro⟩, step87728⟩, True.intro⟩, step87729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52467 : Forces 17 181 13 [1,3,0,0,0,8,10,0,0,9,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71344
  decide +kernel

theorem step52468 : Forces 17 181 13 [1,3,0,0,0,8,10,0,0,9,0,0,12,6,5,2] [] Required := by
  refine collision 5 7 12 14 18 ?_
  decide +kernel

theorem step28708 : Forces 17 181 12 [1,3,0,0,0,8,10,0,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52461⟩, step52462⟩, step52463⟩, True.intro⟩, True.intro⟩, step52464⟩, step52465⟩, True.intro⟩, step52466⟩, step52467⟩, step52468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11677 : Forces 17 181 11 [1,3,0,0,0,8,10,0,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28708
  decide +kernel

theorem step52469 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51931282e51cc4cf34618830c2),(4,p 0x10c309ab5192d282e51cc44f34618830c2),(12,p 0x10c2e9ab5192d282a49cc44f34518828c2),(8,p 0x10b6c98b51729282641cc3cb24418820c2),(4,p 0x36cb25ad429292239cc3491c318818c2),(2,p 0x36c96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52470 : Forces 17 181 13 [1,3,12,0,0,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b64b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step52471 : Forces 17 181 13 [1,3,0,12,0,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x86184d5a8c98941528e622414834618830c2),(416,p 0x85d64c5a8b94941320e61e314824418820c2),(417,p 0x85b64c5a8b94941320e61e314824418820c2),(417,p 0x325ad6)] ?_
  decide +kernel

end Pure17L181
