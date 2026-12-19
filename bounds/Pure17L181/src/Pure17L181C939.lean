import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87810 : Forces 17 181 15 [1,3,0,0,0,8,0,0,12,9,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87811 : Forces 17 181 15 [1,3,14,0,0,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step108268 : Forces 17 181 16 [1,3,0,14,0,8,0,0,12,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step108269 : Forces 17 181 16 [1,3,15,14,0,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c294a)] ?_
  decide +kernel

theorem step108270 : Forces 17 181 16 [1,3,0,14,15,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step136469 : Forces 17 181 17 [1,3,0,14,0,8,15,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136470 : Forces 17 181 17 [1,3,16,14,0,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d692a420e21061e3148),(2857,p 0x16b588420294a)] ?_
  decide +kernel

theorem step160719 : Forces 17 181 18 [1,3,0,14,16,8,15,0,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160720 : Forces 17 181 18 [1,3,17,14,16,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160721 : Forces 17 181 18 [1,3,0,14,16,8,15,17,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step160722 : Forces 17 181 18 [1,3,0,14,16,8,15,0,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 38 ?_
  decide +kernel

theorem step160723 : Forces 17 181 18 [1,3,0,14,16,8,15,0,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step136471 : Forces 17 181 17 [1,3,0,14,16,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160721⟩, True.intro⟩, True.intro⟩, step160722⟩, True.intro⟩, step160723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160724 : Forces 17 181 18 [1,3,0,14,0,8,15,16,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160725 : Forces 17 181 18 [1,3,17,14,0,8,15,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160726 : Forces 17 181 18 [1,3,0,14,17,8,15,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step173369 : Forces 17 181 19 [1,3,0,14,0,8,15,16,12,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173370 : Forces 17 181 19 [1,3,18,14,0,8,15,16,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step173371 : Forces 17 181 19 [1,3,0,14,18,8,15,16,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step173372 : Forces 17 181 19 [1,3,0,14,0,8,15,16,12,9,17,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160727 : Forces 17 181 18 [1,3,0,14,0,8,15,16,12,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173370⟩, True.intro⟩, step173371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160728 : Forces 17 181 18 [1,3,0,14,0,8,15,16,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step136472 : Forces 17 181 17 [1,3,0,14,0,8,15,16,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160725⟩, True.intro⟩, step160726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160727⟩, True.intro⟩, step160728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160729 : Forces 17 181 18 [1,3,0,14,0,8,15,0,12,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160730 : Forces 17 181 18 [1,3,17,14,0,8,15,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step160731 : Forces 17 181 18 [1,3,0,14,17,8,15,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173373 : Forces 17 181 19 [1,3,0,14,0,8,15,17,12,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173374 : Forces 17 181 19 [1,3,18,14,0,8,15,17,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step173375 : Forces 17 181 19 [1,3,0,14,18,8,15,17,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173376 : Forces 17 181 19 [1,3,0,14,0,8,15,17,12,9,16,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step160732 : Forces 17 181 18 [1,3,0,14,0,8,15,17,12,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173374⟩, True.intro⟩, step173375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160733 : Forces 17 181 18 [1,3,0,14,0,8,15,0,12,9,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136473 : Forces 17 181 17 [1,3,0,14,0,8,15,0,12,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160730⟩, True.intro⟩, step160731⟩, True.intro⟩, True.intro⟩, step160732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136474 : Forces 17 181 17 [1,3,0,14,0,8,15,0,12,9,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step108271 : Forces 17 181 16 [1,3,0,14,0,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136470⟩, True.intro⟩, step136471⟩, True.intro⟩, True.intro⟩, step136472⟩, True.intro⟩, True.intro⟩, step136473⟩, True.intro⟩, step136474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136475 : Forces 17 181 17 [1,3,0,14,0,8,0,15,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136476 : Forces 17 181 17 [1,3,16,14,0,8,0,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x109ed619316a16b49320e61e3148),(769,p 0x109cd619316a16b49120e61a3148),(2308,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step136477 : Forces 17 181 17 [1,3,0,14,16,8,0,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step160734 : Forces 17 181 18 [1,3,0,14,0,8,16,15,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160735 : Forces 17 181 18 [1,3,17,14,0,8,16,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160736 : Forces 17 181 18 [1,3,0,14,17,8,16,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160737 : Forces 17 181 18 [1,3,0,14,0,8,16,15,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step160738 : Forces 17 181 18 [1,3,0,14,0,8,16,15,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step136478 : Forces 17 181 17 [1,3,0,14,0,8,16,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160735⟩, True.intro⟩, step160736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160737⟩, True.intro⟩, step160738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136479 : Forces 17 181 17 [1,3,0,14,0,8,0,15,12,9,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51528e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step136480 : Forces 17 181 17 [1,3,0,14,0,8,0,15,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step108272 : Forces 17 181 16 [1,3,0,14,0,8,0,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136476⟩, True.intro⟩, step136477⟩, True.intro⟩, step136478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136479⟩, True.intro⟩, step136480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108273 : Forces 17 181 16 [1,3,0,14,0,8,0,0,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735465528e622394834618830c2),(715,p 0x88e738529418c6),(714,p 0x44739c18c6)] ?_
  decide +kernel

theorem step108274 : Forces 17 181 16 [1,3,0,14,0,8,0,0,12,9,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87812 : Forces 17 181 15 [1,3,0,14,0,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108269⟩, True.intro⟩, step108270⟩, True.intro⟩, step108271⟩, step108272⟩, True.intro⟩, True.intro⟩, step108273⟩, True.intro⟩, step108274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108275 : Forces 17 181 16 [1,3,0,0,14,8,0,0,12,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step108276 : Forces 17 181 16 [1,3,15,0,14,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step108277 : Forces 17 181 16 [1,3,0,15,14,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x2141ac426ad4316932a94730939439c834618830c2),(208,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(208,p 0x2141ac3a62d431692ea94730839439c834618830c2),(417,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step136481 : Forces 17 181 17 [1,3,0,0,14,8,15,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136482 : Forces 17 181 17 [1,3,16,0,14,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step160739 : Forces 17 181 18 [1,3,0,16,14,8,15,0,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160740 : Forces 17 181 18 [1,3,17,16,14,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160741 : Forces 17 181 18 [1,3,0,16,14,8,15,17,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step160742 : Forces 17 181 18 [1,3,0,16,14,8,15,0,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 38 ?_
  decide +kernel

theorem step160743 : Forces 17 181 18 [1,3,0,16,14,8,15,0,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step136483 : Forces 17 181 17 [1,3,0,16,14,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160741⟩, True.intro⟩, True.intro⟩, step160742⟩, True.intro⟩, step160743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136484 : Forces 17 181 17 [1,3,0,0,14,8,15,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step136485 : Forces 17 181 17 [1,3,0,0,14,8,15,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step136486 : Forces 17 181 17 [1,3,0,0,14,8,15,0,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 4 6 12 14 22 ?_
  decide +kernel

theorem step108278 : Forces 17 181 16 [1,3,0,0,14,8,15,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136482⟩, step136483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136484⟩, True.intro⟩, True.intro⟩, step136485⟩, True.intro⟩, step136486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136487 : Forces 17 181 17 [1,3,0,0,14,8,0,15,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136488 : Forces 17 181 17 [1,3,16,0,14,8,0,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(454,p 0x8506b0c98b50b5a4990730739468841842082102),(1364,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step136489 : Forces 17 181 17 [1,3,0,16,14,8,0,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x10a0d61f356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step160744 : Forces 17 181 18 [1,3,0,0,14,8,16,15,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160745 : Forces 17 181 18 [1,3,17,0,14,8,16,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160746 : Forces 17 181 18 [1,3,0,17,14,8,16,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160747 : Forces 17 181 18 [1,3,0,0,14,8,16,15,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step160748 : Forces 17 181 18 [1,3,0,0,14,8,16,15,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step136490 : Forces 17 181 17 [1,3,0,0,14,8,16,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160745⟩, step160746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160747⟩, True.intro⟩, step160748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136491 : Forces 17 181 17 [1,3,0,0,14,8,0,15,12,9,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51728e612728f34618830c2),(357,p 0xe73891c318818c2),(358,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step136492 : Forces 17 181 17 [1,3,0,0,14,8,0,15,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step108279 : Forces 17 181 16 [1,3,0,0,14,8,0,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136488⟩, step136489⟩, True.intro⟩, True.intro⟩, step136490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136491⟩, True.intro⟩, step136492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108280 : Forces 17 181 16 [1,3,0,0,14,8,0,0,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 10003 [(351,p 0x10a0d6106ac735465728e612728f34618830c2),(351,p 0x10a0d6106ac6b5465528e612728f34618830c2),(526,p 0x35ad2278e73091c318818c2),(176,p 0x739c2108)] ?_
  decide +kernel

theorem step108281 : Forces 17 181 16 [1,3,0,0,14,8,0,0,12,9,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87813 : Forces 17 181 15 [1,3,0,0,14,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108276⟩, step108277⟩, True.intro⟩, True.intro⟩, step108278⟩, step108279⟩, True.intro⟩, True.intro⟩, step108280⟩, True.intro⟩, step108281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108282 : Forces 17 181 16 [1,3,0,0,0,8,14,0,12,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step108283 : Forces 17 181 16 [1,3,15,0,0,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step136493 : Forces 17 181 17 [1,3,0,15,0,8,14,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step136494 : Forces 17 181 17 [1,3,16,15,0,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x213dac3262d42d692a420e21061e3148),(2857,p 0x16b588420294a)] ?_
  decide +kernel

theorem step160749 : Forces 17 181 18 [1,3,0,15,16,8,14,0,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160750 : Forces 17 181 18 [1,3,17,15,16,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160751 : Forces 17 181 18 [1,3,0,15,16,8,14,17,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step160752 : Forces 17 181 18 [1,3,0,15,16,8,14,0,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step160753 : Forces 17 181 18 [1,3,0,15,16,8,14,0,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step136495 : Forces 17 181 17 [1,3,0,15,16,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160751⟩, True.intro⟩, True.intro⟩, step160752⟩, True.intro⟩, step160753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160754 : Forces 17 181 18 [1,3,0,15,0,8,14,16,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160755 : Forces 17 181 18 [1,3,17,15,0,8,14,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step173377 : Forces 17 181 19 [1,3,0,15,17,8,14,16,12,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173378 : Forces 17 181 19 [1,3,18,15,17,8,14,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step173379 : Forces 17 181 19 [1,3,0,15,17,8,14,16,12,9,18,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step173380 : Forces 17 181 19 [1,3,0,15,17,8,14,16,12,9,0,10,18,6,5,2] [] Required := by
  refine collision 4 7 11 15 39 ?_
  decide +kernel

theorem step160756 : Forces 17 181 18 [1,3,0,15,17,8,14,16,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173379⟩, True.intro⟩, step173380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160757 : Forces 17 181 18 [1,3,0,15,0,8,14,16,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step160758 : Forces 17 181 18 [1,3,0,15,0,8,14,16,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136496 : Forces 17 181 17 [1,3,0,15,0,8,14,16,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160755⟩, True.intro⟩, step160756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160757⟩, True.intro⟩, step160758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160759 : Forces 17 181 18 [1,3,0,15,0,8,14,0,12,9,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160760 : Forces 17 181 18 [1,3,17,15,0,8,14,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step160761 : Forces 17 181 18 [1,3,0,15,17,8,14,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step173381 : Forces 17 181 19 [1,3,0,15,0,8,14,17,12,9,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173382 : Forces 17 181 19 [1,3,18,15,0,8,14,17,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step173383 : Forces 17 181 19 [1,3,0,15,18,8,14,17,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step173384 : Forces 17 181 19 [1,3,0,15,0,8,14,17,12,9,16,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160762 : Forces 17 181 18 [1,3,0,15,0,8,14,17,12,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173382⟩, True.intro⟩, step173383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160763 : Forces 17 181 18 [1,3,0,15,0,8,14,0,12,9,16,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136497 : Forces 17 181 17 [1,3,0,15,0,8,14,0,12,9,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160760⟩, True.intro⟩, step160761⟩, True.intro⟩, True.intro⟩, step160762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136498 : Forces 17 181 17 [1,3,0,15,0,8,14,0,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108284 : Forces 17 181 16 [1,3,0,15,0,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136494⟩, True.intro⟩, step136495⟩, True.intro⟩, True.intro⟩, step136496⟩, True.intro⟩, True.intro⟩, step136497⟩, True.intro⟩, step136498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136499 : Forces 17 181 17 [1,3,0,0,15,8,14,0,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step136500 : Forces 17 181 17 [1,3,16,0,15,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step160764 : Forces 17 181 18 [1,3,0,16,15,8,14,0,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step160765 : Forces 17 181 18 [1,3,17,16,15,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160766 : Forces 17 181 18 [1,3,0,16,15,8,14,17,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step173385 : Forces 17 181 19 [1,3,0,16,15,8,14,0,12,9,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173386 : Forces 17 181 19 [1,3,18,16,15,8,14,0,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 38 ?_
  decide +kernel

theorem step173387 : Forces 17 181 19 [1,3,0,16,15,8,14,18,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 39 ?_
  decide +kernel

theorem step173388 : Forces 17 181 19 [1,3,0,16,15,8,14,0,12,9,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step160767 : Forces 17 181 18 [1,3,0,16,15,8,14,0,12,9,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160768 : Forces 17 181 18 [1,3,0,16,15,8,14,0,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136501 : Forces 17 181 17 [1,3,0,16,15,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160766⟩, True.intro⟩, True.intro⟩, step160767⟩, True.intro⟩, step160768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136502 : Forces 17 181 17 [1,3,0,0,15,8,14,16,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step136503 : Forces 17 181 17 [1,3,0,0,15,8,14,0,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step136504 : Forces 17 181 17 [1,3,0,0,15,8,14,0,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108285 : Forces 17 181 16 [1,3,0,0,15,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136500⟩, step136501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136502⟩, True.intro⟩, True.intro⟩, step136503⟩, True.intro⟩, step136504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136505 : Forces 17 181 17 [1,3,0,0,0,8,14,15,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136506 : Forces 17 181 17 [1,3,16,0,0,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x2141ac3262d42d691e68841842082102),(589,p 0x1ad6992d6a1a2108),(2353,p 0x2d6b162108)] ?_
  decide +kernel

theorem step160769 : Forces 17 181 18 [1,3,0,16,0,8,14,15,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160770 : Forces 17 181 18 [1,3,17,16,0,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160771 : Forces 17 181 18 [1,3,0,16,17,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160772 : Forces 17 181 18 [1,3,0,16,0,8,14,15,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step160773 : Forces 17 181 18 [1,3,0,16,0,8,14,15,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 11 13 27 ?_
  decide +kernel

theorem step136507 : Forces 17 181 17 [1,3,0,16,0,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160770⟩, True.intro⟩, step160771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160772⟩, True.intro⟩, step160773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160774 : Forces 17 181 18 [1,3,0,0,16,8,14,15,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160775 : Forces 17 181 18 [1,3,17,0,16,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160776 : Forces 17 181 18 [1,3,0,17,16,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160777 : Forces 17 181 18 [1,3,0,0,16,8,14,15,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step160778 : Forces 17 181 18 [1,3,0,0,16,8,14,15,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 38 ?_
  decide +kernel

theorem step136508 : Forces 17 181 17 [1,3,0,0,16,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160775⟩, step160776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160777⟩, True.intro⟩, step160778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136509 : Forces 17 181 17 [1,3,0,0,0,8,14,15,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step136510 : Forces 17 181 17 [1,3,0,0,0,8,14,15,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step108286 : Forces 17 181 16 [1,3,0,0,0,8,14,15,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136506⟩, step136507⟩, step136508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136509⟩, True.intro⟩, step136510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136511 : Forces 17 181 17 [1,3,0,0,0,8,14,0,12,9,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step136512 : Forces 17 181 17 [1,3,16,0,0,8,14,0,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step160779 : Forces 17 181 18 [1,3,0,16,0,8,14,0,12,9,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step160780 : Forces 17 181 18 [1,3,17,16,0,8,14,0,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 36 ?_
  decide +kernel

theorem step160781 : Forces 17 181 18 [1,3,0,16,17,8,14,0,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step173389 : Forces 17 181 19 [1,3,0,16,0,8,14,17,12,9,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step173390 : Forces 17 181 19 [1,3,18,16,0,8,14,17,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step173391 : Forces 17 181 19 [1,3,0,16,18,8,14,17,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 34 ?_
  decide +kernel

theorem step173392 : Forces 17 181 19 [1,3,0,16,0,8,14,17,12,9,15,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step160782 : Forces 17 181 18 [1,3,0,16,0,8,14,17,12,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173390⟩, True.intro⟩, step173391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160783 : Forces 17 181 18 [1,3,0,16,0,8,14,0,12,9,15,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136513 : Forces 17 181 17 [1,3,0,16,0,8,14,0,12,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160780⟩, True.intro⟩, step160781⟩, True.intro⟩, True.intro⟩, step160782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136514 : Forces 17 181 17 [1,3,0,0,16,8,14,0,12,9,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step136515 : Forces 17 181 17 [1,3,0,0,0,8,14,16,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(127,p 0x2141ac20d5906a873525513c618830c2),(379,p 0x2141ac20d5906a86b524cf34618830c2),(1266,p 0x6b5a3491c318818c2)] ?_
  decide +kernel

theorem step136516 : Forces 17 181 17 [1,3,0,0,0,8,14,0,12,9,15,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108287 : Forces 17 181 16 [1,3,0,0,0,8,14,0,12,9,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136512⟩, step136513⟩, step136514⟩, True.intro⟩, True.intro⟩, step136515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108288 : Forces 17 181 16 [1,3,0,0,0,8,14,0,12,9,0,10,15,6,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step87814 : Forces 17 181 15 [1,3,0,0,0,8,14,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108283⟩, step108284⟩, step108285⟩, True.intro⟩, True.intro⟩, step108286⟩, True.intro⟩, True.intro⟩, step108287⟩, True.intro⟩, step108288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108289 : Forces 17 181 16 [1,3,0,0,0,8,0,14,12,9,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108290 : Forces 17 181 16 [1,3,15,0,0,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step136517 : Forces 17 181 17 [1,3,0,15,0,8,0,14,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step136518 : Forces 17 181 17 [1,3,16,15,0,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 35 ?_
  decide +kernel

theorem step160784 : Forces 17 181 18 [1,3,0,15,16,8,0,14,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step160785 : Forces 17 181 18 [1,3,17,15,16,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160786 : Forces 17 181 18 [1,3,0,15,16,8,17,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160787 : Forces 17 181 18 [1,3,0,15,16,8,0,14,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160788 : Forces 17 181 18 [1,3,0,15,16,8,0,14,12,9,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a18b48c5a0b94730939439c834618830c2),(4,p 0x21356a18b48b5a0b94730839439c834618830c2),(12,p 0x1d356a18b48b5a0a92730839439c834518828c2),(8,p 0x64c5a85ad24c839839ca24418820c2),(4,p 0x192d6a2239cc1c318818c2),(2,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step136519 : Forces 17 181 17 [1,3,0,15,16,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160787⟩, True.intro⟩, step160788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160789 : Forces 17 181 18 [1,3,0,15,0,8,16,14,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160790 : Forces 17 181 18 [1,3,17,15,0,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step173393 : Forces 17 181 19 [1,3,0,15,17,8,16,14,12,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173394 : Forces 17 181 19 [1,3,18,15,17,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step177079 : Forces 17 181 20 [1,3,0,15,17,8,16,14,12,9,18,10,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177080 : Forces 17 181 20 [1,3,19,15,17,8,16,14,12,9,18,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 37 ?_
  decide +kernel

theorem step177081 : Forces 17 181 20 [1,3,0,15,17,8,16,14,12,9,18,10,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step173395 : Forces 17 181 19 [1,3,0,15,17,8,16,14,12,9,18,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173396 : Forces 17 181 19 [1,3,0,15,17,8,16,14,12,9,0,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160791 : Forces 17 181 18 [1,3,0,15,17,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173395⟩, True.intro⟩, step173396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160792 : Forces 17 181 18 [1,3,0,15,0,8,16,14,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160793 : Forces 17 181 18 [1,3,0,15,0,8,16,14,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136520 : Forces 17 181 17 [1,3,0,15,0,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160790⟩, True.intro⟩, step160791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160792⟩, True.intro⟩, step160793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136521 : Forces 17 181 17 [1,3,0,15,0,8,0,14,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136522 : Forces 17 181 17 [1,3,0,15,0,8,0,14,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step108291 : Forces 17 181 16 [1,3,0,15,0,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136518⟩, True.intro⟩, step136519⟩, True.intro⟩, step136520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136521⟩, True.intro⟩, step136522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136523 : Forces 17 181 17 [1,3,0,0,15,8,0,14,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136524 : Forces 17 181 17 [1,3,16,0,15,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x10a0d621396a18b48c5a0a94730939478c41862083102),(454,p 0x8506b0c98b50b5a4990730739468841842082102),(1364,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step160794 : Forces 17 181 18 [1,3,0,16,15,8,0,14,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step160795 : Forces 17 181 18 [1,3,17,16,15,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160796 : Forces 17 181 18 [1,3,0,16,15,8,17,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step160797 : Forces 17 181 18 [1,3,0,16,15,8,0,14,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160798 : Forces 17 181 18 [1,3,0,16,15,8,0,14,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step136525 : Forces 17 181 17 [1,3,0,16,15,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160797⟩, True.intro⟩, step160798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160799 : Forces 17 181 18 [1,3,0,0,15,8,16,14,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160800 : Forces 17 181 18 [1,3,17,0,15,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step173397 : Forces 17 181 19 [1,3,0,17,15,8,16,14,12,9,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step173398 : Forces 17 181 19 [1,3,18,17,15,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step173399 : Forces 17 181 19 [1,3,0,17,15,8,16,14,12,9,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step173400 : Forces 17 181 19 [1,3,0,17,15,8,16,14,12,9,0,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step160801 : Forces 17 181 18 [1,3,0,17,15,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step173397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173399⟩, True.intro⟩, step173400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160802 : Forces 17 181 18 [1,3,0,0,15,8,16,14,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160803 : Forces 17 181 18 [1,3,0,0,15,8,16,14,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136526 : Forces 17 181 17 [1,3,0,0,15,8,16,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160800⟩, step160801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160802⟩, True.intro⟩, step160803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136527 : Forces 17 181 17 [1,3,0,0,15,8,0,14,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136528 : Forces 17 181 17 [1,3,0,0,15,8,0,14,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step108292 : Forces 17 181 16 [1,3,0,0,15,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136524⟩, step136525⟩, True.intro⟩, True.intro⟩, step136526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136527⟩, True.intro⟩, step136528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136529 : Forces 17 181 17 [1,3,0,0,0,8,15,14,12,9,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step136530 : Forces 17 181 17 [1,3,16,0,0,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x2141ac3262d42d691e68841842082102),(589,p 0x1ad6992d6a1a2108),(2353,p 0x2d6b162108)] ?_
  decide +kernel

theorem step160804 : Forces 17 181 18 [1,3,0,16,0,8,15,14,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step160805 : Forces 17 181 18 [1,3,17,16,0,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160806 : Forces 17 181 18 [1,3,0,16,17,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160807 : Forces 17 181 18 [1,3,0,16,0,8,15,14,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160808 : Forces 17 181 18 [1,3,0,16,0,8,15,14,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136531 : Forces 17 181 17 [1,3,0,16,0,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160805⟩, True.intro⟩, step160806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160807⟩, True.intro⟩, step160808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160809 : Forces 17 181 18 [1,3,0,0,16,8,15,14,12,9,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step160810 : Forces 17 181 18 [1,3,17,0,16,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step160811 : Forces 17 181 18 [1,3,0,17,16,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 41 ?_
  decide +kernel

theorem step160812 : Forces 17 181 18 [1,3,0,0,16,8,15,14,12,9,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step160813 : Forces 17 181 18 [1,3,0,0,16,8,15,14,12,9,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136532 : Forces 17 181 17 [1,3,0,0,16,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step160809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160810⟩, step160811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160812⟩, True.intro⟩, step160813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136533 : Forces 17 181 17 [1,3,0,0,0,8,15,14,12,9,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136534 : Forces 17 181 17 [1,3,0,0,0,8,15,14,12,9,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step108293 : Forces 17 181 16 [1,3,0,0,0,8,15,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step136529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136530⟩, step136531⟩, step136532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136533⟩, True.intro⟩, step136534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108294 : Forces 17 181 16 [1,3,0,0,0,8,0,14,12,9,15,10,0,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x8506b0835639aa2e51cc44f34618830c2),(344,p 0x35ad2239cc3491c318818c2),(345,p 0x739c59218c6),(345,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step108295 : Forces 17 181 16 [1,3,0,0,0,8,0,14,12,9,0,10,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step87815 : Forces 17 181 15 [1,3,0,0,0,8,0,14,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step108289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108290⟩, step108291⟩, step108292⟩, True.intro⟩, step108293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108294⟩, True.intro⟩, step108295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87816 : Forces 17 181 15 [1,3,0,0,0,8,0,0,12,9,14,10,0,6,5,2] [] Required := by
  refine priced 10007 [(278,p 0x42835841ab20d50d6a4cae51cc4cf34618830c2),(278,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(1111,p 0xd6b499e39cc3491c318818c2),(555,p 0x739c2108)] ?_
  decide +kernel

theorem step87817 : Forces 17 181 15 [1,3,0,0,0,8,0,0,12,9,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71355 : Forces 17 181 14 [1,3,0,0,0,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step87810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87811⟩, step87812⟩, step87813⟩, True.intro⟩, step87814⟩, step87815⟩, True.intro⟩, True.intro⟩, step87816⟩, True.intro⟩, step87817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52493 : Forces 17 181 13 [1,3,0,0,0,8,0,0,12,9,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71355
  decide +kernel

theorem step52494 : Forces 17 181 13 [1,3,0,0,0,8,0,0,0,9,12,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc44f34618830c2),(666,p 0x2a89e39cc2c91c318818c2),(667,p 0x111ce7162108)] ?_
  decide +kernel

theorem step52495 : Forces 17 181 13 [1,3,0,0,0,8,0,0,0,9,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11682 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,9,0,0,10,6,5,2] [] Required := by
  refine priced 10003 [(527,p 0x861356a32bae51cc44f34618830c2),(55,p 0x85f356a32baa49cc44f34518828c2),(18,p 0x85d356a32baa49cc44f34518828c2),(55,p 0x85d356a2eaa641cc3cd24418820c2),(200,p 0x7592d6a2eaa641cc3cd24418820c2),(54,p 0x7592d6a2eaa641cc34b24418820c2),(182,p 0x6d92d6a2aaa239cc34b1c318818c2),(182,p 0x6572d6a2a8a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11683 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,9,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2cae51cc4cf34618830c2),(4,p 0x2185062cdb2bae51cc44f34618830c2),(12,p 0x2184e62cdb2baa49cc44f34518828c2),(8,p 0x216cc62ccaeaa641cc3cb24418820c2),(4,p 0x1b64c62cbaa8a239cc3491c318818c2),(2,p 0x1b318c2a9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11684 : Forces 17 181 11 [1,3,10,0,0,8,0,0,0,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

end Pure17L181
