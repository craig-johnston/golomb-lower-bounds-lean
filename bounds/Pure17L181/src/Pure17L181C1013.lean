import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89058 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,12,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89059 : Forces 17 181 15 [1,3,14,0,0,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step110823 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,12,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step110824 : Forces 17 181 16 [1,3,15,14,0,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c294a)] ?_
  decide +kernel

theorem step110825 : Forces 17 181 16 [1,3,0,14,15,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(556,p 0x2141ac426ad4316932a94730939439c834618830c2),(277,p 0x2141ac3a62d431692ea92730839439c834618830c2),(278,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step139937 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139938 : Forces 17 181 17 [1,3,16,14,0,9,15,0,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163465 : Forces 17 181 18 [1,3,0,14,16,9,15,0,8,12,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163466 : Forces 17 181 18 [1,3,17,14,16,9,15,0,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163467 : Forces 17 181 18 [1,3,0,14,16,9,15,17,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163468 : Forces 17 181 18 [1,3,0,14,16,9,15,0,8,12,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step163469 : Forces 17 181 18 [1,3,0,14,16,9,15,0,8,12,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139939 : Forces 17 181 17 [1,3,0,14,16,9,15,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163467⟩, True.intro⟩, True.intro⟩, step163468⟩, True.intro⟩, step163469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139940 : Forces 17 181 17 [1,3,0,14,0,9,15,16,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step163470 : Forces 17 181 18 [1,3,0,14,0,9,15,0,8,12,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163471 : Forces 17 181 18 [1,3,17,14,0,9,15,0,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163472 : Forces 17 181 18 [1,3,0,14,17,9,15,0,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step174277 : Forces 17 181 19 [1,3,0,14,0,9,15,17,8,12,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174278 : Forces 17 181 19 [1,3,18,14,0,9,15,17,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step174279 : Forces 17 181 19 [1,3,0,14,18,9,15,17,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 32 ?_
  decide +kernel

theorem step174280 : Forces 17 181 19 [1,3,0,14,0,9,15,17,8,12,16,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step163473 : Forces 17 181 18 [1,3,0,14,0,9,15,17,8,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174278⟩, True.intro⟩, step174279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163474 : Forces 17 181 18 [1,3,0,14,0,9,15,0,8,12,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step139941 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163471⟩, True.intro⟩, step163472⟩, True.intro⟩, True.intro⟩, step163473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139942 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,12,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step110826 : Forces 17 181 16 [1,3,0,14,0,9,15,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139938⟩, True.intro⟩, step139939⟩, True.intro⟩, True.intro⟩, step139940⟩, True.intro⟩, True.intro⟩, step139941⟩, True.intro⟩, step139942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110827 : Forces 17 181 16 [1,3,0,14,0,9,0,15,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(323,p 0x2141ac426ad4316918b41728e626394834618830c2),(645,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(322,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step139943 : Forces 17 181 17 [1,3,0,14,0,9,0,0,8,12,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5465728e626394834618830c2),(4,p 0x10a0d6106ac6b545d728e622394834618830c2),(12,p 0x10a0d60e6ac6b545d524e622394834518828c2),(8,p 0x426b5855320e61e294824418820c2),(4,p 0x1ad691447398314a1c318818c2),(2,p 0x6b5a44739c294a1c318818c2)] ?_
  decide +kernel

theorem step139944 : Forces 17 181 17 [1,3,16,14,0,9,0,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step139945 : Forces 17 181 17 [1,3,0,14,16,9,0,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139946 : Forces 17 181 17 [1,3,0,14,0,9,16,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139947 : Forces 17 181 17 [1,3,0,14,0,9,0,16,8,12,15,10,0,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42835841ab1ad51528e622394834618830c2),(133,p 0x2141ac1cd59524e61e31482c518828c2),(267,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step139948 : Forces 17 181 17 [1,3,0,14,0,9,0,0,8,12,15,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step110828 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139944⟩, True.intro⟩, step139945⟩, True.intro⟩, step139946⟩, step139947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110829 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,12,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step89060 : Forces 17 181 15 [1,3,0,14,0,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110824⟩, True.intro⟩, step110825⟩, True.intro⟩, step110826⟩, step110827⟩, True.intro⟩, True.intro⟩, step110828⟩, True.intro⟩, step110829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89061 : Forces 17 181 15 [1,3,0,0,14,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835884d5a862d265528e612728f34618830c2),(370,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step110830 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,12,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step110831 : Forces 17 181 16 [1,3,15,0,0,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step139949 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139950 : Forces 17 181 17 [1,3,16,15,0,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163475 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,12,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163476 : Forces 17 181 18 [1,3,17,15,16,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163477 : Forces 17 181 18 [1,3,0,15,16,9,14,17,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163478 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,12,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step163479 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,12,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139951 : Forces 17 181 17 [1,3,0,15,16,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163477⟩, True.intro⟩, True.intro⟩, step163478⟩, True.intro⟩, step163479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139952 : Forces 17 181 17 [1,3,0,15,0,9,14,16,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac3262d431691e31482c418820c2),(1,p 0x16b58529418c6),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step163480 : Forces 17 181 18 [1,3,0,15,0,9,14,0,8,12,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163481 : Forces 17 181 18 [1,3,17,15,0,9,14,0,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step163482 : Forces 17 181 18 [1,3,0,15,17,9,14,0,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step163483 : Forces 17 181 18 [1,3,0,15,0,9,14,17,8,12,16,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac1e314824418820c2),(2,p 0x529418c6)] ?_
  decide +kernel

theorem step163484 : Forces 17 181 18 [1,3,0,15,0,9,14,0,8,12,16,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step139953 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,12,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163481⟩, True.intro⟩, step163482⟩, True.intro⟩, True.intro⟩, step163483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139954 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,12,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step110832 : Forces 17 181 16 [1,3,0,15,0,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139950⟩, True.intro⟩, step139951⟩, True.intro⟩, True.intro⟩, step139952⟩, True.intro⟩, True.intro⟩, step139953⟩, True.intro⟩, step139954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139955 : Forces 17 181 17 [1,3,0,0,15,9,14,0,8,12,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139956 : Forces 17 181 17 [1,3,16,0,15,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163485 : Forces 17 181 18 [1,3,0,16,15,9,14,0,8,12,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163486 : Forces 17 181 18 [1,3,17,16,15,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163487 : Forces 17 181 18 [1,3,0,16,15,9,14,17,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step174281 : Forces 17 181 19 [1,3,0,16,15,9,14,0,8,12,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174282 : Forces 17 181 19 [1,3,18,16,15,9,14,0,8,12,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174283 : Forces 17 181 19 [1,3,0,16,15,9,14,18,8,12,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step174284 : Forces 17 181 19 [1,3,0,16,15,9,14,0,8,12,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163488 : Forces 17 181 18 [1,3,0,16,15,9,14,0,8,12,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163489 : Forces 17 181 18 [1,3,0,16,15,9,14,0,8,12,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139957 : Forces 17 181 17 [1,3,0,16,15,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163487⟩, True.intro⟩, True.intro⟩, step163488⟩, True.intro⟩, step163489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139958 : Forces 17 181 17 [1,3,0,0,15,9,14,16,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139959 : Forces 17 181 17 [1,3,0,0,15,9,14,0,8,12,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step139960 : Forces 17 181 17 [1,3,0,0,15,9,14,0,8,12,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110833 : Forces 17 181 16 [1,3,0,0,15,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139956⟩, step139957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139958⟩, True.intro⟩, True.intro⟩, step139959⟩, True.intro⟩, step139960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110834 : Forces 17 181 16 [1,3,0,0,0,9,14,15,8,12,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step139961 : Forces 17 181 17 [1,3,0,0,0,9,14,0,8,12,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step139962 : Forces 17 181 17 [1,3,16,0,0,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163490 : Forces 17 181 18 [1,3,0,16,0,9,14,0,8,12,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163491 : Forces 17 181 18 [1,3,17,16,0,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step174285 : Forces 17 181 19 [1,3,0,16,17,9,14,0,8,12,15,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174286 : Forces 17 181 19 [1,3,18,16,17,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 37 ?_
  decide +kernel

theorem step174287 : Forces 17 181 19 [1,3,0,16,17,9,14,18,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step174288 : Forces 17 181 19 [1,3,0,16,17,9,14,0,8,12,15,10,18,6,5,2] [] Required := by
  refine collision 3 7 10 16 56 ?_
  decide +kernel

theorem step163492 : Forces 17 181 18 [1,3,0,16,17,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163493 : Forces 17 181 18 [1,3,0,16,0,9,14,17,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163494 : Forces 17 181 18 [1,3,0,16,0,9,14,0,8,12,15,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139963 : Forces 17 181 17 [1,3,0,16,0,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163491⟩, True.intro⟩, step163492⟩, True.intro⟩, True.intro⟩, step163493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139964 : Forces 17 181 17 [1,3,0,0,16,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step139965 : Forces 17 181 17 [1,3,0,0,0,9,14,16,8,12,15,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x4283583cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step139966 : Forces 17 181 17 [1,3,0,0,0,9,14,0,8,12,15,10,16,6,5,2] [] Required := by
  refine collision 9 11 12 15 27 ?_
  decide +kernel

theorem step110835 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,12,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139962⟩, step139963⟩, step139964⟩, True.intro⟩, True.intro⟩, step139965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110836 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,12,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89062 : Forces 17 181 15 [1,3,0,0,0,9,14,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110831⟩, step110832⟩, step110833⟩, True.intro⟩, True.intro⟩, step110834⟩, True.intro⟩, True.intro⟩, step110835⟩, True.intro⟩, step110836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89063 : Forces 17 181 15 [1,3,0,0,0,9,0,14,8,12,0,10,0,6,5,2] [] Required := by
  refine priced 9996 [(377,p 0x42835884d5a862d231682a51cc4cf34618830c2),(189,p 0x4283586cc5a862d22d682a49cc44f2c518828c2),(377,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(283,p 0xb5ac39ce2c91c318818c2),(283,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step89064 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,12,14,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step89065 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,12,0,10,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71511 : Forces 17 181 14 [1,3,0,0,0,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89059⟩, step89060⟩, step89061⟩, True.intro⟩, step89062⟩, step89063⟩, True.intro⟩, True.intro⟩, step89064⟩, True.intro⟩, step89065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53051 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,12,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71511
  decide +kernel

theorem step89066 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,0,12,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89067 : Forces 17 181 15 [1,3,14,0,0,9,0,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5111ce7162108)] ?_
  decide +kernel

theorem step89068 : Forces 17 181 15 [1,3,0,14,0,9,0,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab36629265528e622394834618830c2),(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step89069 : Forces 17 181 15 [1,3,0,0,14,9,0,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x42835841ab36629265728e612728f34618830c2),(185,p 0x42835841ab3662925d524e610728f34618830c2),(278,p 0x1ad69729492278e73091c318818c2),(92,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step110837 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,0,12,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step110838 : Forces 17 181 16 [1,3,15,0,0,9,14,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step139967 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,0,12,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step139968 : Forces 17 181 17 [1,3,16,15,0,9,14,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60f6acc98a497250712830f18a40a51852882942),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step139969 : Forces 17 181 17 [1,3,0,15,16,9,14,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 9998 [(577,p 0x8506b083566cc524c96838a4184a0a34618830c2),(192,p 0x8506b083566cc524b948389418420a34618830c2),(577,p 0xa52818c6)] ?_
  decide +kernel

theorem step163495 : Forces 17 181 18 [1,3,0,15,0,9,14,16,8,0,12,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step174289 : Forces 17 181 19 [1,3,17,15,0,9,14,16,8,0,12,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc52462902d4714a3131ca40c51862883142),(4,p 0x8506b083566cc5245a902d4714a3111ca40c51862883142),(12,p 0x42835839ab3662922d4814a3911ca40c51852882942),(8,p 0x2135ac325a9229481e2948),(4,p 0x6b5a5ca524314a),(2,p 0x1ad68a528294a)] ?_
  decide +kernel

theorem step174290 : Forces 17 181 19 [1,3,17,15,18,9,14,16,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c)] ?_
  decide +kernel

theorem step174291 : Forces 17 181 19 [1,3,17,15,0,9,14,16,8,18,12,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 30 ?_
  decide +kernel

theorem step174292 : Forces 17 181 19 [1,3,17,15,0,9,14,16,8,0,12,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 14 24 ?_
  decide +kernel

theorem step163496 : Forces 17 181 18 [1,3,17,15,0,9,14,16,8,0,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174291⟩, True.intro⟩, True.intro⟩, step174292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163497 : Forces 17 181 18 [1,3,0,15,17,9,14,16,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step163498 : Forces 17 181 18 [1,3,0,15,0,9,14,16,8,17,12,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step163499 : Forces 17 181 18 [1,3,0,15,0,9,14,16,8,0,12,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step139970 : Forces 17 181 17 [1,3,0,15,0,9,14,16,8,0,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163496⟩, True.intro⟩, step163497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163498⟩, True.intro⟩, True.intro⟩, step163499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163500 : Forces 17 181 18 [1,3,0,15,0,9,14,0,8,16,12,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163501 : Forces 17 181 18 [1,3,17,15,0,9,14,0,8,16,12,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step163502 : Forces 17 181 18 [1,3,0,15,17,9,14,0,8,16,12,10,0,6,5,2] [] Required := by
  refine priced 9998 [(577,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(192,p 0x2141ac20d58d6a8b948389418420a34618830c2)] ?_
  decide +kernel

theorem step163503 : Forces 17 181 18 [1,3,0,15,0,9,14,17,8,16,12,10,0,6,5,2] [] Required := by
  refine priced 61 [(4,p 0x8506b0835635aa26394834618830c2),(1,p 0x42835835ab1e314824418820c2)] ?_
  decide +kernel

theorem step163504 : Forces 17 181 18 [1,3,0,15,0,9,14,0,8,16,12,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step139971 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,16,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step163500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163501⟩, True.intro⟩, step163502⟩, True.intro⟩, True.intro⟩, step163503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139972 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,0,12,10,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step110839 : Forces 17 181 16 [1,3,0,15,0,9,14,0,8,0,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step139967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139968⟩, True.intro⟩, step139969⟩, True.intro⟩, True.intro⟩, step139970⟩, True.intro⟩, step139971⟩, True.intro⟩, True.intro⟩, step139972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110840 : Forces 17 181 16 [1,3,0,0,15,9,14,0,8,0,12,10,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(185,p 0x2141ac20d59b31492e520e250610828f34618830c2),(370,p 0x1ad69529491084091c318818c2)] ?_
  decide +kernel

theorem step110841 : Forces 17 181 16 [1,3,0,0,0,9,14,15,8,0,12,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110842 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,15,12,10,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step110843 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,0,12,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step89070 : Forces 17 181 15 [1,3,0,0,0,9,14,0,8,0,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step110837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110838⟩, step110839⟩, step110840⟩, True.intro⟩, True.intro⟩, step110841⟩, True.intro⟩, step110842⟩, True.intro⟩, True.intro⟩, step110843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89071 : Forces 17 181 15 [1,3,0,0,0,9,0,14,8,0,12,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step89072 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,14,12,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step89073 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,0,12,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524cae51cc4cf34618830c2),(4,p 0x6cc524bae51cc44f34618830c2),(12,p 0x6cc524baa49cc44f34518828c2),(8,p 0x64b524aa641cc3cb24418820c2),(4,p 0x5ca5248a239cc3491c318818c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71512 : Forces 17 181 14 [1,3,0,0,0,9,0,0,8,0,12,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89067⟩, step89068⟩, step89069⟩, True.intro⟩, step89070⟩, step89071⟩, True.intro⟩, step89072⟩, True.intro⟩, True.intro⟩, step89073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53052 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,0,12,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71512
  decide +kernel

theorem step53053 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,0,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11872 : Forces 17 181 11 [1,3,0,0,0,9,0,0,8,0,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x86184c524cae51cc4cf34618830c2),(51,p 0x8616cc524bae51cc44f34618830c2),(100,p 0x85f64c524bae49cc44f34518828c2),(244,p 0x85d64c524baa49cc44f34518828c2),(99,p 0x85d64c524baa49cc44f2c518828c2),(300,p 0x75964b524aa641cc3cd24418820c2),(191,p 0x6595ca5249a239cc34b24318818c2),(4,p 0x6595ca5249a239cc34b1c318818c2),(4,p 0x6595ca5248a239cc34b1c318818c2),(144,p 0x6595ca5248a239cc3491c318818c2),(78,p 0x657294a2239ce2c91c318818c2),(27,p 0xcae529444739c59218c6)] ?_
  decide +kernel

theorem step11873 : Forces 17 181 11 [1,3,0,0,0,0,9,0,8,0,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x218616cc524c9683954cf34618830c2),(4,p 0x218616cc524b96839544f34618830c2),(12,p 0x2185d6cc524b94839344f34518828c2),(8,p 0x216d964b524a9283913cb24418820c2),(4,p 0x1b6595ca524890838f3491c318818c2),(2,p 0x1b657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step11874 : Forces 17 181 11 [1,3,10,0,0,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11875 : Forces 17 181 11 [1,3,0,10,0,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x10c2fb262925ca41c9a2394834518828c2),(98,p 0x10c2eb262925ca41c9a2394834518828c2),(196,p 0x10c2eb262925ca41c99e39482c518828c2),(294,p 0x10c2db262925ca41c99e39482c518828c2),(98,p 0x10bedb262925ca41c99e39482c518828c2),(294,p 0x10b6cae5a9254941c89e314824418820c2),(589,p 0x195ca528318c)] ?_
  decide +kernel

theorem step53054 : Forces 17 181 13 [1,3,0,0,10,0,9,0,8,0,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41ca92628f34618830c2),(4,p 0x10c30b662925cb41ca90628f34618830c2),(12,p 0x10c2eb662925ca41c990628f34518828c2),(8,p 0x10b6cb25a9254941c88e628b24418820c2),(4,p 0xdb2cae529244841c78c62891c318818c2),(2,p 0x36cae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step53055 : Forces 17 181 13 [1,3,12,0,10,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b657294a1084063182108)] ?_
  decide +kernel

theorem step53056 : Forces 17 181 13 [1,3,0,12,10,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x86175b31492e520e4c8314398834518828c2),(454,p 0x8616d931492e520e4c831439882c518828c2),(152,p 0x85d6592d492a4a0e44731439882c518828c2),(151,p 0x195ca528318c),(152,p 0x5ca528318c),(151,p 0x2e5294),(152,p 0x5ad6)] ?_
  decide +kernel

theorem step53057 : Forces 17 181 13 [1,3,0,0,10,12,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x86175931492e520e250610828f2c518828c2),(477,p 0x1b657294a1084091c318818c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step53058 : Forces 17 181 13 [1,3,0,0,10,0,9,12,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(173,p 0x86185b314916a40b51ca92628f2c518828c2),(260,p 0x861759314916a40b51c992628f2c518828c2),(86,p 0x8616d9314916a40b51c990628f2c518828c2),(174,p 0x8616d9314916a40a51c990628f2c518828c2),(259,p 0x8616d92d4916a40a51c990628f2c518828c2),(174,p 0x1b6595ca52478c62891c318818c2),(303,p 0x1b657294a0c63091c318818c2)] ?_
  decide +kernel

theorem step89074 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,12,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89075 : Forces 17 181 15 [1,3,14,0,10,0,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step89076 : Forces 17 181 15 [1,3,0,14,10,0,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x430b662d431692e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step89077 : Forces 17 181 15 [1,3,0,0,10,14,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x430ba62d431692e520e250610828f2c518828c2),(477,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step89078 : Forces 17 181 15 [1,3,0,0,10,0,9,14,8,12,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(208,p 0x430ba62d4316916b40b59ca92628f2c518828c2),(521,p 0x430ba62d4316916b40b59c990628f2c518828c2),(209,p 0x2185b316a18b48b5a0990628f2c518828c2),(104,p 0x85964b5a878e628b1c318818c2),(156,p 0x6d964b5a878c62891c318818c2),(260,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step110844 : Forces 17 181 16 [1,3,0,0,10,0,9,0,8,12,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110845 : Forces 17 181 16 [1,3,15,0,10,0,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step110846 : Forces 17 181 16 [1,3,0,15,10,0,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2184e62c631431892e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step110847 : Forces 17 181 16 [1,3,0,0,10,15,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step110848 : Forces 17 181 16 [1,3,0,0,10,0,9,15,8,12,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110849 : Forces 17 181 16 [1,3,0,0,10,0,9,0,8,12,14,15,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b073565ca41c990628f2c518828c2),(477,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step110850 : Forces 17 181 16 [1,3,0,0,10,0,9,0,8,12,14,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step89079 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,12,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110845⟩, step110846⟩, True.intro⟩, step110847⟩, True.intro⟩, step110848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110849⟩, step110850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89080 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,12,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a862d25ca41c990628f2c518828c2),(477,p 0xd6b45ad621080c63091c318818c2),(952,p 0xb5ac318c)] ?_
  decide +kernel

theorem step89081 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,12,0,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71513 : Forces 17 181 14 [1,3,0,0,10,0,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89075⟩, step89076⟩, True.intro⟩, step89077⟩, True.intro⟩, step89078⟩, True.intro⟩, True.intro⟩, step89079⟩, step89080⟩, step89081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53059 : Forces 17 181 13 [1,3,0,0,10,0,9,0,8,12,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71513
  decide +kernel

theorem step89082 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,0,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89083 : Forces 17 181 15 [1,3,14,0,10,0,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step89084 : Forces 17 181 15 [1,3,0,14,10,0,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc59931492e520e4c831439882c518828c2),(278,p 0x42e98c5992d492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step110851 : Forces 17 181 16 [1,3,0,0,10,14,9,0,8,0,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step110852 : Forces 17 181 16 [1,3,15,0,10,14,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step110853 : Forces 17 181 16 [1,3,0,15,10,14,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x10c283166cc524b96838a4184a0a34618830c2),(277,p 0x10c2731664c524b948389418420a34618830c2)] ?_
  decide +kernel

theorem step110854 : Forces 17 181 16 [1,3,0,0,10,14,9,15,8,0,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110855 : Forces 17 181 16 [1,3,0,0,10,14,9,0,8,15,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step110856 : Forces 17 181 16 [1,3,0,0,10,14,9,0,8,0,12,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e250610828f2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step110857 : Forces 17 181 16 [1,3,0,0,10,14,9,0,8,0,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step89085 : Forces 17 181 15 [1,3,0,0,10,14,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110852⟩, step110853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110854⟩, True.intro⟩, step110855⟩, True.intro⟩, step110856⟩, step110857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89086 : Forces 17 181 15 [1,3,0,0,10,0,9,14,8,0,12,0,0,6,5,2] [] Required := by
  refine priced 33 [(3,p 0x4309cc599314916a40a51c990628f2c518828c2),(1,p 0xeb263165ca52478c628b1c318818c2),(1,p 0x36631854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step110858 : Forces 17 181 16 [1,3,0,0,10,0,9,0,8,14,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110859 : Forces 17 181 16 [1,3,15,0,10,0,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step110860 : Forces 17 181 16 [1,3,0,15,10,0,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2184e62c631431892e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step110861 : Forces 17 181 16 [1,3,0,0,10,15,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step110862 : Forces 17 181 16 [1,3,0,0,10,0,9,15,8,14,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110863 : Forces 17 181 16 [1,3,0,0,10,0,9,0,8,14,12,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073565ca41c990628f2c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step110864 : Forces 17 181 16 [1,3,0,0,10,0,9,0,8,14,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 15 26 ?_
  decide +kernel

theorem step89087 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,14,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110859⟩, step110860⟩, True.intro⟩, step110861⟩, True.intro⟩, step110862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110863⟩, step110864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89088 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,0,12,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925ca41c990628f2c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step89089 : Forces 17 181 15 [1,3,0,0,10,0,9,0,8,0,12,0,14,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x21418b3662925ca41c992628f34518828c2),(408,p 0x21398b3262925ca41c990628f34518828c2),(408,p 0x318c2e52924c841c78c628b1c318818c2),(205,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step71514 : Forces 17 181 14 [1,3,0,0,10,0,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89083⟩, step89084⟩, True.intro⟩, step89085⟩, True.intro⟩, step89086⟩, True.intro⟩, step89087⟩, True.intro⟩, step89088⟩, step89089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53060 : Forces 17 181 13 [1,3,0,0,10,0,9,0,8,0,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71514
  decide +kernel

theorem step53061 : Forces 17 181 13 [1,3,0,0,10,0,9,0,8,0,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(83,p 0x8506b10b662925ca41c992628f34518828c2),(82,p 0x8506b10b662925ca41c990628f34518828c2),(83,p 0x8506b10b262925ca41c990628f2c518828c2),(165,p 0x8506b0eb262925ca41c990628f2c518828c2),(496,p 0x8506b0db262925ca41c990628f2c518828c2),(83,p 0x8506b0db262925ca41c990628d2c518828c2),(909,p 0xb94a50631818c6),(82,p 0x5ad6)] ?_
  decide +kernel

theorem step53062 : Forces 17 181 13 [1,3,0,0,10,0,9,0,8,0,0,0,12,6,5,2] [] Required := by
  refine priced 10001 [(415,p 0x430ba62925cb41c992628f2c518828c2),(117,p 0x42eb25a925ca41c992628f2c518828c2),(181,p 0x42db25a9254941c88e628f2c518828c2),(117,p 0x42dae5a9254941c88e628f2c518828c2),(13,p 0x3acae5a9254941c78e628b24318818c2),(26,p 0x32bae52924c941c78e628b24318818c2),(65,p 0x32bae52924c941c78e628b1c318818c2),(13,p 0x32bae52924c941c78c628b1c318818c2),(39,p 0x32bae52924c841c78c628b1c318818c2),(570,p 0xcaeb94a48942078c628b1c318818c2),(104,p 0xcaea94a48942078c628b1c318818c2)] ?_
  decide +kernel

theorem step28774 : Forces 17 181 12 [1,3,0,0,10,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53055⟩, step53056⟩, True.intro⟩, step53057⟩, True.intro⟩, step53058⟩, True.intro⟩, step53059⟩, step53060⟩, step53061⟩, step53062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11876 : Forces 17 181 11 [1,3,0,0,10,0,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28774
  decide +kernel

theorem step53063 : Forces 17 181 13 [1,3,0,0,0,10,9,0,8,0,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30b6629264b41c520c4cf34618830c2),(4,p 0x10c30b662925cb41c520c44f34618830c2),(12,p 0x10c2eb662925ca41c4a0c44f34518828c2),(8,p 0x10b6cb25a9254941c420c3cb24418820c2),(4,p 0x6d9657294922420e3491c318818c2),(2,p 0x6d95ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step53064 : Forces 17 181 13 [1,3,12,0,0,10,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36cae52942108162108)] ?_
  decide +kernel

theorem step53065 : Forces 17 181 13 [1,3,0,12,0,10,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 40 [(1,p 0x86185b31492e5a0e29062641483c618830c2),(1,p 0x8616d931492a520e25061e39482c518828c2),(3,p 0x85d6592d492a4a0e21061e314824418820c2),(2,p 0xcae5294),(1,p 0x325ad6)] ?_
  decide +kernel

theorem step53066 : Forces 17 181 13 [1,3,0,0,12,10,9,0,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x86185b31492e5a0e290612828f34618830c2),(370,p 0x6d95d529491084091c318818c2),(370,p 0x5294)] ?_
  decide +kernel

theorem step53067 : Forces 17 181 13 [1,3,0,0,0,10,9,12,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(77,p 0x86185b314918a40b51c528c4d134618830c2),(359,p 0x86185b314918a40b51c528c4cf34618830c2),(77,p 0x861859314916a40a51c528c4cf34618830c2),(128,p 0x430b6c96a48a520528e44f24418820c2),(410,p 0x216d964b52452903cb24418820c2),(205,p 0x36cae52942c91c318818c2),(103,p 0xc6302108)] ?_
  decide +kernel

end Pure17L181
