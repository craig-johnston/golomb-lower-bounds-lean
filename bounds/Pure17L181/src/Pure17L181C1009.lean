import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89010 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,10,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89011 : Forces 17 181 15 [1,3,14,0,0,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step110697 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step110698 : Forces 17 181 16 [1,3,15,14,0,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step139739 : Forces 17 181 17 [1,3,0,14,15,9,0,0,8,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step139740 : Forces 17 181 17 [1,3,16,14,15,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x10a0d621416a18b49964b39851ca24e410718738839c2),(46,p 0x4283588505a862d265928e612728839039c6),(2,p 0x42835884f5a862d265728e612728839039c6),(78,p 0x2141ac426ad431692eb94730839439c8),(321,p 0x2141ac4262d431692ea92730839439c8),(379,p 0x109ed619316a16b4954c839839ca),(81,p 0x109ad619316a16b4954c839839ca),(308,p 0x20d6992d6a16b49544739839ca),(14,p 0x1ad68b5ac8a239cc),(29,p 0x6b5a2d6b2239ce),(978,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step163310 : Forces 17 181 18 [1,3,0,14,15,9,16,0,8,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163311 : Forces 17 181 18 [1,3,17,14,15,9,16,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step163312 : Forces 17 181 18 [1,3,0,14,15,9,16,17,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163313 : Forces 17 181 18 [1,3,0,14,15,9,16,0,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step163314 : Forces 17 181 18 [1,3,0,14,15,9,16,0,8,10,0,12,17,6,5,2] [] Required := by
  refine collision 4 7 11 15 40 ?_
  decide +kernel

theorem step139741 : Forces 17 181 17 [1,3,0,14,15,9,16,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163312⟩, True.intro⟩, True.intro⟩, step163313⟩, True.intro⟩, step163314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139742 : Forces 17 181 17 [1,3,0,14,15,9,0,16,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139743 : Forces 17 181 17 [1,3,0,14,15,9,0,0,8,10,16,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step139744 : Forces 17 181 17 [1,3,0,14,15,9,0,0,8,10,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110699 : Forces 17 181 16 [1,3,0,14,15,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139741⟩, step139742⟩, True.intro⟩, True.intro⟩, step139743⟩, True.intro⟩, step139744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139745 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139746 : Forces 17 181 17 [1,3,16,14,0,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step163315 : Forces 17 181 18 [1,3,0,14,16,9,15,0,8,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163316 : Forces 17 181 18 [1,3,17,14,16,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step163317 : Forces 17 181 18 [1,3,0,14,16,9,15,17,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163318 : Forces 17 181 18 [1,3,0,14,16,9,15,0,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step163319 : Forces 17 181 18 [1,3,0,14,16,9,15,0,8,10,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139747 : Forces 17 181 17 [1,3,0,14,16,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163317⟩, True.intro⟩, True.intro⟩, step163318⟩, True.intro⟩, step163319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139748 : Forces 17 181 17 [1,3,0,14,0,9,15,16,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step139749 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,10,16,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac2a4a0e21061e314824418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step139750 : Forces 17 181 17 [1,3,0,14,0,9,15,0,8,10,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step110700 : Forces 17 181 16 [1,3,0,14,0,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139746⟩, True.intro⟩, step139747⟩, True.intro⟩, True.intro⟩, step139748⟩, True.intro⟩, True.intro⟩, step139749⟩, True.intro⟩, step139750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110701 : Forces 17 181 16 [1,3,0,14,0,9,0,15,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 9997 [(238,p 0x2141ac4272d4356918b41728e626394834618830c2),(238,p 0x2141ac3662d4316916b41524e61e31482c518828c2),(714,p 0x109cd619316a16b49320e61e314824418820c2),(715,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step110702 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,10,15,12,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x2141ac20d58e6a86b5265728e626394834618830c2),(196,p 0x2141ac20d58e6a86b5265528e622394834618830c2),(588,p 0x427b5855320e61e314824418820c2),(1373,p 0x88e738529418c6),(392,p 0xe738529418c6)] ?_
  decide +kernel

theorem step110703 : Forces 17 181 16 [1,3,0,14,0,9,0,0,8,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step89012 : Forces 17 181 15 [1,3,0,14,0,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110698⟩, True.intro⟩, step110699⟩, True.intro⟩, step110700⟩, step110701⟩, True.intro⟩, True.intro⟩, step110702⟩, True.intro⟩, step110703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110704 : Forces 17 181 16 [1,3,0,0,14,9,0,0,8,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step110705 : Forces 17 181 16 [1,3,15,0,14,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step139751 : Forces 17 181 17 [1,3,0,15,14,9,0,0,8,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step139752 : Forces 17 181 17 [1,3,16,15,14,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b2239ce)] ?_
  decide +kernel

theorem step163320 : Forces 17 181 18 [1,3,0,15,14,9,16,0,8,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163321 : Forces 17 181 18 [1,3,17,15,14,9,16,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step163322 : Forces 17 181 18 [1,3,0,15,14,9,16,17,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163323 : Forces 17 181 18 [1,3,0,15,14,9,16,0,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step163324 : Forces 17 181 18 [1,3,0,15,14,9,16,0,8,10,0,12,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step139753 : Forces 17 181 17 [1,3,0,15,14,9,16,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163322⟩, True.intro⟩, True.intro⟩, step163323⟩, True.intro⟩, step163324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139754 : Forces 17 181 17 [1,3,0,15,14,9,0,16,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(455,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(454,p 0x10a0d61b316a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step139755 : Forces 17 181 17 [1,3,0,15,14,9,0,0,8,10,16,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 38 ?_
  decide +kernel

theorem step139756 : Forces 17 181 17 [1,3,0,15,14,9,0,0,8,10,0,12,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step110706 : Forces 17 181 16 [1,3,0,15,14,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139753⟩, step139754⟩, True.intro⟩, True.intro⟩, step139755⟩, True.intro⟩, step139756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139757 : Forces 17 181 17 [1,3,0,0,14,9,15,0,8,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139758 : Forces 17 181 17 [1,3,16,0,14,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step163325 : Forces 17 181 18 [1,3,0,16,14,9,15,0,8,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163326 : Forces 17 181 18 [1,3,17,16,14,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step163327 : Forces 17 181 18 [1,3,0,16,14,9,15,17,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0d621396a18b48c5a05ace34618830c2),(732,p 0x8506b0d98b50c5a45ad02c518828c2),(487,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step163328 : Forces 17 181 18 [1,3,0,16,14,9,15,0,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step163329 : Forces 17 181 18 [1,3,0,16,14,9,15,0,8,10,0,12,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step139759 : Forces 17 181 17 [1,3,0,16,14,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163327⟩, True.intro⟩, True.intro⟩, step163328⟩, True.intro⟩, step163329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139760 : Forces 17 181 17 [1,3,0,0,14,9,15,16,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step139761 : Forces 17 181 17 [1,3,0,0,14,9,15,0,8,10,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step139762 : Forces 17 181 17 [1,3,0,0,14,9,15,0,8,10,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110707 : Forces 17 181 16 [1,3,0,0,14,9,15,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139758⟩, step139759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139760⟩, True.intro⟩, True.intro⟩, step139761⟩, True.intro⟩, step139762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110708 : Forces 17 181 16 [1,3,0,0,14,9,0,15,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step110709 : Forces 17 181 16 [1,3,0,0,14,9,0,0,8,10,15,12,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x2141ac20d58e6a86b5265728e612728f34618830c2),(323,p 0xd6b488e73891c318818c2),(645,p 0x111ce71218c6),(645,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step110710 : Forces 17 181 16 [1,3,0,0,14,9,0,0,8,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89013 : Forces 17 181 15 [1,3,0,0,14,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110705⟩, step110706⟩, True.intro⟩, True.intro⟩, step110707⟩, step110708⟩, True.intro⟩, True.intro⟩, step110709⟩, True.intro⟩, step110710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110711 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step110712 : Forces 17 181 16 [1,3,15,0,0,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step139763 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step139764 : Forces 17 181 17 [1,3,16,15,0,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b588420294a)] ?_
  decide +kernel

theorem step163330 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163331 : Forces 17 181 18 [1,3,17,15,16,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step163332 : Forces 17 181 18 [1,3,0,15,16,9,14,17,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step163333 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step163334 : Forces 17 181 18 [1,3,0,15,16,9,14,0,8,10,0,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139765 : Forces 17 181 17 [1,3,0,15,16,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163332⟩, True.intro⟩, True.intro⟩, step163333⟩, True.intro⟩, step163334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139766 : Forces 17 181 17 [1,3,0,15,0,9,14,16,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 9998 [(270,p 0x8506b109ab50c5a462d02d6726414834618830c2),(811,p 0x2141ac3262d42d691e314824418820c2),(1892,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step139767 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,10,16,12,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac2a4a0e21061e314824418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step139768 : Forces 17 181 17 [1,3,0,15,0,9,14,0,8,10,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step110713 : Forces 17 181 16 [1,3,0,15,0,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139764⟩, True.intro⟩, step139765⟩, True.intro⟩, True.intro⟩, step139766⟩, True.intro⟩, True.intro⟩, step139767⟩, True.intro⟩, step139768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139769 : Forces 17 181 17 [1,3,0,0,15,9,14,0,8,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step139770 : Forces 17 181 17 [1,3,16,0,15,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step163335 : Forces 17 181 18 [1,3,0,16,15,9,14,0,8,10,0,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step163336 : Forces 17 181 18 [1,3,17,16,15,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4210)] ?_
  decide +kernel

theorem step163337 : Forces 17 181 18 [1,3,0,16,15,9,14,17,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step177232 : Forces 17 181 20 [1,3,0,16,15,9,14,0,8,10,17,12,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177233 : Forces 17 181 20 [1,3,19,16,15,9,14,0,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 39 ?_
  decide +kernel

theorem step177234 : Forces 17 181 20 [1,3,0,16,15,9,14,19,8,10,17,12,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step177235 : Forces 17 181 20 [1,3,0,16,15,9,14,0,8,10,17,12,19,6,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step174220 : Forces 17 181 19 [1,3,0,16,15,9,14,0,8,10,17,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step177232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163338 : Forces 17 181 18 [1,3,0,16,15,9,14,0,8,10,17,12,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174220
  decide +kernel

theorem step163339 : Forces 17 181 18 [1,3,0,16,15,9,14,0,8,10,0,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step139771 : Forces 17 181 17 [1,3,0,16,15,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step163335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163337⟩, True.intro⟩, True.intro⟩, step163338⟩, True.intro⟩, step163339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139772 : Forces 17 181 17 [1,3,0,0,15,9,14,16,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step139773 : Forces 17 181 17 [1,3,0,0,15,9,14,0,8,10,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step139774 : Forces 17 181 17 [1,3,0,0,15,9,14,0,8,10,0,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110714 : Forces 17 181 16 [1,3,0,0,15,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step139769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139770⟩, step139771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139772⟩, True.intro⟩, True.intro⟩, step139773⟩, True.intro⟩, step139774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110715 : Forces 17 181 16 [1,3,0,0,0,9,14,15,8,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110716 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,10,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(364,p 0x2141ac20d58e6a86b5264b41c520c4cf34618830c2),(545,p 0x42835854941c420c3cd24418820c2),(182,p 0xd6b44a103491c318818c2),(1273,p 0x842059218c6),(545,p 0x59218c6)] ?_
  decide +kernel

theorem step110717 : Forces 17 181 16 [1,3,0,0,0,9,14,0,8,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89014 : Forces 17 181 15 [1,3,0,0,0,9,14,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step110711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110712⟩, step110713⟩, step110714⟩, True.intro⟩, True.intro⟩, step110715⟩, True.intro⟩, True.intro⟩, step110716⟩, True.intro⟩, step110717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89015 : Forces 17 181 15 [1,3,0,0,0,9,0,14,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(150,p 0x42835884e5a862d231682e51cc4cf34618830c2),(602,p 0x4283586cc5a862d22d682a49cc3cd2c518828c2),(301,p 0x42835864c5a862d22d682a49cc3cd24418820c2),(75,p 0x1ad68b5ac39ce3491c318818c2),(752,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step89016 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,10,14,12,0,6,5,2] [] Required := by
  refine priced 10002 [(364,p 0x42835841ab20d50e6a4cae51cc4cf34618830c2),(363,p 0x10a0d60d6acaa641cc3cd24418820c2),(182,p 0x35ad2239ce2c91c318818c2),(2546,p 0x44739c59218c6),(363,p 0x739c59218c6)] ?_
  decide +kernel

theorem step89017 : Forces 17 181 15 [1,3,0,0,0,9,0,0,8,10,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71505 : Forces 17 181 14 [1,3,0,0,0,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89011⟩, step89012⟩, step89013⟩, True.intro⟩, step89014⟩, step89015⟩, True.intro⟩, True.intro⟩, step89016⟩, True.intro⟩, step89017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53034 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,10,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71505
  decide +kernel

theorem step53035 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,10,0,0,12,6,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step53036 : Forces 17 181 13 [1,3,0,0,0,9,0,0,8,0,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524cae51cc4cf34618830c2),(4,p 0x10c283166cc524bae51cc44f34618830c2),(12,p 0x10c273166cc524baa49cc44f34518828c2),(8,p 0x10b6631664b524aa641cc3cb24418820c2),(4,p 0xdb263165ca5248a239cc3491c318818c2),(2,p 0x366318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53037 : Forces 17 181 13 [1,3,12,0,0,9,0,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5111ce7162108)] ?_
  decide +kernel

end Pure17L181
