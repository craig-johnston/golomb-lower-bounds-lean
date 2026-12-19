import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89602 : Forces 17 181 15 [1,3,0,0,0,9,0,0,12,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89603 : Forces 17 181 15 [1,3,14,0,0,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step111964 : Forces 17 181 16 [1,3,0,14,0,9,0,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step111965 : Forces 17 181 16 [1,3,15,14,0,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c294a)] ?_
  decide +kernel

theorem step141491 : Forces 17 181 17 [1,3,0,14,15,9,0,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step141492 : Forces 17 181 17 [1,3,16,14,15,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164704 : Forces 17 181 18 [1,3,0,14,15,9,16,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164705 : Forces 17 181 18 [1,3,17,14,15,9,16,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164706 : Forces 17 181 18 [1,3,0,14,15,9,16,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step164707 : Forces 17 181 18 [1,3,0,14,15,9,16,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164708 : Forces 17 181 18 [1,3,0,14,15,9,16,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 40 ?_
  decide +kernel

theorem step141493 : Forces 17 181 17 [1,3,0,14,15,9,16,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164706⟩, True.intro⟩, True.intro⟩, step164707⟩, True.intro⟩, step164708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141494 : Forces 17 181 17 [1,3,0,14,15,9,0,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(278,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(555,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step141495 : Forces 17 181 17 [1,3,0,14,15,9,0,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141496 : Forces 17 181 17 [1,3,0,14,15,9,0,0,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111966 : Forces 17 181 16 [1,3,0,14,15,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141493⟩, step141494⟩, True.intro⟩, True.intro⟩, step141495⟩, True.intro⟩, step141496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141497 : Forces 17 181 17 [1,3,0,14,0,9,15,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step141498 : Forces 17 181 17 [1,3,16,14,0,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164709 : Forces 17 181 18 [1,3,0,14,16,9,15,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164710 : Forces 17 181 18 [1,3,17,14,16,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174723 : Forces 17 181 19 [1,3,0,14,16,9,15,17,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174724 : Forces 17 181 19 [1,3,18,14,16,9,15,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step177344 : Forces 17 181 20 [1,3,0,14,16,9,15,17,12,8,18,10,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177345 : Forces 17 181 20 [1,3,19,14,16,9,15,17,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step177346 : Forces 17 181 20 [1,3,0,14,16,9,15,17,12,8,18,10,19,6,5,2] [] Required := by
  refine collision 6 8 12 16 32 ?_
  decide +kernel

theorem step174725 : Forces 17 181 19 [1,3,0,14,16,9,15,17,12,8,18,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174726 : Forces 17 181 19 [1,3,0,14,16,9,15,17,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164711 : Forces 17 181 18 [1,3,0,14,16,9,15,17,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174725⟩, True.intro⟩, step174726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164712 : Forces 17 181 18 [1,3,0,14,16,9,15,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164713 : Forces 17 181 18 [1,3,0,14,16,9,15,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141499 : Forces 17 181 17 [1,3,0,14,16,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164711⟩, True.intro⟩, True.intro⟩, step164712⟩, True.intro⟩, step164713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164714 : Forces 17 181 18 [1,3,0,14,0,9,15,16,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164715 : Forces 17 181 18 [1,3,17,14,0,9,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164716 : Forces 17 181 18 [1,3,0,14,17,9,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step174727 : Forces 17 181 19 [1,3,0,14,0,9,15,16,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174728 : Forces 17 181 19 [1,3,18,14,0,9,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174729 : Forces 17 181 19 [1,3,0,14,18,9,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174730 : Forces 17 181 19 [1,3,0,14,0,9,15,16,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step164717 : Forces 17 181 18 [1,3,0,14,0,9,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174728⟩, True.intro⟩, step174729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164718 : Forces 17 181 18 [1,3,0,14,0,9,15,16,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step141500 : Forces 17 181 17 [1,3,0,14,0,9,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164715⟩, True.intro⟩, step164716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164717⟩, True.intro⟩, step164718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141501 : Forces 17 181 17 [1,3,0,14,0,9,15,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141502 : Forces 17 181 17 [1,3,0,14,0,9,15,0,12,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step111967 : Forces 17 181 16 [1,3,0,14,0,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141498⟩, True.intro⟩, step141499⟩, True.intro⟩, True.intro⟩, step141500⟩, True.intro⟩, True.intro⟩, step141501⟩, True.intro⟩, step141502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141503 : Forces 17 181 17 [1,3,0,14,0,9,0,15,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step141504 : Forces 17 181 17 [1,3,16,14,0,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164719 : Forces 17 181 18 [1,3,0,14,16,9,0,15,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164720 : Forces 17 181 18 [1,3,17,14,16,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174731 : Forces 17 181 19 [1,3,0,14,16,9,17,15,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174732 : Forces 17 181 19 [1,3,18,14,16,9,17,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 35 ?_
  decide +kernel

theorem step174733 : Forces 17 181 19 [1,3,0,14,16,9,17,15,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step174734 : Forces 17 181 19 [1,3,0,14,16,9,17,15,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 5 8 11 16 41 ?_
  decide +kernel

theorem step164721 : Forces 17 181 18 [1,3,0,14,16,9,17,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174733⟩, True.intro⟩, step174734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164722 : Forces 17 181 18 [1,3,0,14,16,9,0,15,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164723 : Forces 17 181 18 [1,3,0,14,16,9,0,15,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141505 : Forces 17 181 17 [1,3,0,14,16,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164722⟩, True.intro⟩, step164723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164724 : Forces 17 181 18 [1,3,0,14,0,9,16,15,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164725 : Forces 17 181 18 [1,3,17,14,0,9,16,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164726 : Forces 17 181 18 [1,3,0,14,17,9,16,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164727 : Forces 17 181 18 [1,3,0,14,0,9,16,15,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164728 : Forces 17 181 18 [1,3,0,14,0,9,16,15,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 8 11 16 40 ?_
  decide +kernel

theorem step141506 : Forces 17 181 17 [1,3,0,14,0,9,16,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164725⟩, True.intro⟩, step164726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164727⟩, True.intro⟩, step164728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141507 : Forces 17 181 17 [1,3,0,14,0,9,0,15,12,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51728e622394834618830c2),(715,p 0xe738529418c6),(714,p 0x739c18c6)] ?_
  decide +kernel

theorem step141508 : Forces 17 181 17 [1,3,0,14,0,9,0,15,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step111968 : Forces 17 181 16 [1,3,0,14,0,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141504⟩, True.intro⟩, step141505⟩, True.intro⟩, step141506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141507⟩, True.intro⟩, step141508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111969 : Forces 17 181 16 [1,3,0,14,0,9,0,0,12,8,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735465528e622394834618830c2),(476,p 0x44739c294a1c318818c2),(953,p 0x2239ce)] ?_
  decide +kernel

theorem step111970 : Forces 17 181 16 [1,3,0,14,0,9,0,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step89604 : Forces 17 181 15 [1,3,0,14,0,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111965⟩, True.intro⟩, step111966⟩, True.intro⟩, step111967⟩, step111968⟩, True.intro⟩, True.intro⟩, step111969⟩, True.intro⟩, step111970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111971 : Forces 17 181 16 [1,3,0,0,14,9,0,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111972 : Forces 17 181 16 [1,3,15,0,14,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step141509 : Forces 17 181 17 [1,3,0,15,14,9,0,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316932b94730939439c834618830c2),(4,p 0x2141ac426ad431692eb94730839439c834618830c2),(12,p 0x2141ac3a6ad431692ea92730839439c834518828c2),(8,p 0x109ad619316a16b4954c839839ca24418820c2),(4,p 0x6b5a64b5a88a239cc1c318818c2),(2,p 0x6b5a2d6b2239ce1c318818c2)] ?_
  decide +kernel

theorem step141510 : Forces 17 181 17 [1,3,16,15,14,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164729 : Forces 17 181 18 [1,3,0,15,14,9,16,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164730 : Forces 17 181 18 [1,3,17,15,14,9,16,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164731 : Forces 17 181 18 [1,3,0,15,14,9,16,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step164732 : Forces 17 181 18 [1,3,0,15,14,9,16,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164733 : Forces 17 181 18 [1,3,0,15,14,9,16,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141511 : Forces 17 181 17 [1,3,0,15,14,9,16,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164731⟩, True.intro⟩, True.intro⟩, step164732⟩, True.intro⟩, step164733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141512 : Forces 17 181 17 [1,3,0,15,14,9,0,16,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 9997 [(278,p 0x10a0d621396a18b48c5a0a94730839439c834618830c2),(555,p 0x10a0d61d356a18b48c5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step141513 : Forces 17 181 17 [1,3,0,15,14,9,0,0,12,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835639aa32a94730939439c834618830c2),(294,p 0x109cd61544739839ca24418820c2),(1177,p 0x44739c18c6),(588,p 0x39ce)] ?_
  decide +kernel

theorem step141514 : Forces 17 181 17 [1,3,0,15,14,9,0,0,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111973 : Forces 17 181 16 [1,3,0,15,14,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141511⟩, step141512⟩, True.intro⟩, True.intro⟩, step141513⟩, True.intro⟩, step141514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141515 : Forces 17 181 17 [1,3,0,0,14,9,15,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141516 : Forces 17 181 17 [1,3,16,0,14,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164734 : Forces 17 181 18 [1,3,0,16,14,9,15,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164735 : Forces 17 181 18 [1,3,17,16,14,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174735 : Forces 17 181 19 [1,3,0,16,14,9,15,17,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174736 : Forces 17 181 19 [1,3,18,16,14,9,15,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 37 ?_
  decide +kernel

theorem step174737 : Forces 17 181 19 [1,3,0,16,14,9,15,17,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step174738 : Forces 17 181 19 [1,3,0,16,14,9,15,17,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164736 : Forces 17 181 18 [1,3,0,16,14,9,15,17,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174737⟩, True.intro⟩, step174738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174739 : Forces 17 181 19 [1,3,0,16,14,9,15,0,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174740 : Forces 17 181 19 [1,3,18,16,14,9,15,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174741 : Forces 17 181 19 [1,3,0,16,14,9,15,18,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step174742 : Forces 17 181 19 [1,3,0,16,14,9,15,0,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step164737 : Forces 17 181 18 [1,3,0,16,14,9,15,0,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164738 : Forces 17 181 18 [1,3,0,16,14,9,15,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141517 : Forces 17 181 17 [1,3,0,16,14,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164736⟩, True.intro⟩, True.intro⟩, step164737⟩, True.intro⟩, step164738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164739 : Forces 17 181 18 [1,3,0,0,14,9,15,16,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164740 : Forces 17 181 18 [1,3,17,0,14,9,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164741 : Forces 17 181 18 [1,3,0,17,14,9,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164742 : Forces 17 181 18 [1,3,0,0,14,9,15,16,12,8,17,10,0,6,5,2] [] Required := by
  refine priced 5002 [(345,p 0x42835841ab1cd50f34618830c2),(172,p 0x1ad6891c318818c2),(345,p 0x1218c6)] ?_
  decide +kernel

theorem step164743 : Forces 17 181 18 [1,3,0,0,14,9,15,16,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 15 28 ?_
  decide +kernel

theorem step141518 : Forces 17 181 17 [1,3,0,0,14,9,15,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164740⟩, step164741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164742⟩, True.intro⟩, step164743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141519 : Forces 17 181 17 [1,3,0,0,14,9,15,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141520 : Forces 17 181 17 [1,3,0,0,14,9,15,0,12,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111974 : Forces 17 181 16 [1,3,0,0,14,9,15,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141516⟩, step141517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141518⟩, True.intro⟩, True.intro⟩, step141519⟩, True.intro⟩, step141520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141521 : Forces 17 181 17 [1,3,0,0,14,9,0,15,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141522 : Forces 17 181 17 [1,3,16,0,14,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164744 : Forces 17 181 18 [1,3,0,16,14,9,0,15,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164745 : Forces 17 181 18 [1,3,17,16,14,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174743 : Forces 17 181 19 [1,3,0,16,14,9,17,15,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174744 : Forces 17 181 19 [1,3,18,16,14,9,17,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step174745 : Forces 17 181 19 [1,3,0,16,14,9,17,15,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step174746 : Forces 17 181 19 [1,3,0,16,14,9,17,15,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 5 8 11 16 41 ?_
  decide +kernel

theorem step164746 : Forces 17 181 18 [1,3,0,16,14,9,17,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174745⟩, True.intro⟩, step174746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164747 : Forces 17 181 18 [1,3,0,16,14,9,0,15,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164748 : Forces 17 181 18 [1,3,0,16,14,9,0,15,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141523 : Forces 17 181 17 [1,3,0,16,14,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164747⟩, True.intro⟩, step164748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164749 : Forces 17 181 18 [1,3,0,0,14,9,16,15,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164750 : Forces 17 181 18 [1,3,17,0,14,9,16,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164751 : Forces 17 181 18 [1,3,0,17,14,9,16,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164752 : Forces 17 181 18 [1,3,0,0,14,9,16,15,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164753 : Forces 17 181 18 [1,3,0,0,14,9,16,15,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141524 : Forces 17 181 17 [1,3,0,0,14,9,16,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164750⟩, step164751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164752⟩, True.intro⟩, step164753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141525 : Forces 17 181 17 [1,3,0,0,14,9,0,15,12,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x42835841ab1cd51528e612728f34618830c2),(357,p 0xe73891c318818c2),(358,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step141526 : Forces 17 181 17 [1,3,0,0,14,9,0,15,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step111975 : Forces 17 181 16 [1,3,0,0,14,9,0,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141522⟩, step141523⟩, True.intro⟩, True.intro⟩, step141524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141525⟩, True.intro⟩, step141526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111976 : Forces 17 181 16 [1,3,0,0,14,9,0,0,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111977 : Forces 17 181 16 [1,3,0,0,14,9,0,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e612728f34618830c2),(4,p 0x84d5a862d25d728e610728f34618830c2),(12,p 0x74d5a862d25d524e610728f34518828c2),(8,p 0x64c5a85ad255320e60e728b24418820c2),(4,p 0x192d6a2288e73091c318818c2),(2,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step89605 : Forces 17 181 15 [1,3,0,0,14,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111972⟩, step111973⟩, True.intro⟩, True.intro⟩, step111974⟩, step111975⟩, True.intro⟩, True.intro⟩, step111976⟩, True.intro⟩, step111977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111978 : Forces 17 181 16 [1,3,0,0,0,9,14,0,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step111979 : Forces 17 181 16 [1,3,15,0,0,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step141527 : Forces 17 181 17 [1,3,0,15,0,9,14,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step141528 : Forces 17 181 17 [1,3,16,15,0,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164754 : Forces 17 181 18 [1,3,0,15,16,9,14,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164755 : Forces 17 181 18 [1,3,17,15,16,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164756 : Forces 17 181 18 [1,3,0,15,16,9,14,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164757 : Forces 17 181 18 [1,3,0,15,16,9,14,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164758 : Forces 17 181 18 [1,3,0,15,16,9,14,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141529 : Forces 17 181 17 [1,3,0,15,16,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164756⟩, True.intro⟩, True.intro⟩, step164757⟩, True.intro⟩, step164758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164759 : Forces 17 181 18 [1,3,0,15,0,9,14,16,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164760 : Forces 17 181 18 [1,3,17,15,0,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174747 : Forces 17 181 19 [1,3,0,15,17,9,14,16,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174748 : Forces 17 181 19 [1,3,18,15,17,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 7 10 36 ?_
  decide +kernel

theorem step174749 : Forces 17 181 19 [1,3,0,15,17,9,14,16,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step174750 : Forces 17 181 19 [1,3,0,15,17,9,14,16,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 6 11 16 41 ?_
  decide +kernel

theorem step164761 : Forces 17 181 18 [1,3,0,15,17,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174749⟩, True.intro⟩, step174750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174751 : Forces 17 181 19 [1,3,0,15,0,9,14,16,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174752 : Forces 17 181 19 [1,3,18,15,0,9,14,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 37 ?_
  decide +kernel

theorem step174753 : Forces 17 181 19 [1,3,0,15,18,9,14,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174754 : Forces 17 181 19 [1,3,0,15,0,9,14,16,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 5 8 11 15 39 ?_
  decide +kernel

theorem step164762 : Forces 17 181 18 [1,3,0,15,0,9,14,16,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174752⟩, True.intro⟩, step174753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164763 : Forces 17 181 18 [1,3,0,15,0,9,14,16,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step141530 : Forces 17 181 17 [1,3,0,15,0,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164760⟩, True.intro⟩, step164761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164762⟩, True.intro⟩, step164763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164764 : Forces 17 181 18 [1,3,0,15,0,9,14,0,12,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164765 : Forces 17 181 18 [1,3,17,15,0,9,14,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 36 ?_
  decide +kernel

theorem step164766 : Forces 17 181 18 [1,3,0,15,17,9,14,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step174755 : Forces 17 181 19 [1,3,0,15,0,9,14,17,12,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174756 : Forces 17 181 19 [1,3,18,15,0,9,14,17,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 36 ?_
  decide +kernel

theorem step177347 : Forces 17 181 20 [1,3,0,15,18,9,14,17,12,8,16,10,0,6,5,2] [19] Required := by
  refine priced 282 [(8,p 0x10a0d6106ac6b5434618830c2),(12,p 0x10a0d60e6ac6b5434518828c2),(8,p 0x426b5824418820c2),(6,p 0x6b5a1c318818c2)] ?_
  decide +kernel

theorem step177348 : Forces 17 181 20 [1,3,19,15,18,9,14,17,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 34 ?_
  decide +kernel

theorem step177349 : Forces 17 181 20 [1,3,0,15,18,9,14,17,12,8,16,10,19,6,5,2] [] Required := by
  refine collision 3 6 11 16 42 ?_
  decide +kernel

theorem step174757 : Forces 17 181 19 [1,3,0,15,18,9,14,17,12,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step177347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174758 : Forces 17 181 19 [1,3,0,15,0,9,14,17,12,8,16,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 16 31 ?_
  decide +kernel

theorem step164767 : Forces 17 181 18 [1,3,0,15,0,9,14,17,12,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174756⟩, True.intro⟩, step174757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164768 : Forces 17 181 18 [1,3,0,15,0,9,14,0,12,8,16,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141531 : Forces 17 181 17 [1,3,0,15,0,9,14,0,12,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164765⟩, True.intro⟩, step164766⟩, True.intro⟩, True.intro⟩, step164767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141532 : Forces 17 181 17 [1,3,0,15,0,9,14,0,12,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step111980 : Forces 17 181 16 [1,3,0,15,0,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141528⟩, True.intro⟩, step141529⟩, True.intro⟩, True.intro⟩, step141530⟩, True.intro⟩, True.intro⟩, step141531⟩, True.intro⟩, step141532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141533 : Forces 17 181 17 [1,3,0,0,15,9,14,0,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141534 : Forces 17 181 17 [1,3,16,0,15,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164769 : Forces 17 181 18 [1,3,0,16,15,9,14,0,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164770 : Forces 17 181 18 [1,3,17,16,15,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164771 : Forces 17 181 18 [1,3,0,16,15,9,14,17,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step174759 : Forces 17 181 19 [1,3,0,16,15,9,14,0,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174760 : Forces 17 181 19 [1,3,18,16,15,9,14,0,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174761 : Forces 17 181 19 [1,3,0,16,15,9,14,18,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step174762 : Forces 17 181 19 [1,3,0,16,15,9,14,0,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164772 : Forces 17 181 18 [1,3,0,16,15,9,14,0,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164773 : Forces 17 181 18 [1,3,0,16,15,9,14,0,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141535 : Forces 17 181 17 [1,3,0,16,15,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164771⟩, True.intro⟩, True.intro⟩, step164772⟩, True.intro⟩, step164773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164774 : Forces 17 181 18 [1,3,0,0,15,9,14,16,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164775 : Forces 17 181 18 [1,3,17,0,15,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174763 : Forces 17 181 19 [1,3,0,17,15,9,14,16,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174764 : Forces 17 181 19 [1,3,18,17,15,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 50 ?_
  decide +kernel

theorem step174765 : Forces 17 181 19 [1,3,0,17,15,9,14,16,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step174766 : Forces 17 181 19 [1,3,0,17,15,9,14,16,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164776 : Forces 17 181 18 [1,3,0,17,15,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174765⟩, True.intro⟩, step174766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174767 : Forces 17 181 19 [1,3,0,0,15,9,14,16,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(8,p 0x42835841ab1ad50f34618830c2),(12,p 0x42835839ab1ad50f34518828c2),(8,p 0x109ad60b24418820c2),(6,p 0x1ad6891c318818c2)] ?_
  decide +kernel

theorem step174768 : Forces 17 181 19 [1,3,18,0,15,9,14,16,12,8,17,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step174769 : Forces 17 181 19 [1,3,0,18,15,9,14,16,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 42 ?_
  decide +kernel

theorem step174770 : Forces 17 181 19 [1,3,0,0,15,9,14,16,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164777 : Forces 17 181 18 [1,3,0,0,15,9,14,16,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174768⟩, step174769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164778 : Forces 17 181 18 [1,3,0,0,15,9,14,16,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step141536 : Forces 17 181 17 [1,3,0,0,15,9,14,16,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164775⟩, step164776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164777⟩, True.intro⟩, step164778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141537 : Forces 17 181 17 [1,3,0,0,15,9,14,0,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141538 : Forces 17 181 17 [1,3,0,0,15,9,14,0,12,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290612828f34618830c2),(4,p 0x426ad431692e5a0e290610828f34618830c2),(12,p 0x3a6ad431692e520e250610828f34518828c2),(8,p 0x19316a16b495250710830b24418820c2),(4,p 0x64b5a889083891c318818c2),(2,p 0x2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111981 : Forces 17 181 16 [1,3,0,0,15,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141534⟩, step141535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141536⟩, True.intro⟩, True.intro⟩, step141537⟩, True.intro⟩, step141538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141539 : Forces 17 181 17 [1,3,0,0,0,9,14,15,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step141540 : Forces 17 181 17 [1,3,16,0,0,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164779 : Forces 17 181 18 [1,3,0,16,0,9,14,15,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164780 : Forces 17 181 18 [1,3,17,16,0,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174771 : Forces 17 181 19 [1,3,0,16,17,9,14,15,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174772 : Forces 17 181 19 [1,3,18,16,17,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 38 ?_
  decide +kernel

theorem step174773 : Forces 17 181 19 [1,3,0,16,17,9,14,15,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step174774 : Forces 17 181 19 [1,3,0,16,17,9,14,15,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164781 : Forces 17 181 18 [1,3,0,16,17,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174773⟩, True.intro⟩, step174774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164782 : Forces 17 181 18 [1,3,0,16,0,9,14,15,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164783 : Forces 17 181 18 [1,3,0,16,0,9,14,15,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141541 : Forces 17 181 17 [1,3,0,16,0,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164780⟩, True.intro⟩, step164781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164782⟩, True.intro⟩, step164783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164784 : Forces 17 181 18 [1,3,0,0,16,9,14,15,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164785 : Forces 17 181 18 [1,3,17,0,16,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174775 : Forces 17 181 19 [1,3,0,17,16,9,14,15,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174776 : Forces 17 181 19 [1,3,18,17,16,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 10 35 ?_
  decide +kernel

theorem step174777 : Forces 17 181 19 [1,3,0,17,16,9,14,15,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step174778 : Forces 17 181 19 [1,3,0,17,16,9,14,15,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164786 : Forces 17 181 18 [1,3,0,17,16,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174777⟩, True.intro⟩, step174778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164787 : Forces 17 181 18 [1,3,0,0,16,9,14,15,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164788 : Forces 17 181 18 [1,3,0,0,16,9,14,15,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step141542 : Forces 17 181 17 [1,3,0,0,16,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164785⟩, step164786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164787⟩, True.intro⟩, step164788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141543 : Forces 17 181 17 [1,3,0,0,0,9,14,15,12,8,16,10,0,6,5,2] [] Required := by
  refine priced 10000 [(217,p 0x2141ac20d5906a873525513c618830c2),(653,p 0x8506b06b563cd24418820c2),(217,p 0x6b5a3491c318818c2),(2609,p 0x59218c6)] ?_
  decide +kernel

theorem step141544 : Forces 17 181 17 [1,3,0,0,0,9,14,15,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111982 : Forces 17 181 16 [1,3,0,0,0,9,14,15,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141540⟩, step141541⟩, step141542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141543⟩, True.intro⟩, step141544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111983 : Forces 17 181 16 [1,3,0,0,0,9,14,0,12,8,15,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step111984 : Forces 17 181 16 [1,3,0,0,0,9,14,0,12,8,0,10,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89606 : Forces 17 181 15 [1,3,0,0,0,9,14,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111979⟩, step111980⟩, step111981⟩, True.intro⟩, True.intro⟩, step111982⟩, True.intro⟩, True.intro⟩, step111983⟩, True.intro⟩, step111984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111985 : Forces 17 181 16 [1,3,0,0,0,9,0,14,12,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step111986 : Forces 17 181 16 [1,3,15,0,0,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step141545 : Forces 17 181 17 [1,3,0,15,0,9,0,14,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e626394834618830c2),(4,p 0x2141ac426ad4316916b41728e622394834618830c2),(12,p 0x2141ac3a6ad4316916b41524e622394834518828c2),(8,p 0x109ad619316a16b49320e61e294824418820c2),(4,p 0x35ad325ad4447398314a1c318818c2),(2,p 0x35ad16b58739c294a1c318818c2)] ?_
  decide +kernel

theorem step141546 : Forces 17 181 17 [1,3,16,15,0,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164789 : Forces 17 181 18 [1,3,0,15,16,9,0,14,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164790 : Forces 17 181 18 [1,3,17,15,16,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164791 : Forces 17 181 18 [1,3,0,15,16,9,17,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step164792 : Forces 17 181 18 [1,3,0,15,16,9,0,14,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164793 : Forces 17 181 18 [1,3,0,15,16,9,0,14,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141547 : Forces 17 181 17 [1,3,0,15,16,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164792⟩, True.intro⟩, step164793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164794 : Forces 17 181 18 [1,3,0,15,0,9,16,14,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164795 : Forces 17 181 18 [1,3,17,15,0,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164796 : Forces 17 181 18 [1,3,0,15,17,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step164797 : Forces 17 181 18 [1,3,0,15,0,9,16,14,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164798 : Forces 17 181 18 [1,3,0,15,0,9,16,14,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step141548 : Forces 17 181 17 [1,3,0,15,0,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164795⟩, True.intro⟩, step164796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164797⟩, True.intro⟩, step164798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141549 : Forces 17 181 17 [1,3,0,15,0,9,0,14,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141550 : Forces 17 181 17 [1,3,0,15,0,9,0,14,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step111987 : Forces 17 181 16 [1,3,0,15,0,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141546⟩, True.intro⟩, step141547⟩, True.intro⟩, step141548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141549⟩, True.intro⟩, step141550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141551 : Forces 17 181 17 [1,3,0,0,15,9,0,14,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141552 : Forces 17 181 17 [1,3,16,0,15,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164799 : Forces 17 181 18 [1,3,0,16,15,9,0,14,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a0b94730939439c834618830c2),(4,p 0x10a0d621356a18b48b5a0b94730839439c834618830c2),(12,p 0x10a0d61d356a18b48b5a0a92730839439c834518828c2),(8,p 0x426b5864c5a85ad24c839839ca24418820c2),(4,p 0x1ad6992d6a2239cc1c318818c2),(2,p 0x1ad68b5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step164800 : Forces 17 181 18 [1,3,17,16,15,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164801 : Forces 17 181 18 [1,3,0,16,15,9,17,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step164802 : Forces 17 181 18 [1,3,0,16,15,9,0,14,12,8,17,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8b94730939439c834618830c2),(715,p 0x739c18c6)] ?_
  decide +kernel

theorem step164803 : Forces 17 181 18 [1,3,0,16,15,9,0,14,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141553 : Forces 17 181 17 [1,3,0,16,15,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164802⟩, True.intro⟩, step164803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164804 : Forces 17 181 18 [1,3,0,0,15,9,16,14,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164805 : Forces 17 181 18 [1,3,17,0,15,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174779 : Forces 17 181 19 [1,3,0,17,15,9,16,14,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174780 : Forces 17 181 19 [1,3,18,17,15,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 5 6 10 50 ?_
  decide +kernel

theorem step174781 : Forces 17 181 19 [1,3,0,17,15,9,16,14,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174782 : Forces 17 181 19 [1,3,0,17,15,9,16,14,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164806 : Forces 17 181 18 [1,3,0,17,15,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174781⟩, True.intro⟩, step174782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164807 : Forces 17 181 18 [1,3,0,0,15,9,16,14,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step164808 : Forces 17 181 18 [1,3,0,0,15,9,16,14,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step141554 : Forces 17 181 17 [1,3,0,0,15,9,16,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164805⟩, step164806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164807⟩, True.intro⟩, step164808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141555 : Forces 17 181 17 [1,3,0,0,15,9,0,14,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141556 : Forces 17 181 17 [1,3,0,0,15,9,0,14,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 11 13 26 ?_
  decide +kernel

theorem step111988 : Forces 17 181 16 [1,3,0,0,15,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141552⟩, step141553⟩, True.intro⟩, True.intro⟩, step141554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141555⟩, True.intro⟩, step141556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141557 : Forces 17 181 17 [1,3,0,0,0,9,15,14,12,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step141558 : Forces 17 181 17 [1,3,16,0,0,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164809 : Forces 17 181 18 [1,3,0,16,0,9,15,14,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164810 : Forces 17 181 18 [1,3,17,16,0,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164811 : Forces 17 181 18 [1,3,0,16,17,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step174783 : Forces 17 181 19 [1,3,0,16,0,9,15,14,12,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174784 : Forces 17 181 19 [1,3,18,16,0,9,15,14,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 37 ?_
  decide +kernel

theorem step174785 : Forces 17 181 19 [1,3,0,16,18,9,15,14,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174786 : Forces 17 181 19 [1,3,0,16,0,9,15,14,12,8,17,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164812 : Forces 17 181 18 [1,3,0,16,0,9,15,14,12,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174784⟩, True.intro⟩, step174785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164813 : Forces 17 181 18 [1,3,0,16,0,9,15,14,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 5 8 11 15 38 ?_
  decide +kernel

theorem step141559 : Forces 17 181 17 [1,3,0,16,0,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164810⟩, True.intro⟩, step164811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164812⟩, True.intro⟩, step164813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164814 : Forces 17 181 18 [1,3,0,0,16,9,15,14,12,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164815 : Forces 17 181 18 [1,3,17,0,16,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step174787 : Forces 17 181 19 [1,3,0,17,16,9,15,14,12,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174788 : Forces 17 181 19 [1,3,18,17,16,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 38 ?_
  decide +kernel

theorem step174789 : Forces 17 181 19 [1,3,0,17,16,9,15,14,12,8,18,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step174790 : Forces 17 181 19 [1,3,0,17,16,9,15,14,12,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164816 : Forces 17 181 18 [1,3,0,17,16,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174789⟩, True.intro⟩, step174790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164817 : Forces 17 181 18 [1,3,0,0,16,9,15,14,12,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164818 : Forces 17 181 18 [1,3,0,0,16,9,15,14,12,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 40 ?_
  decide +kernel

theorem step141560 : Forces 17 181 17 [1,3,0,0,16,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164815⟩, step164816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164817⟩, True.intro⟩, step164818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141561 : Forces 17 181 17 [1,3,0,0,0,9,15,14,12,8,16,10,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step141562 : Forces 17 181 17 [1,3,0,0,0,9,15,14,12,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111989 : Forces 17 181 16 [1,3,0,0,0,9,15,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141558⟩, step141559⟩, step141560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141561⟩, True.intro⟩, step141562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111990 : Forces 17 181 16 [1,3,0,0,0,9,0,14,12,8,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(645,p 0x8506b083563daa2e51cc44f34618830c2),(323,p 0x35ad2239cc3491c318818c2),(967,p 0x739c59218c6),(323,p 0x1ce71218c6)] ?_
  decide +kernel

theorem step111991 : Forces 17 181 16 [1,3,0,0,0,9,0,14,12,8,0,10,15,6,5,2] [] Required := by
  refine collision 7 9 12 15 26 ?_
  decide +kernel

theorem step89607 : Forces 17 181 15 [1,3,0,0,0,9,0,14,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111986⟩, step111987⟩, step111988⟩, True.intro⟩, step111989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111990⟩, True.intro⟩, step111991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89608 : Forces 17 181 15 [1,3,0,0,0,9,0,0,12,8,14,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step89609 : Forces 17 181 15 [1,3,0,0,0,9,0,0,12,8,0,10,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71579 : Forces 17 181 14 [1,3,0,0,0,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89603⟩, step89604⟩, step89605⟩, True.intro⟩, step89606⟩, step89607⟩, True.intro⟩, True.intro⟩, step89608⟩, True.intro⟩, step89609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53276 : Forces 17 181 13 [1,3,0,0,0,9,0,0,12,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71579
  decide +kernel

theorem step53277 : Forces 17 181 13 [1,3,0,0,0,9,0,0,0,8,12,10,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x8506b083563daa32cae51cc45134618830c2),(666,p 0x2a89e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step53278 : Forces 17 181 13 [1,3,0,0,0,9,0,0,0,8,0,10,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32cae51cc4cf34618830c2),(4,p 0x21356a32bae51cc44f34618830c2),(12,p 0x1d356a32baa49cc44f34518828c2),(8,p 0x19316a2eaa641cc3cb24418820c2),(4,p 0x192d6a2a8a239cc3491c318818c2),(2,p 0xb5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11942 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,8,0,0,10,6,5,2] [] Required := by
  refine priced 10003 [(527,p 0x861356a32bae51cc44f34618830c2),(55,p 0x85f356a32baa49cc44f34518828c2),(18,p 0x85d356a32baa49cc44f34518828c2),(55,p 0x85d356a2eaa641cc3cd24418820c2),(200,p 0x7592d6a2eaa641cc3cd24418820c2),(54,p 0x7592d6a2eaa641cc34b24418820c2),(182,p 0x6d92d6a2aaa239cc34b1c318818c2),(182,p 0x6572d6a2a8a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11943 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,8,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a32c9683954cf34618830c2),(4,p 0x21861356a32b96839544f34618830c2),(12,p 0x2185d356a32b94839344f34518828c2),(8,p 0x216d9316a2ea9283913cb24418820c2),(4,p 0x1b6592d6a2a890838f3491c318818c2),(2,p 0x1b64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step11944 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step53279 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,8,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41caa6394834618830c2),(4,p 0x10c309ab5195cb41caa2394834618830c2),(12,p 0x10c2e9ab5195ca41c9a2394834518828c2),(8,p 0x10b6c98b51754941c89e294824418820c2),(4,p 0x36cb25ad455121071e314a1c318818c2),(2,p 0x36c96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step53280 : Forces 17 181 13 [1,3,12,10,0,0,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x86184e5a8db25a0e55320a41051872883942),(114,p 0x86184d5a8db25a0e5531ca40e51872883942),(18,p 0x86184d5a8cb25a0e5531ca40e51872883942),(246,p 0x86174d5a8cae520e55118a40c51862883142),(13,p 0x86174d5a8cae520e4d118a40c51852882942),(42,p 0x85d6cc5a8bae4a0e44f18a40a51852882942),(464,p 0x2175b316a2ea9283913c52902946),(41,p 0x216db316a2ea9283913c52902946),(5,p 0x1d6d9316a2a990838f3452902946),(36,p 0x1b6d9316a2a990838f3452902946),(5,p 0x1b6d92d6a2a990838f3452902946),(39,p 0x1b6592d6a2a990838f3452902946),(4,p 0x36cb25ad455321071e314a),(41,p 0x36cb25ad455321071e294a),(91,p 0x36cb25ad44d121071a294a),(5,p 0xdb262d64d121071a294a),(986,p 0x36c96b59321081a294a),(135,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step53281 : Forces 17 181 13 [1,3,0,10,12,0,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(206,p 0x8618505a8cb25a0e54931441883c718838c2),(344,p 0x8616cc5a8cae520e4c831439882c518828c2),(103,p 0x8616cc5a8cae520e44831439882c518828c2),(137,p 0x8616cc5a8cae520e44731439882c518828c2),(103,p 0x8616cc5a8bae520e44731439882c518828c2),(104,p 0x85b64c5a8baa4a0e44731431882c418820c2),(68,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step53282 : Forces 17 181 13 [1,3,0,10,0,12,9,0,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(256,p 0x86184f5a8cb25a0e29062641483c718838c2),(1026,p 0x85d64c5a8baa4a0e21061e314824418820c2),(256,p 0xc96b5894a4294a),(513,p 0x325ad6)] ?_
  decide +kernel

theorem step53283 : Forces 17 181 13 [1,3,0,10,0,0,9,12,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(455,p 0x86174c5a8c96940a49c9a239482c518828c2),(454,p 0x85d64c5a8b94940949c89e31482c418820c2),(455,p 0x85d64c5a8b94940949c89e314824418820c2),(454,p 0x192d6b1a294a),(455,p 0x325ad6),(454,p 0x5ad6)] ?_
  decide +kernel

theorem step53284 : Forces 17 181 13 [1,3,0,10,0,0,9,0,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(83,p 0x8617cd5a862d25ca41c99e39482c518828c2),(667,p 0x8616cc5a862d25ca41c99e39482c518828c2),(250,p 0x85d64c5a85ad254a41c89e31482c418820c2),(250,p 0x85d64c5a85ad254941c89e314824418820c2),(500,p 0x192d6b1a294a),(500,p 0xb5ac318c)] ?_
  decide +kernel

end Pure17L181
