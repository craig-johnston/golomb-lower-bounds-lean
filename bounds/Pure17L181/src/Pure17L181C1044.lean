import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89586 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41c520c4cf34618830c2),(4,p 0x8506b109ab5195cb41c520c44f34618830c2),(12,p 0x8506b0e9ab5195ca41c4a0c44f34518828c2),(8,p 0x84d6b0c98b51754941c420c3cb24418820c2),(4,p 0x6b5a64b5a8aa2420e3491c318818c2),(2,p 0x6b5a2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step89587 : Forces 17 181 15 [1,3,14,0,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step111908 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step111909 : Forces 17 181 16 [1,3,15,14,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step111910 : Forces 17 181 16 [1,3,0,14,15,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x2141ac4282d46592d0714830941442083c718838c2),(371,p 0x10a0d61d356a32b94838a418420a34618830c2),(370,p 0x264210)] ?_
  decide +kernel

theorem step141377 : Forces 17 181 17 [1,3,0,14,0,9,12,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141378 : Forces 17 181 17 [1,3,16,14,0,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x10a0d619316a2e525025271e3148),(2,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step164519 : Forces 17 181 18 [1,3,0,14,16,9,12,15,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164520 : Forces 17 181 18 [1,3,17,14,16,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164521 : Forces 17 181 18 [1,3,0,14,16,9,12,15,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164522 : Forces 17 181 18 [1,3,0,14,16,9,12,15,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164523 : Forces 17 181 18 [1,3,0,14,16,9,12,15,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141379 : Forces 17 181 17 [1,3,0,14,16,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164521⟩, True.intro⟩, step164522⟩, True.intro⟩, step164523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164524 : Forces 17 181 18 [1,3,0,14,0,9,12,15,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164525 : Forces 17 181 18 [1,3,17,14,0,9,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step164526 : Forces 17 181 18 [1,3,0,14,17,9,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step164527 : Forces 17 181 18 [1,3,0,14,0,9,12,15,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164528 : Forces 17 181 18 [1,3,0,14,0,9,12,15,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step141380 : Forces 17 181 17 [1,3,0,14,0,9,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164525⟩, True.intro⟩, step164526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164527⟩, True.intro⟩, step164528⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164529 : Forces 17 181 18 [1,3,0,14,0,9,12,15,0,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164530 : Forces 17 181 18 [1,3,17,14,0,9,12,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step164531 : Forces 17 181 18 [1,3,0,14,17,9,12,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step174635 : Forces 17 181 19 [1,3,0,14,0,9,12,15,17,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174636 : Forces 17 181 19 [1,3,18,14,0,9,12,15,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 32 ?_
  decide +kernel

theorem step174637 : Forces 17 181 19 [1,3,0,14,18,9,12,15,17,8,16,10,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 41 ?_
  decide +kernel

theorem step174638 : Forces 17 181 19 [1,3,0,14,0,9,12,15,17,8,16,10,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step164532 : Forces 17 181 18 [1,3,0,14,0,9,12,15,17,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174636⟩, True.intro⟩, step174637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164533 : Forces 17 181 18 [1,3,0,14,0,9,12,15,0,8,16,10,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step141381 : Forces 17 181 17 [1,3,0,14,0,9,12,15,0,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164530⟩, True.intro⟩, step164531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141382 : Forces 17 181 17 [1,3,0,14,0,9,12,15,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111911 : Forces 17 181 16 [1,3,0,14,0,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141378⟩, True.intro⟩, step141379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141380⟩, True.intro⟩, step141381⟩, True.intro⟩, step141382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141383 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step141384 : Forces 17 181 17 [1,3,16,14,0,9,12,0,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step164534 : Forces 17 181 18 [1,3,0,14,16,9,12,0,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164535 : Forces 17 181 18 [1,3,17,14,16,9,12,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174639 : Forces 17 181 19 [1,3,0,14,16,9,12,17,15,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174640 : Forces 17 181 19 [1,3,18,14,16,9,12,17,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 32 ?_
  decide +kernel

theorem step174641 : Forces 17 181 19 [1,3,0,14,16,9,12,17,15,8,18,10,0,6,5,2] [] Required := by
  refine collision 3 7 8 12 51 ?_
  decide +kernel

theorem step174642 : Forces 17 181 19 [1,3,0,14,16,9,12,17,15,8,0,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164536 : Forces 17 181 18 [1,3,0,14,16,9,12,17,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174641⟩, True.intro⟩, step174642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164537 : Forces 17 181 18 [1,3,0,14,16,9,12,0,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164538 : Forces 17 181 18 [1,3,0,14,16,9,12,0,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141385 : Forces 17 181 17 [1,3,0,14,16,9,12,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164536⟩, True.intro⟩, True.intro⟩, step164537⟩, True.intro⟩, step164538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164539 : Forces 17 181 18 [1,3,0,14,0,9,12,16,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164540 : Forces 17 181 18 [1,3,17,14,0,9,12,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 31 ?_
  decide +kernel

theorem step164541 : Forces 17 181 18 [1,3,0,14,17,9,12,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step174643 : Forces 17 181 19 [1,3,0,14,0,9,12,16,15,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174644 : Forces 17 181 19 [1,3,18,14,0,9,12,16,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 35 ?_
  decide +kernel

theorem step174645 : Forces 17 181 19 [1,3,0,14,18,9,12,16,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174646 : Forces 17 181 19 [1,3,0,14,0,9,12,16,15,8,17,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step164542 : Forces 17 181 18 [1,3,0,14,0,9,12,16,15,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174644⟩, True.intro⟩, step174645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164543 : Forces 17 181 18 [1,3,0,14,0,9,12,16,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step141386 : Forces 17 181 17 [1,3,0,14,0,9,12,16,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164540⟩, True.intro⟩, step164541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164542⟩, True.intro⟩, step164543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164544 : Forces 17 181 18 [1,3,0,14,0,9,12,0,15,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164545 : Forces 17 181 18 [1,3,17,14,0,9,12,0,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 34 ?_
  decide +kernel

theorem step164546 : Forces 17 181 18 [1,3,0,14,17,9,12,0,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step174647 : Forces 17 181 19 [1,3,0,14,0,9,12,17,15,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174648 : Forces 17 181 19 [1,3,18,14,0,9,12,17,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 2 4 7 9 32 ?_
  decide +kernel

theorem step174649 : Forces 17 181 19 [1,3,0,14,18,9,12,17,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step174650 : Forces 17 181 19 [1,3,0,14,0,9,12,17,15,8,16,10,18,6,5,2] [] Required := by
  refine collision 6 8 12 15 29 ?_
  decide +kernel

theorem step164547 : Forces 17 181 18 [1,3,0,14,0,9,12,17,15,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174648⟩, True.intro⟩, step174649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164548 : Forces 17 181 18 [1,3,0,14,0,9,12,0,15,8,16,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141387 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164545⟩, True.intro⟩, step164546⟩, True.intro⟩, True.intro⟩, step164547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141388 : Forces 17 181 17 [1,3,0,14,0,9,12,0,15,8,0,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step111912 : Forces 17 181 16 [1,3,0,14,0,9,12,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141384⟩, True.intro⟩, step141385⟩, True.intro⟩, True.intro⟩, step141386⟩, True.intro⟩, True.intro⟩, step141387⟩, True.intro⟩, step141388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141389 : Forces 17 181 17 [1,3,0,14,0,9,12,0,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step141390 : Forces 17 181 17 [1,3,16,14,0,9,12,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 33 ?_
  decide +kernel

theorem step141391 : Forces 17 181 17 [1,3,0,14,16,9,12,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step164549 : Forces 17 181 18 [1,3,0,14,0,9,12,16,0,8,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164550 : Forces 17 181 18 [1,3,17,14,0,9,12,16,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164551 : Forces 17 181 18 [1,3,0,14,17,9,12,16,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c718838c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step164552 : Forces 17 181 18 [1,3,0,14,0,9,12,16,17,8,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step164553 : Forces 17 181 18 [1,3,0,14,0,9,12,16,0,8,15,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 15 28 ?_
  decide +kernel

theorem step141392 : Forces 17 181 17 [1,3,0,14,0,9,12,16,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164550⟩, True.intro⟩, step164551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164554 : Forces 17 181 18 [1,3,0,14,0,9,12,0,16,8,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164555 : Forces 17 181 18 [1,3,17,14,0,9,12,0,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164556 : Forces 17 181 18 [1,3,0,14,17,9,12,0,16,8,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x8506b0835641aa1ad4992d0716830941442083c718838c2),(588,p 0x842018c6),(589,p 0x18c6)] ?_
  decide +kernel

theorem step164557 : Forces 17 181 18 [1,3,0,14,0,9,12,17,16,8,15,10,0,6,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step164558 : Forces 17 181 18 [1,3,0,14,0,9,12,0,16,8,15,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step141393 : Forces 17 181 17 [1,3,0,14,0,9,12,0,16,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164555⟩, True.intro⟩, step164556⟩, True.intro⟩, True.intro⟩, step164557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141394 : Forces 17 181 17 [1,3,0,14,0,9,12,0,0,8,15,10,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xcb25a0e290626394834618830c2),(4,p 0xcae5a0e290622394834618830c2),(12,p 0xcae520e250622394834518828c2),(8,p 0xbaa4a0e21061e294824418820c2),(4,p 0x1544841c314a1c318818c2),(2,p 0x4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step111913 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141390⟩, True.intro⟩, step141391⟩, True.intro⟩, True.intro⟩, step141392⟩, step141393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111914 : Forces 17 181 16 [1,3,0,14,0,9,12,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89588 : Forces 17 181 15 [1,3,0,14,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111909⟩, True.intro⟩, step111910⟩, True.intro⟩, True.intro⟩, step111911⟩, step111912⟩, True.intro⟩, step111913⟩, True.intro⟩, step111914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111915 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step111916 : Forces 17 181 16 [1,3,15,0,14,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step111917 : Forces 17 181 16 [1,3,0,15,14,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x2141ac4282d46592d0714830941442083c718838c2),(371,p 0x10a0d61d356a32b94838a418420a34618830c2),(370,p 0x264210)] ?_
  decide +kernel

theorem step141395 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141396 : Forces 17 181 17 [1,3,16,0,14,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164559 : Forces 17 181 18 [1,3,0,16,14,9,12,15,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164560 : Forces 17 181 18 [1,3,17,16,14,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step174651 : Forces 17 181 19 [1,3,0,16,14,9,12,15,17,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174652 : Forces 17 181 19 [1,3,18,16,14,9,12,15,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 5 6 10 52 ?_
  decide +kernel

theorem step174653 : Forces 17 181 19 [1,3,0,16,14,9,12,15,17,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174654 : Forces 17 181 19 [1,3,0,16,14,9,12,15,17,8,0,10,18,6,5,2] [] Required := by
  refine collision 3 6 11 15 39 ?_
  decide +kernel

theorem step164561 : Forces 17 181 18 [1,3,0,16,14,9,12,15,17,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174653⟩, True.intro⟩, step174654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164562 : Forces 17 181 18 [1,3,0,16,14,9,12,15,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164563 : Forces 17 181 18 [1,3,0,16,14,9,12,15,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step141397 : Forces 17 181 17 [1,3,0,16,14,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164561⟩, True.intro⟩, step164562⟩, True.intro⟩, step164563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164564 : Forces 17 181 18 [1,3,0,0,14,9,12,15,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164565 : Forces 17 181 18 [1,3,17,0,14,9,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164566 : Forces 17 181 18 [1,3,0,17,14,9,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step164567 : Forces 17 181 18 [1,3,0,0,14,9,12,15,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164568 : Forces 17 181 18 [1,3,0,0,14,9,12,15,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141398 : Forces 17 181 17 [1,3,0,0,14,9,12,15,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164565⟩, step164566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164567⟩, True.intro⟩, step164568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141399 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,8,16,10,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x10a0d6106ac83546cc4a05a4e2d261492913c718838c2),(555,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step141400 : Forces 17 181 17 [1,3,0,0,14,9,12,15,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 15 27 ?_
  decide +kernel

theorem step111918 : Forces 17 181 16 [1,3,0,0,14,9,12,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141396⟩, step141397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141398⟩, True.intro⟩, step141399⟩, True.intro⟩, step141400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111919 : Forces 17 181 16 [1,3,0,0,14,9,12,0,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111920 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step111921 : Forces 17 181 16 [1,3,0,0,14,9,12,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89589 : Forces 17 181 15 [1,3,0,0,14,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111916⟩, step111917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111918⟩, step111919⟩, True.intro⟩, step111920⟩, True.intro⟩, step111921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111922 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step111923 : Forces 17 181 16 [1,3,15,0,0,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step141401 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step141402 : Forces 17 181 17 [1,3,16,15,0,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step164569 : Forces 17 181 18 [1,3,0,15,16,9,12,14,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164570 : Forces 17 181 18 [1,3,17,15,16,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step164571 : Forces 17 181 18 [1,3,0,15,16,9,12,14,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164572 : Forces 17 181 18 [1,3,0,15,16,9,12,14,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164573 : Forces 17 181 18 [1,3,0,15,16,9,12,14,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141403 : Forces 17 181 17 [1,3,0,15,16,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164571⟩, True.intro⟩, step164572⟩, True.intro⟩, step164573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164574 : Forces 17 181 18 [1,3,0,15,0,9,12,14,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164575 : Forces 17 181 18 [1,3,17,15,0,9,12,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step164576 : Forces 17 181 18 [1,3,0,15,17,9,12,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step164577 : Forces 17 181 18 [1,3,0,15,0,9,12,14,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164578 : Forces 17 181 18 [1,3,0,15,0,9,12,14,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141404 : Forces 17 181 17 [1,3,0,15,0,9,12,14,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164575⟩, True.intro⟩, step164576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164577⟩, True.intro⟩, step164578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141405 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141406 : Forces 17 181 17 [1,3,0,15,0,9,12,14,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step111924 : Forces 17 181 16 [1,3,0,15,0,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141402⟩, True.intro⟩, step141403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141404⟩, True.intro⟩, step141405⟩, True.intro⟩, step141406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141407 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141408 : Forces 17 181 17 [1,3,16,0,15,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step164579 : Forces 17 181 18 [1,3,0,16,15,9,12,14,0,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step164580 : Forces 17 181 18 [1,3,17,16,15,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164581 : Forces 17 181 18 [1,3,0,16,15,9,12,14,17,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step164582 : Forces 17 181 18 [1,3,0,16,15,9,12,14,0,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164583 : Forces 17 181 18 [1,3,0,16,15,9,12,14,0,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141409 : Forces 17 181 17 [1,3,0,16,15,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164581⟩, True.intro⟩, step164582⟩, True.intro⟩, step164583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141410 : Forces 17 181 17 [1,3,0,0,15,9,12,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141411 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141412 : Forces 17 181 17 [1,3,0,0,15,9,12,14,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step111925 : Forces 17 181 16 [1,3,0,0,15,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141408⟩, step141409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141410⟩, True.intro⟩, step141411⟩, True.intro⟩, step141412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141413 : Forces 17 181 17 [1,3,0,0,0,9,12,14,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step141414 : Forces 17 181 17 [1,3,16,0,0,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step164584 : Forces 17 181 18 [1,3,0,16,0,9,12,14,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164585 : Forces 17 181 18 [1,3,17,16,0,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step164586 : Forces 17 181 18 [1,3,0,16,17,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step164587 : Forces 17 181 18 [1,3,0,16,0,9,12,14,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step164588 : Forces 17 181 18 [1,3,0,16,0,9,12,14,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141415 : Forces 17 181 17 [1,3,0,16,0,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164585⟩, True.intro⟩, step164586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164587⟩, True.intro⟩, step164588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141416 : Forces 17 181 17 [1,3,0,0,16,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step141417 : Forces 17 181 17 [1,3,0,0,0,9,12,14,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141418 : Forces 17 181 17 [1,3,0,0,0,9,12,14,15,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step111926 : Forces 17 181 16 [1,3,0,0,0,9,12,14,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141414⟩, step141415⟩, step141416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141417⟩, True.intro⟩, step141418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141419 : Forces 17 181 17 [1,3,0,0,0,9,12,14,0,8,15,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step141420 : Forces 17 181 17 [1,3,16,0,0,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step164589 : Forces 17 181 18 [1,3,0,16,0,9,12,14,0,8,15,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step164590 : Forces 17 181 18 [1,3,17,16,0,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 33 ?_
  decide +kernel

theorem step164591 : Forces 17 181 18 [1,3,0,16,17,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 3 5 9 12 33 ?_
  decide +kernel

theorem step164592 : Forces 17 181 18 [1,3,0,16,0,9,12,14,17,8,15,10,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step164593 : Forces 17 181 18 [1,3,0,16,0,9,12,14,0,8,15,10,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step141421 : Forces 17 181 17 [1,3,0,16,0,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164590⟩, True.intro⟩, step164591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141422 : Forces 17 181 17 [1,3,0,0,16,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step141423 : Forces 17 181 17 [1,3,0,0,0,9,12,14,16,8,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x2141ac20d5906a86b524d13c618830c2),(527,p 0x6b5a3491c318818c2),(526,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step141424 : Forces 17 181 17 [1,3,0,0,0,9,12,14,0,8,15,10,16,6,5,2] [] Required := by
  refine collision 6 8 11 13 26 ?_
  decide +kernel

theorem step111927 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,8,15,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141420⟩, step141421⟩, step141422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111928 : Forces 17 181 16 [1,3,0,0,0,9,12,14,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step89590 : Forces 17 181 15 [1,3,0,0,0,9,12,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111923⟩, step111924⟩, step111925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111926⟩, True.intro⟩, step111927⟩, True.intro⟩, step111928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111929 : Forces 17 181 16 [1,3,0,0,0,9,12,0,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step111930 : Forces 17 181 16 [1,3,15,0,0,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step141425 : Forces 17 181 17 [1,3,0,15,0,9,12,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step141426 : Forces 17 181 17 [1,3,16,15,0,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10001 [(143,p 0x10a0d61d316a18b49729071283111ca40c51862883142),(571,p 0x4283586cc5a862d254941c420c3c62902946),(429,p 0x2141ac3262d42d692a4a0e21061e3148),(2571,p 0x16b588420294a)] ?_
  decide +kernel

theorem step164594 : Forces 17 181 18 [1,3,0,15,16,9,12,0,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164595 : Forces 17 181 18 [1,3,17,15,16,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164596 : Forces 17 181 18 [1,3,0,15,16,9,12,17,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step164597 : Forces 17 181 18 [1,3,0,15,16,9,12,0,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step164598 : Forces 17 181 18 [1,3,0,15,16,9,12,0,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141427 : Forces 17 181 17 [1,3,0,15,16,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164596⟩, True.intro⟩, True.intro⟩, step164597⟩, True.intro⟩, step164598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164599 : Forces 17 181 18 [1,3,0,15,0,9,12,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164600 : Forces 17 181 18 [1,3,17,15,0,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164601 : Forces 17 181 18 [1,3,0,15,17,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step174655 : Forces 17 181 19 [1,3,0,15,0,9,12,16,14,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174656 : Forces 17 181 19 [1,3,18,15,0,9,12,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174657 : Forces 17 181 19 [1,3,0,15,18,9,12,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174658 : Forces 17 181 19 [1,3,0,15,0,9,12,16,14,8,17,10,18,6,5,2] [] Required := by
  refine collision 8 11 11 15 39 ?_
  decide +kernel

theorem step164602 : Forces 17 181 18 [1,3,0,15,0,9,12,16,14,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174656⟩, True.intro⟩, step174657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164603 : Forces 17 181 18 [1,3,0,15,0,9,12,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141428 : Forces 17 181 17 [1,3,0,15,0,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164600⟩, True.intro⟩, step164601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164602⟩, True.intro⟩, step164603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164604 : Forces 17 181 18 [1,3,0,15,0,9,12,0,14,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step164605 : Forces 17 181 18 [1,3,17,15,0,9,12,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164606 : Forces 17 181 18 [1,3,0,15,17,9,12,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164607 : Forces 17 181 18 [1,3,0,15,0,9,12,17,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step164608 : Forces 17 181 18 [1,3,0,15,0,9,12,0,14,8,16,10,17,6,5,2] [] Required := by
  refine collision 8 11 11 15 38 ?_
  decide +kernel

theorem step141429 : Forces 17 181 17 [1,3,0,15,0,9,12,0,14,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164605⟩, True.intro⟩, step164606⟩, True.intro⟩, True.intro⟩, step164607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141430 : Forces 17 181 17 [1,3,0,15,0,9,12,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111931 : Forces 17 181 16 [1,3,0,15,0,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141426⟩, True.intro⟩, step141427⟩, True.intro⟩, True.intro⟩, step141428⟩, True.intro⟩, True.intro⟩, step141429⟩, True.intro⟩, step141430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141431 : Forces 17 181 17 [1,3,0,0,15,9,12,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141432 : Forces 17 181 17 [1,3,16,0,15,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step164609 : Forces 17 181 18 [1,3,0,16,15,9,12,0,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164610 : Forces 17 181 18 [1,3,17,16,15,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step164611 : Forces 17 181 18 [1,3,0,16,15,9,12,17,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 31 ?_
  decide +kernel

theorem step174659 : Forces 17 181 19 [1,3,0,16,15,9,12,0,14,8,17,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174660 : Forces 17 181 19 [1,3,18,16,15,9,12,0,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 2 5 8 12 49 ?_
  decide +kernel

theorem step174661 : Forces 17 181 19 [1,3,0,16,15,9,12,18,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step174662 : Forces 17 181 19 [1,3,0,16,15,9,12,0,14,8,17,10,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164612 : Forces 17 181 18 [1,3,0,16,15,9,12,0,14,8,17,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164613 : Forces 17 181 18 [1,3,0,16,15,9,12,0,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 3 6 11 16 40 ?_
  decide +kernel

theorem step141433 : Forces 17 181 17 [1,3,0,16,15,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164611⟩, True.intro⟩, True.intro⟩, step164612⟩, True.intro⟩, step164613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164614 : Forces 17 181 18 [1,3,0,0,15,9,12,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164615 : Forces 17 181 18 [1,3,17,0,15,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174663 : Forces 17 181 19 [1,3,0,17,15,9,12,16,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174664 : Forces 17 181 19 [1,3,18,17,15,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174665 : Forces 17 181 19 [1,3,0,17,15,9,12,16,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 28 ?_
  decide +kernel

theorem step174666 : Forces 17 181 19 [1,3,0,17,15,9,12,16,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 4 6 12 14 24 ?_
  decide +kernel

theorem step164616 : Forces 17 181 18 [1,3,0,17,15,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174665⟩, True.intro⟩, step174666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164617 : Forces 17 181 18 [1,3,0,0,15,9,12,16,14,8,17,10,0,6,5,2] [] Required := by
  refine priced 9997 [(526,p 0x8506b0835641aa1cd4913c718838c2),(527,p 0x1ad6891c318818c2),(526,p 0x1218c6)] ?_
  decide +kernel

theorem step164618 : Forces 17 181 18 [1,3,0,0,15,9,12,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141434 : Forces 17 181 17 [1,3,0,0,15,9,12,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164615⟩, step164616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164617⟩, True.intro⟩, step164618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141435 : Forces 17 181 17 [1,3,0,0,15,9,12,0,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step141436 : Forces 17 181 17 [1,3,0,0,15,9,12,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111932 : Forces 17 181 16 [1,3,0,0,15,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141432⟩, step141433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141434⟩, True.intro⟩, True.intro⟩, step141435⟩, True.intro⟩, step141436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141437 : Forces 17 181 17 [1,3,0,0,0,9,12,15,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x10a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x8506b0e9ab50c5a45ad044f34518828c2),(8,p 0x426b5864c5a85ad23cb24418820c2),(4,p 0x35ad325ad43491c318818c2),(2,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step141438 : Forces 17 181 17 [1,3,16,0,0,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step164619 : Forces 17 181 18 [1,3,0,16,0,9,12,15,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a462d02d6726394834618830c2),(4,p 0x8506b109ab50c5a45ad02d6722394834618830c2),(12,p 0x42835874d5a862d22d6822394834518828c2),(8,p 0x2135ac3262d42d691e294824418820c2),(4,p 0x6b5a64b5a8314a1c318818c2),(2,p 0x1ad68b5ac294a1c318818c2)] ?_
  decide +kernel

theorem step164620 : Forces 17 181 18 [1,3,17,16,0,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step174667 : Forces 17 181 19 [1,3,0,16,17,9,12,15,14,8,0,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b48c5a05ace34618830c2),(4,p 0x10a0d621356a18b48b5a05ace34618830c2),(12,p 0x8506b0e9ab50c5a45ad034518828c2),(8,p 0x426b5864c5a85ad224418820c2),(4,p 0x35ad325ad41c318818c2),(2,p 0xd6b45ad61c318818c2)] ?_
  decide +kernel

theorem step174668 : Forces 17 181 19 [1,3,18,16,17,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174669 : Forces 17 181 19 [1,3,0,16,17,9,12,15,14,8,18,10,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 36 ?_
  decide +kernel

theorem step174670 : Forces 17 181 19 [1,3,0,16,17,9,12,15,14,8,0,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164621 : Forces 17 181 18 [1,3,0,16,17,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174669⟩, True.intro⟩, step174670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164622 : Forces 17 181 18 [1,3,0,16,0,9,12,15,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164623 : Forces 17 181 18 [1,3,0,16,0,9,12,15,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 11 13 27 ?_
  decide +kernel

theorem step141439 : Forces 17 181 17 [1,3,0,16,0,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164620⟩, True.intro⟩, step164621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164622⟩, True.intro⟩, step164623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141440 : Forces 17 181 17 [1,3,0,0,16,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step164624 : Forces 17 181 18 [1,3,0,0,0,9,12,15,14,8,16,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b544cf34618830c2),(4,p 0x10a0d6106ac6b5444f34618830c2),(12,p 0x10a0d60e6ac6b5444f34518828c2),(8,p 0x426b583cb24418820c2),(4,p 0x6b5a3491c318818c2),(2,p 0x6b5a2c91c318818c2)] ?_
  decide +kernel

theorem step164625 : Forces 17 181 18 [1,3,17,0,0,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step174671 : Forces 17 181 19 [1,3,0,17,0,9,12,15,14,8,16,10,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step174672 : Forces 17 181 19 [1,3,18,17,0,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 38 ?_
  decide +kernel

theorem step174673 : Forces 17 181 19 [1,3,0,17,18,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 27 ?_
  decide +kernel

theorem step174674 : Forces 17 181 19 [1,3,0,17,0,9,12,15,14,8,16,10,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step164626 : Forces 17 181 18 [1,3,0,17,0,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step174671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174672⟩, True.intro⟩, step174673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164627 : Forces 17 181 18 [1,3,0,0,17,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164628 : Forces 17 181 18 [1,3,0,0,0,9,12,15,14,8,16,10,17,6,5,2] [] Required := by
  refine collision 8 11 11 15 38 ?_
  decide +kernel

theorem step141441 : Forces 17 181 17 [1,3,0,0,0,9,12,15,14,8,16,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164625⟩, step164626⟩, step164627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141442 : Forces 17 181 17 [1,3,0,0,0,9,12,15,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step111933 : Forces 17 181 16 [1,3,0,0,0,9,12,15,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141438⟩, step141439⟩, step141440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141441⟩, True.intro⟩, step141442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111934 : Forces 17 181 16 [1,3,0,0,0,9,12,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 9999 [(430,p 0x2141ac20d5906a8735264c41c5a0c5513c718838c2),(215,p 0x427b5854941c420c3cd24418820c2),(753,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step111935 : Forces 17 181 16 [1,3,0,0,0,9,12,0,14,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89591 : Forces 17 181 15 [1,3,0,0,0,9,12,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111930⟩, step111931⟩, step111932⟩, True.intro⟩, True.intro⟩, step111933⟩, True.intro⟩, True.intro⟩, step111934⟩, True.intro⟩, step111935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89592 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835841ab20d51964b41c520c45134618830c2),(588,p 0x35ad2a42102c91c318818c2),(1177,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step89593 : Forces 17 181 15 [1,3,0,0,0,9,12,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41c520c4cf34618830c2),(4,p 0x109ab5195cb41c520c44f34618830c2),(12,p 0xe9ab5195ca41c4a0c44f34518828c2),(8,p 0xc98b51754941c420c3cb24418820c2),(4,p 0x64b5a8aa2420e3491c318818c2),(2,p 0x2d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step71577 : Forces 17 181 14 [1,3,0,0,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89587⟩, step89588⟩, step89589⟩, True.intro⟩, True.intro⟩, step89590⟩, step89591⟩, True.intro⟩, step89592⟩, True.intro⟩, step89593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53274 : Forces 17 181 13 [1,3,0,0,0,9,12,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71577
  decide +kernel

end Pure17L181
