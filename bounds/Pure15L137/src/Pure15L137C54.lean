import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4287 : Forces 15 137 11 [1,3,0,0,0,0,0,9,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step4288 : Forces 15 137 11 [1,3,10,0,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step9433 : Forces 15 137 12 [1,3,0,10,0,0,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step9434 : Forces 15 137 12 [1,3,11,10,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9435 : Forces 15 137 12 [1,3,0,10,11,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94941544731431882c518828c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step18319 : Forces 15 137 13 [1,3,0,10,0,11,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18320 : Forces 15 137 13 [1,3,12,10,0,11,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18321 : Forces 15 137 13 [1,3,0,10,12,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step35565 : Forces 15 137 15 [1,3,0,10,0,11,12,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35566 : Forces 15 137 15 [1,3,14,10,0,11,12,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35567 : Forces 15 137 15 [1,3,0,10,14,11,12,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35568 : Forces 15 137 15 [1,3,0,10,0,11,12,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step35569 : Forces 15 137 15 [1,3,0,10,0,11,12,9,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step28891 : Forces 15 137 14 [1,3,0,10,0,11,12,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35566⟩, True.intro⟩, step35567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35568⟩, True.intro⟩, step35569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18322 : Forces 15 137 13 [1,3,0,10,0,11,12,9,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28891
  decide +kernel

theorem step18323 : Forces 15 137 13 [1,3,0,10,0,11,0,9,12,5,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x3a72d4396918b41528e622394834518828c2),(1,p 0x3a72d4316916b41524e61e31482c518828c2),(6,p 0xe738529418c6)] ?_
  decide +kernel

theorem step18324 : Forces 15 137 13 [1,3,0,10,0,11,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9436 : Forces 15 137 12 [1,3,0,10,0,11,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18320⟩, True.intro⟩, step18321⟩, True.intro⟩, step18322⟩, True.intro⟩, step18323⟩, True.intro⟩, step18324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18325 : Forces 15 137 13 [1,3,0,10,0,0,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step18326 : Forces 15 137 13 [1,3,12,10,0,0,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18327 : Forces 15 137 13 [1,3,0,10,12,0,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step35570 : Forces 15 137 15 [1,3,0,10,0,12,11,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35571 : Forces 15 137 15 [1,3,14,10,0,12,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35572 : Forces 15 137 15 [1,3,0,10,14,12,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35573 : Forces 15 137 15 [1,3,0,10,0,12,11,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step35574 : Forces 15 137 15 [1,3,0,10,0,12,11,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step28892 : Forces 15 137 14 [1,3,0,10,0,12,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35571⟩, True.intro⟩, step35572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35573⟩, True.intro⟩, step35574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18328 : Forces 15 137 13 [1,3,0,10,0,12,11,9,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28892
  decide +kernel

theorem step18329 : Forces 15 137 13 [1,3,0,10,0,0,11,9,12,5,0,7,6,2] [] Required := by
  refine priced 33 [(3,p 0x1d396a18b48b5a0aa239482c518828c2),(2,p 0x1a294a1c318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step18330 : Forces 15 137 13 [1,3,0,10,0,0,11,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step9437 : Forces 15 137 12 [1,3,0,10,0,0,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18326⟩, True.intro⟩, step18327⟩, step18328⟩, True.intro⟩, True.intro⟩, step18329⟩, True.intro⟩, step18330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9438 : Forces 15 137 12 [1,3,0,10,0,0,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 10001 [(455,p 0x74e5a862d22d682aaa2394834518828c2),(454,p 0x74e5a862d22d682a99e31482c518828c2),(1364,p 0xf34529418c6)] ?_
  decide +kernel

theorem step9439 : Forces 15 137 12 [1,3,0,10,0,0,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4289 : Forces 15 137 11 [1,3,0,10,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9434⟩, True.intro⟩, step9435⟩, step9436⟩, step9437⟩, True.intro⟩, step9438⟩, True.intro⟩, step9439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9440 : Forces 15 137 12 [1,3,0,0,10,0,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step9441 : Forces 15 137 12 [1,3,11,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step9442 : Forces 15 137 12 [1,3,0,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94941544731431882c518828c2),(2,p 0x25291e318c)] ?_
  decide +kernel

theorem step18331 : Forces 15 137 13 [1,3,0,0,10,11,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18332 : Forces 15 137 13 [1,3,12,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18333 : Forces 15 137 13 [1,3,0,12,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step18334 : Forces 15 137 13 [1,3,0,0,10,11,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18335 : Forces 15 137 13 [1,3,0,0,10,11,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step18336 : Forces 15 137 13 [1,3,0,0,10,11,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9443 : Forces 15 137 12 [1,3,0,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18332⟩, step18333⟩, True.intro⟩, True.intro⟩, step18334⟩, True.intro⟩, step18335⟩, True.intro⟩, step18336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9444 : Forces 15 137 12 [1,3,0,0,10,0,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8c94940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step9445 : Forces 15 137 12 [1,3,0,0,10,0,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x74e5a862d22d682a990628f34518828c2),(715,p 0x192d6a2278c628b1c318818c2),(714,p 0xf18c61218c6)] ?_
  decide +kernel

theorem step9446 : Forces 15 137 12 [1,3,0,0,10,0,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4290 : Forces 15 137 11 [1,3,0,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9441⟩, step9442⟩, True.intro⟩, step9443⟩, step9444⟩, True.intro⟩, step9445⟩, True.intro⟩, step9446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9447 : Forces 15 137 12 [1,3,0,0,0,10,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step9448 : Forces 15 137 12 [1,3,11,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18337 : Forces 15 137 13 [1,3,0,11,0,10,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18338 : Forces 15 137 13 [1,3,12,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18339 : Forces 15 137 13 [1,3,0,11,12,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step35575 : Forces 15 137 15 [1,3,0,11,0,10,12,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35576 : Forces 15 137 15 [1,3,14,11,0,10,12,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35577 : Forces 15 137 15 [1,3,0,11,14,10,12,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step40527 : Forces 15 137 17 [1,3,0,11,0,10,12,9,14,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40528 : Forces 15 137 17 [1,3,16,11,0,10,12,9,14,5,0,7,6,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step42070 : Forces 15 137 18 [1,3,0,11,16,10,12,9,14,5,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42071 : Forces 15 137 18 [1,3,17,11,16,10,12,9,14,5,0,7,6,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step42072 : Forces 15 137 18 [1,3,0,11,16,10,12,9,14,5,17,7,6,2] [] Required := by
  refine collision 3 6 9 14 37 ?_
  decide +kernel

theorem step40529 : Forces 15 137 17 [1,3,0,11,16,10,12,9,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step42070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40530 : Forces 15 137 17 [1,3,0,11,0,10,12,9,14,5,16,7,6,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step38561 : Forces 15 137 16 [1,3,0,11,0,10,12,9,14,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step40527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40528⟩, True.intro⟩, step40529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35578 : Forces 15 137 15 [1,3,0,11,0,10,12,9,14,5,0,7,6,2] [] Required := by
  refine advance 11 14 ?_ step38561
  decide +kernel

theorem step35579 : Forces 15 137 15 [1,3,0,11,0,10,12,9,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step28893 : Forces 15 137 14 [1,3,0,11,0,10,12,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35576⟩, True.intro⟩, step35577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35578⟩, True.intro⟩, step35579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18340 : Forces 15 137 13 [1,3,0,11,0,10,12,9,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28893
  decide +kernel

theorem step18341 : Forces 15 137 13 [1,3,0,11,0,10,0,9,12,5,0,7,6,2] [] Required := by
  refine priced 25 [(1,p 0x3a72d4396918b41528e622394834518828c2),(1,p 0x3a72d4316916b41524e61e31482c518828c2),(6,p 0xe738529418c6)] ?_
  decide +kernel

theorem step18342 : Forces 15 137 13 [1,3,0,11,0,10,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9449 : Forces 15 137 12 [1,3,0,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18338⟩, True.intro⟩, step18339⟩, True.intro⟩, step18340⟩, True.intro⟩, step18341⟩, True.intro⟩, step18342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18343 : Forces 15 137 13 [1,3,0,0,11,10,0,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step18344 : Forces 15 137 13 [1,3,12,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18345 : Forces 15 137 13 [1,3,0,12,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step18346 : Forces 15 137 13 [1,3,0,0,11,10,12,9,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step18347 : Forces 15 137 13 [1,3,0,0,11,10,0,9,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step18348 : Forces 15 137 13 [1,3,0,0,11,10,0,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step9450 : Forces 15 137 12 [1,3,0,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18344⟩, step18345⟩, True.intro⟩, True.intro⟩, step18346⟩, True.intro⟩, step18347⟩, True.intro⟩, step18348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18349 : Forces 15 137 13 [1,3,0,0,0,10,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step18350 : Forces 15 137 13 [1,3,12,0,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step35580 : Forces 15 137 15 [1,3,0,12,0,10,11,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35581 : Forces 15 137 15 [1,3,14,12,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step35582 : Forces 15 137 15 [1,3,0,12,14,10,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35583 : Forces 15 137 15 [1,3,0,12,0,10,11,9,14,5,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a862d22d682239482c518828c2),(834,p 0xb5ac294a1c318818c2),(833,p 0x294a)] ?_
  decide +kernel

theorem step35584 : Forces 15 137 15 [1,3,0,12,0,10,11,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28894 : Forces 15 137 14 [1,3,0,12,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35581⟩, True.intro⟩, step35582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35583⟩, True.intro⟩, step35584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18351 : Forces 15 137 13 [1,3,0,12,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28894
  decide +kernel

theorem step35585 : Forces 15 137 15 [1,3,0,0,12,10,11,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step35586 : Forces 15 137 15 [1,3,14,0,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8b94940a49c68a41852082902),(2,p 0x16b58a4a42108)] ?_
  decide +kernel

theorem step35587 : Forces 15 137 15 [1,3,0,14,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c4a4c2c518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step35588 : Forces 15 137 15 [1,3,0,0,12,10,11,9,14,5,0,7,6,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d4316916b40f34518828c2),(434,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step35589 : Forces 15 137 15 [1,3,0,0,12,10,11,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step28895 : Forces 15 137 14 [1,3,0,0,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35586⟩, step35587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35588⟩, True.intro⟩, step35589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18352 : Forces 15 137 13 [1,3,0,0,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28895
  decide +kernel

theorem step18353 : Forces 15 137 13 [1,3,0,0,0,10,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step18354 : Forces 15 137 13 [1,3,0,0,0,10,11,9,0,5,12,7,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step9451 : Forces 15 137 12 [1,3,0,0,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18350⟩, step18351⟩, step18352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18353⟩, True.intro⟩, step18354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9452 : Forces 15 137 12 [1,3,0,0,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(357,p 0x74e5a872d231682a51cc44f34618830c2),(357,p 0x74e5a86ad22d682a51cc44f34518828c2),(715,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step9453 : Forces 15 137 12 [1,3,0,0,0,10,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step4291 : Forces 15 137 11 [1,3,0,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9448⟩, step9449⟩, step9450⟩, True.intro⟩, step9451⟩, True.intro⟩, step9452⟩, True.intro⟩, step9453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9454 : Forces 15 137 12 [1,3,0,0,0,0,10,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d2814939344f34518828c2),(2,p 0xe96b51729281293913cd24418820c2),(2,p 0xb5aca92940f3491c318818c2)] ?_
  decide +kernel

theorem step9455 : Forces 15 137 12 [1,3,11,0,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step18355 : Forces 15 137 13 [1,3,0,11,0,0,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step18356 : Forces 15 137 13 [1,3,12,11,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18357 : Forces 15 137 13 [1,3,0,11,12,0,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x3a72d45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step35590 : Forces 15 137 15 [1,3,0,11,0,12,10,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step35591 : Forces 15 137 15 [1,3,14,11,0,12,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step35592 : Forces 15 137 15 [1,3,0,11,14,12,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c524c2c518828c2)] ?_
  decide +kernel

theorem step35593 : Forces 15 137 15 [1,3,0,11,0,12,10,9,14,5,0,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step35594 : Forces 15 137 15 [1,3,0,11,0,12,10,9,0,5,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step28896 : Forces 15 137 14 [1,3,0,11,0,12,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step35590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35591⟩, True.intro⟩, step35592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35593⟩, True.intro⟩, step35594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18358 : Forces 15 137 13 [1,3,0,11,0,12,10,9,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step28896
  decide +kernel

theorem step18359 : Forces 15 137 13 [1,3,0,11,0,0,10,9,12,5,0,7,6,2] [] Required := by
  refine priced 33 [(3,p 0x1d396a18b48b5a0aa239482c518828c2),(2,p 0x1a294a1c318818c2),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step18360 : Forces 15 137 13 [1,3,0,11,0,0,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step9456 : Forces 15 137 12 [1,3,0,11,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18356⟩, True.intro⟩, step18357⟩, step18358⟩, True.intro⟩, True.intro⟩, step18359⟩, True.intro⟩, step18360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9457 : Forces 15 137 12 [1,3,0,0,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e5a8c94940a49c990628f2c518828c2),(477,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step18361 : Forces 15 137 13 [1,3,0,0,0,11,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c4a4c44f34518828c2),(2,p 0x3a5ad45ca4a04a4e3cd24418820c2),(2,p 0x2d6b2a4a503491c318818c2)] ?_
  decide +kernel

theorem step18362 : Forces 15 137 13 [1,3,12,0,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step18363 : Forces 15 137 13 [1,3,0,12,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(641,p 0x3a72d464a4a0524e29262239482c518828c2),(256,p 0x3a72d45ca4a0524e25262239482c518828c2),(129,p 0x1d356a2a525029271e314824418820c2),(384,p 0x16b58a4a4294a1c318818c2)] ?_
  decide +kernel

theorem step18364 : Forces 15 137 13 [1,3,0,0,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine priced 10000 [(333,p 0x1d396a325a50292714930f2c518828c2),(334,p 0x1d396a2e5250292712930f2c518828c2),(333,p 0x1d396a2e5250292712930d2c518828c2),(333,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step18365 : Forces 15 137 13 [1,3,0,0,0,11,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step18366 : Forces 15 137 13 [1,3,0,0,0,11,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step9458 : Forces 15 137 12 [1,3,0,0,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step18361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18362⟩, step18363⟩, step18364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18365⟩, True.intro⟩, step18366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9459 : Forces 15 137 12 [1,3,0,0,0,0,10,9,11,5,0,7,6,2] [] Required := by
  refine priced 33 [(3,p 0x3a72d4316916b41544f2c518828c2),(2,p 0xd2c91c318818c2),(1,p 0x63182108)] ?_
  decide +kernel

theorem step9460 : Forces 15 137 12 [1,3,0,0,0,0,10,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d2814939344f34518828c2),(2,p 0x1729281293913cd24418820c2),(2,p 0xa92940f3491c318818c2)] ?_
  decide +kernel

theorem step4292 : Forces 15 137 11 [1,3,0,0,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step9454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9455⟩, step9456⟩, step9457⟩, step9458⟩, True.intro⟩, True.intro⟩, step9459⟩, True.intro⟩, step9460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4293 : Forces 15 137 11 [1,3,0,0,0,0,0,9,10,5,0,7,6,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step4294 : Forces 15 137 11 [1,3,0,0,0,0,0,9,0,5,10,7,6,2] [] Required := by
  refine collision 9 11 11 14 15 ?_
  decide +kernel

theorem step2096 : Forces 15 137 10 [1,3,0,0,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step4287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4288⟩, step4289⟩, step4290⟩, step4291⟩, step4292⟩, True.intro⟩, step4293⟩, True.intro⟩, step4294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2097 : Forces 15 137 10 [1,3,0,0,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine priced 10004 [(619,p 0x1d396a1cb49755544f34518828c2),(103,p 0x1d396a1cb4975553cf2c518828c2),(103,p 0xc96b5133cf34b24418820c2),(309,p 0x16b5933cf2c91c318818c2),(1340,p 0x2279a59218c6)] ?_
  decide +kernel

theorem step2098 : Forces 15 137 10 [1,3,0,0,0,0,0,0,0,5,9,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x65755344f34518828c2),(2,p 0x5d54d13cd24418820c2),(2,p 0x55344f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
