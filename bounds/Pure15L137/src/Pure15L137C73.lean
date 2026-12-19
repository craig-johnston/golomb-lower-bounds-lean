import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4562 : Forces 15 137 11 [1,3,0,6,0,0,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa9a2394834518828c2),(2,p 0x1d2d6a2eaa689e314824418820c2),(2,p 0xb5acaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step4563 : Forces 15 137 11 [1,3,10,6,0,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 2 4 11 14 16 ?_
  decide +kernel

theorem step4564 : Forces 15 137 11 [1,3,0,6,10,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step10022 : Forces 15 137 12 [1,3,0,6,0,10,0,0,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step10023 : Forces 15 137 12 [1,3,11,6,0,10,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10024 : Forces 15 137 12 [1,3,0,6,11,10,0,0,0,8,0,9,5,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step10025 : Forces 15 137 12 [1,3,0,6,0,10,11,0,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e25061e39482c518828c2),(1,p 0x264210)] ?_
  decide +kernel

theorem step19150 : Forces 15 137 13 [1,3,0,6,0,10,0,11,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19151 : Forces 15 137 13 [1,3,12,6,0,10,0,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19152 : Forces 15 137 13 [1,3,0,6,12,10,0,11,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step29667 : Forces 15 137 14 [1,3,0,6,0,10,12,11,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29668 : Forces 15 137 14 [1,3,13,6,0,10,12,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29669 : Forces 15 137 14 [1,3,0,6,13,10,12,11,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step38719 : Forces 15 137 16 [1,3,0,6,0,10,12,11,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38720 : Forces 15 137 16 [1,3,15,6,0,10,12,11,13,8,0,9,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step38721 : Forces 15 137 16 [1,3,0,6,15,10,12,11,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step38722 : Forces 15 137 16 [1,3,0,6,0,10,12,11,13,8,15,9,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step35834 : Forces 15 137 15 [1,3,0,6,0,10,12,11,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38720⟩, True.intro⟩, step38721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29670 : Forces 15 137 14 [1,3,0,6,0,10,12,11,13,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35834
  decide +kernel

theorem step29671 : Forces 15 137 14 [1,3,0,6,0,10,12,11,0,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step19153 : Forces 15 137 13 [1,3,0,6,0,10,12,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29668⟩, True.intro⟩, step29669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29670⟩, True.intro⟩, step29671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29672 : Forces 15 137 14 [1,3,0,6,0,10,0,11,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29673 : Forces 15 137 14 [1,3,13,6,0,10,0,11,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29674 : Forces 15 137 14 [1,3,0,6,13,10,0,11,12,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step29675 : Forces 15 137 14 [1,3,0,6,0,10,13,11,12,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step29676 : Forces 15 137 14 [1,3,0,6,0,10,0,11,12,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step19154 : Forces 15 137 13 [1,3,0,6,0,10,0,11,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29673⟩, True.intro⟩, step29674⟩, True.intro⟩, step29675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19155 : Forces 15 137 13 [1,3,0,6,0,10,0,11,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10026 : Forces 15 137 12 [1,3,0,6,0,10,0,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step19150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19151⟩, True.intro⟩, step19152⟩, True.intro⟩, step19153⟩, True.intro⟩, step19154⟩, True.intro⟩, step19155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19156 : Forces 15 137 13 [1,3,0,6,0,10,0,0,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19157 : Forces 15 137 13 [1,3,12,6,0,10,0,0,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19158 : Forces 15 137 13 [1,3,0,6,12,10,0,0,11,8,0,9,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step29677 : Forces 15 137 14 [1,3,0,6,0,10,12,0,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29678 : Forces 15 137 14 [1,3,13,6,0,10,12,0,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29679 : Forces 15 137 14 [1,3,0,6,13,10,12,0,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38723 : Forces 15 137 16 [1,3,0,6,0,10,12,13,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38724 : Forces 15 137 16 [1,3,15,6,0,10,12,13,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38725 : Forces 15 137 16 [1,3,0,6,15,10,12,13,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step38726 : Forces 15 137 16 [1,3,0,6,0,10,12,13,11,8,15,9,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step35835 : Forces 15 137 15 [1,3,0,6,0,10,12,13,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38724⟩, True.intro⟩, step38725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29680 : Forces 15 137 14 [1,3,0,6,0,10,12,13,11,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35835
  decide +kernel

theorem step29681 : Forces 15 137 14 [1,3,0,6,0,10,12,0,11,8,13,9,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step19159 : Forces 15 137 13 [1,3,0,6,0,10,12,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29678⟩, True.intro⟩, step29679⟩, True.intro⟩, True.intro⟩, step29680⟩, True.intro⟩, True.intro⟩, step29681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29682 : Forces 15 137 14 [1,3,0,6,0,10,0,12,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29683 : Forces 15 137 14 [1,3,13,6,0,10,0,12,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29684 : Forces 15 137 14 [1,3,0,6,13,10,0,12,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29685 : Forces 15 137 14 [1,3,0,6,0,10,13,12,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step29686 : Forces 15 137 14 [1,3,0,6,0,10,0,12,11,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step19160 : Forces 15 137 13 [1,3,0,6,0,10,0,12,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29683⟩, True.intro⟩, step29684⟩, True.intro⟩, step29685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19161 : Forces 15 137 13 [1,3,0,6,0,10,0,0,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10027 : Forces 15 137 12 [1,3,0,6,0,10,0,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step19156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19157⟩, True.intro⟩, step19158⟩, True.intro⟩, step19159⟩, step19160⟩, True.intro⟩, True.intro⟩, step19161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10028 : Forces 15 137 12 [1,3,0,6,0,10,0,0,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4565 : Forces 15 137 11 [1,3,0,6,0,10,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step10022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10023⟩, True.intro⟩, step10024⟩, True.intro⟩, step10025⟩, step10026⟩, step10027⟩, True.intro⟩, step10028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4566 : Forces 15 137 11 [1,3,0,6,0,0,10,0,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cb51754a41c99e39482c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step10029 : Forces 15 137 12 [1,3,0,6,0,0,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step10030 : Forces 15 137 12 [1,3,11,6,0,0,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10031 : Forces 15 137 12 [1,3,0,6,11,0,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c9694154c8314398834518828c2),(1,p 0x74e5a8b9494154c8314398834518828c2)] ?_
  decide +kernel

theorem step19162 : Forces 15 137 13 [1,3,0,6,0,11,0,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19163 : Forces 15 137 13 [1,3,12,6,0,11,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19164 : Forces 15 137 13 [1,3,0,6,12,11,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step29687 : Forces 15 137 14 [1,3,0,6,0,11,12,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29688 : Forces 15 137 14 [1,3,13,6,0,11,12,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29689 : Forces 15 137 14 [1,3,0,6,13,11,12,10,0,8,0,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b96940a49c4a4c34518828c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step29690 : Forces 15 137 14 [1,3,0,6,0,11,12,10,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step29691 : Forces 15 137 14 [1,3,0,6,0,11,12,10,0,8,13,9,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step19165 : Forces 15 137 13 [1,3,0,6,0,11,12,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29688⟩, True.intro⟩, step29689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29690⟩, True.intro⟩, step29691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29692 : Forces 15 137 14 [1,3,0,6,0,11,0,10,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29693 : Forces 15 137 14 [1,3,13,6,0,11,0,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29694 : Forces 15 137 14 [1,3,0,6,13,11,0,10,12,8,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38727 : Forces 15 137 16 [1,3,0,6,0,11,13,10,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38728 : Forces 15 137 16 [1,3,15,6,0,11,13,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 4 5 7 24 ?_
  decide +kernel

theorem step42117 : Forces 15 137 18 [1,3,0,6,15,11,13,10,12,8,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42118 : Forces 15 137 18 [1,3,17,6,15,11,13,10,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42119 : Forces 15 137 18 [1,3,0,6,15,11,13,10,12,8,17,9,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step40561 : Forces 15 137 17 [1,3,0,6,15,11,13,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38729 : Forces 15 137 16 [1,3,0,6,15,11,13,10,12,8,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step40561
  decide +kernel

theorem step38730 : Forces 15 137 16 [1,3,0,6,0,11,13,10,12,8,15,9,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step35836 : Forces 15 137 15 [1,3,0,6,0,11,13,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38728⟩, True.intro⟩, step38729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29695 : Forces 15 137 14 [1,3,0,6,0,11,13,10,12,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35836
  decide +kernel

theorem step29696 : Forces 15 137 14 [1,3,0,6,0,11,0,10,12,8,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step19166 : Forces 15 137 13 [1,3,0,6,0,11,0,10,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29693⟩, True.intro⟩, step29694⟩, True.intro⟩, step29695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19167 : Forces 15 137 13 [1,3,0,6,0,11,0,10,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10032 : Forces 15 137 12 [1,3,0,6,0,11,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step19162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19163⟩, True.intro⟩, step19164⟩, True.intro⟩, step19165⟩, True.intro⟩, step19166⟩, True.intro⟩, step19167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10033 : Forces 15 137 12 [1,3,0,6,0,0,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8b94940a49c99e39482c518828c2),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step19168 : Forces 15 137 13 [1,3,0,6,0,0,0,10,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step19169 : Forces 15 137 13 [1,3,12,6,0,0,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19170 : Forces 15 137 13 [1,3,0,6,12,0,0,10,11,8,0,9,5,2] [] Required := by
  refine priced 10001 [(893,p 0x3a72d4316916b4154c8314398834518828c2),(178,p 0xb5ac89e318a24418820c2),(536,p 0x1e318c)] ?_
  decide +kernel

theorem step29697 : Forces 15 137 14 [1,3,0,6,0,12,0,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29698 : Forces 15 137 14 [1,3,13,6,0,12,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29699 : Forces 15 137 14 [1,3,0,6,13,12,0,10,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38731 : Forces 15 137 16 [1,3,0,6,0,12,13,10,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38732 : Forces 15 137 16 [1,3,15,6,0,12,13,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38733 : Forces 15 137 16 [1,3,0,6,15,12,13,10,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38734 : Forces 15 137 16 [1,3,0,6,0,12,13,10,11,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35837 : Forces 15 137 15 [1,3,0,6,0,12,13,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38732⟩, True.intro⟩, step38733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29700 : Forces 15 137 14 [1,3,0,6,0,12,13,10,11,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35837
  decide +kernel

theorem step29701 : Forces 15 137 14 [1,3,0,6,0,12,0,10,11,8,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step19171 : Forces 15 137 13 [1,3,0,6,0,12,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29698⟩, True.intro⟩, step29699⟩, True.intro⟩, step29700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29702 : Forces 15 137 14 [1,3,0,6,0,0,12,10,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29703 : Forces 15 137 14 [1,3,13,6,0,0,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29704 : Forces 15 137 14 [1,3,0,6,13,0,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step38735 : Forces 15 137 16 [1,3,0,6,0,13,12,10,11,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38736 : Forces 15 137 16 [1,3,15,6,0,13,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step38737 : Forces 15 137 16 [1,3,0,6,15,13,12,10,11,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38738 : Forces 15 137 16 [1,3,0,6,0,13,12,10,11,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35838 : Forces 15 137 15 [1,3,0,6,0,13,12,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38736⟩, True.intro⟩, step38737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29705 : Forces 15 137 14 [1,3,0,6,0,13,12,10,11,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35838
  decide +kernel

theorem step29706 : Forces 15 137 14 [1,3,0,6,0,0,12,10,11,8,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step19172 : Forces 15 137 13 [1,3,0,6,0,0,12,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29703⟩, True.intro⟩, step29704⟩, step29705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19173 : Forces 15 137 13 [1,3,0,6,0,0,0,10,11,8,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step10034 : Forces 15 137 12 [1,3,0,6,0,0,0,10,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step19168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19169⟩, True.intro⟩, step19170⟩, step19171⟩, step19172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10035 : Forces 15 137 12 [1,3,0,6,0,0,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step4567 : Forces 15 137 11 [1,3,0,6,0,0,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step10029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10030⟩, True.intro⟩, step10031⟩, step10032⟩, step10033⟩, True.intro⟩, step10034⟩, True.intro⟩, step10035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10036 : Forces 15 137 12 [1,3,0,6,0,0,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa9a2394834518828c2),(2,p 0xe96b50b5a4aa689e314824418820c2),(2,p 0x2d6b2689e314a1c318818c2)] ?_
  decide +kernel

theorem step10037 : Forces 15 137 12 [1,3,11,6,0,0,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10038 : Forces 15 137 12 [1,3,0,6,11,0,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 10003 [(167,p 0x74e5a872d25d5549314418834618830c2),(500,p 0x74e5a862d25d54c8314398834518828c2),(333,p 0x74c5a85ad255544731439882c518828c2),(167,p 0x89e318c)] ?_
  decide +kernel

theorem step19174 : Forces 15 137 13 [1,3,0,6,0,11,0,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19175 : Forces 15 137 13 [1,3,12,6,0,11,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19176 : Forces 15 137 13 [1,3,0,6,12,11,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29707 : Forces 15 137 14 [1,3,0,6,0,11,12,0,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29708 : Forces 15 137 14 [1,3,13,6,0,11,12,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29709 : Forces 15 137 14 [1,3,0,6,13,11,12,0,10,8,0,9,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step29710 : Forces 15 137 14 [1,3,0,6,0,11,12,13,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step29711 : Forces 15 137 14 [1,3,0,6,0,11,12,0,10,8,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19177 : Forces 15 137 13 [1,3,0,6,0,11,12,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29708⟩, True.intro⟩, step29709⟩, True.intro⟩, True.intro⟩, step29710⟩, True.intro⟩, True.intro⟩, step29711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29712 : Forces 15 137 14 [1,3,0,6,0,11,0,12,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29713 : Forces 15 137 14 [1,3,13,6,0,11,0,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29714 : Forces 15 137 14 [1,3,0,6,13,11,0,12,10,8,0,9,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step38739 : Forces 15 137 16 [1,3,0,6,0,11,13,12,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38740 : Forces 15 137 16 [1,3,15,6,0,11,13,12,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step38741 : Forces 15 137 16 [1,3,0,6,15,11,13,12,10,8,0,9,5,2] [] Required := by
  refine priced 42 [(3,p 0xe9cb50e5a45ad034618830c2),(1,p 0x325ad424418820c2)] ?_
  decide +kernel

theorem step38742 : Forces 15 137 16 [1,3,0,6,0,11,13,12,10,8,15,9,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step35839 : Forces 15 137 15 [1,3,0,6,0,11,13,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38740⟩, True.intro⟩, step38741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29715 : Forces 15 137 14 [1,3,0,6,0,11,13,12,10,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35839
  decide +kernel

theorem step29716 : Forces 15 137 14 [1,3,0,6,0,11,0,12,10,8,13,9,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step19178 : Forces 15 137 13 [1,3,0,6,0,11,0,12,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29713⟩, True.intro⟩, step29714⟩, True.intro⟩, step29715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19179 : Forces 15 137 13 [1,3,0,6,0,11,0,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10039 : Forces 15 137 12 [1,3,0,6,0,11,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step19174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19175⟩, True.intro⟩, step19176⟩, True.intro⟩, step19177⟩, step19178⟩, True.intro⟩, True.intro⟩, step19179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10040 : Forces 15 137 12 [1,3,0,6,0,0,11,0,10,8,0,9,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a85ad254a41c99e39482c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step19180 : Forces 15 137 13 [1,3,0,6,0,0,0,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step19181 : Forces 15 137 13 [1,3,12,6,0,0,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step19182 : Forces 15 137 13 [1,3,0,6,12,0,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step29717 : Forces 15 137 14 [1,3,0,6,0,12,0,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29718 : Forces 15 137 14 [1,3,13,6,0,12,0,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29719 : Forces 15 137 14 [1,3,0,6,13,12,0,11,10,8,0,9,5,2] [] Required := by
  refine priced 9997 [(714,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(238,p 0x192d6a2239cc24418820c2),(715,p 0x39ce)] ?_
  decide +kernel

theorem step38743 : Forces 15 137 16 [1,3,0,6,0,12,13,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38744 : Forces 15 137 16 [1,3,15,6,0,12,13,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step38745 : Forces 15 137 16 [1,3,0,6,15,12,13,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38746 : Forces 15 137 16 [1,3,0,6,0,12,13,11,10,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35840 : Forces 15 137 15 [1,3,0,6,0,12,13,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38744⟩, True.intro⟩, step38745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29720 : Forces 15 137 14 [1,3,0,6,0,12,13,11,10,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35840
  decide +kernel

theorem step29721 : Forces 15 137 14 [1,3,0,6,0,12,0,11,10,8,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step19183 : Forces 15 137 13 [1,3,0,6,0,12,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29718⟩, True.intro⟩, step29719⟩, True.intro⟩, step29720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29722 : Forces 15 137 14 [1,3,0,6,0,0,12,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a09a2394834518828c2),(2,p 0xe96b50b5a489e314824418820c2),(2,p 0x2d6b1e314a1c318818c2)] ?_
  decide +kernel

theorem step29723 : Forces 15 137 14 [1,3,13,6,0,0,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step29724 : Forces 15 137 14 [1,3,0,6,13,0,12,11,10,8,0,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x74e5a862d24c731439882c518828c2),(370,p 0x74c5a85ad24c731439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step38747 : Forces 15 137 16 [1,3,0,6,0,13,12,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step38748 : Forces 15 137 16 [1,3,15,6,0,13,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step38749 : Forces 15 137 16 [1,3,0,6,15,13,12,11,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step38750 : Forces 15 137 16 [1,3,0,6,0,13,12,11,10,8,15,9,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step35841 : Forces 15 137 15 [1,3,0,6,0,13,12,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step38747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38748⟩, True.intro⟩, step38749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29725 : Forces 15 137 14 [1,3,0,6,0,13,12,11,10,8,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step35841
  decide +kernel

theorem step29726 : Forces 15 137 14 [1,3,0,6,0,0,12,11,10,8,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step19184 : Forces 15 137 13 [1,3,0,6,0,0,12,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step29722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29723⟩, True.intro⟩, step29724⟩, step29725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19185 : Forces 15 137 13 [1,3,0,6,0,0,0,11,10,8,12,9,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step10041 : Forces 15 137 12 [1,3,0,6,0,0,0,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step19180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19181⟩, True.intro⟩, step19182⟩, step19183⟩, step19184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10042 : Forces 15 137 12 [1,3,0,6,0,0,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step4568 : Forces 15 137 11 [1,3,0,6,0,0,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step10036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10037⟩, True.intro⟩, step10038⟩, step10039⟩, step10040⟩, step10041⟩, True.intro⟩, True.intro⟩, step10042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4569 : Forces 15 137 11 [1,3,0,6,0,0,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa9a2394834518828c2),(2,p 0x2eaa689e314824418820c2),(2,p 0xaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step2228 : Forces 15 137 10 [1,3,0,6,0,0,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step4562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4563⟩, True.intro⟩, step4564⟩, step4565⟩, step4566⟩, step4567⟩, step4568⟩, True.intro⟩, step4569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1457 : Forces 15 137 9 [1,3,0,6,0,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62ceb2baa9a2394834518828c2),(1,p 0x74e62cbaeaa689e314824418820c2)] ?_
  decide +kernel

theorem step2229 : Forces 15 137 10 [1,3,0,6,0,0,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa9a2394834518828c2),(2,p 0x3abaeaa689e314824418820c2),(2,p 0xbaaaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step2230 : Forces 15 137 10 [1,3,9,6,0,0,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 2 4 11 14 15 ?_
  decide +kernel

theorem step2231 : Forces 15 137 10 [1,3,0,6,9,0,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 11 14 15 ?_
  decide +kernel

end Pure15L137
