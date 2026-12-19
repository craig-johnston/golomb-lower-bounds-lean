import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6378 : Forces 15 137 11 [1,3,0,9,0,0,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa9a2394834518828c2),(2,p 0x1d2d6a2eaa689e314824418820c2),(2,p 0xb5acaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step6379 : Forces 15 137 11 [1,3,10,9,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step6380 : Forces 15 137 11 [1,3,0,9,10,0,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(154,p 0xe9cb5195d54c8314398834618830c2),(615,p 0xe9cb5195d54c8314398834518828c2),(154,p 0xe9cb5195554c8314398834518828c2),(462,p 0x5513c631818c6)] ?_
  decide +kernel

theorem step14866 : Forces 15 137 12 [1,3,0,9,0,10,0,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step14867 : Forces 15 137 12 [1,3,11,9,0,10,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14868 : Forces 15 137 12 [1,3,0,9,11,10,0,0,0,6,0,8,5,2] [] Required := by
  refine priced 9997 [(294,p 0x74e5a8eaea94730839441c834618830c2),(294,p 0x74e5a8caea92730839439c834618830c2),(294,p 0x74e5a8caaa92730839439c834518828c2),(589,p 0x9a239ce)] ?_
  decide +kernel

theorem step26370 : Forces 15 137 13 [1,3,0,9,0,10,11,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26371 : Forces 15 137 13 [1,3,12,9,0,10,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26372 : Forces 15 137 13 [1,3,0,9,12,10,11,0,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step37707 : Forces 15 137 15 [1,3,0,9,0,10,11,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37708 : Forces 15 137 15 [1,3,14,9,0,10,11,12,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step37709 : Forces 15 137 15 [1,3,0,9,14,10,11,12,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step41646 : Forces 15 137 17 [1,3,0,9,0,10,11,12,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41647 : Forces 15 137 17 [1,3,16,9,0,10,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41648 : Forces 15 137 17 [1,3,0,9,16,10,11,12,14,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step41649 : Forces 15 137 17 [1,3,0,9,0,10,11,12,14,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 14 37 ?_
  decide +kernel

theorem step40096 : Forces 15 137 16 [1,3,0,9,0,10,11,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41647⟩, True.intro⟩, step41648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37710 : Forces 15 137 15 [1,3,0,9,0,10,11,12,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40096
  decide +kernel

theorem step37711 : Forces 15 137 15 [1,3,0,9,0,10,11,12,0,6,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step33879 : Forces 15 137 14 [1,3,0,9,0,10,11,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37708⟩, True.intro⟩, step37709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37710⟩, True.intro⟩, step37711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26373 : Forces 15 137 13 [1,3,0,9,0,10,11,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33879
  decide +kernel

theorem step37712 : Forces 15 137 15 [1,3,0,9,0,10,11,0,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step37713 : Forces 15 137 15 [1,3,14,9,0,10,11,0,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37714 : Forces 15 137 15 [1,3,0,9,14,10,11,0,12,6,0,8,5,2] [] Required := by
  refine priced 13 [(1,p 0xe9cb50e5a4b94838a418420a34618830c2),(1,p 0x842018c6)] ?_
  decide +kernel

theorem step41650 : Forces 15 137 17 [1,3,0,9,0,10,11,14,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41651 : Forces 15 137 17 [1,3,16,9,0,10,11,14,12,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step41652 : Forces 15 137 17 [1,3,0,9,16,10,11,14,12,6,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step41653 : Forces 15 137 17 [1,3,0,9,0,10,11,14,12,6,16,8,5,2] [] Required := by
  refine collision 6 9 9 14 37 ?_
  decide +kernel

theorem step40097 : Forces 15 137 16 [1,3,0,9,0,10,11,14,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41651⟩, True.intro⟩, step41652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37715 : Forces 15 137 15 [1,3,0,9,0,10,11,14,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40097
  decide +kernel

theorem step37716 : Forces 15 137 15 [1,3,0,9,0,10,11,0,12,6,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step33880 : Forces 15 137 14 [1,3,0,9,0,10,11,0,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37713⟩, True.intro⟩, step37714⟩, True.intro⟩, True.intro⟩, step37715⟩, True.intro⟩, True.intro⟩, step37716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26374 : Forces 15 137 13 [1,3,0,9,0,10,11,0,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33880
  decide +kernel

theorem step26375 : Forces 15 137 13 [1,3,0,9,0,10,11,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14869 : Forces 15 137 12 [1,3,0,9,0,10,11,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26371⟩, True.intro⟩, step26372⟩, True.intro⟩, True.intro⟩, step26373⟩, step26374⟩, True.intro⟩, step26375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26376 : Forces 15 137 13 [1,3,0,9,0,10,0,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26377 : Forces 15 137 13 [1,3,12,9,0,10,0,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26378 : Forces 15 137 13 [1,3,0,9,12,10,0,11,0,6,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step37717 : Forces 15 137 15 [1,3,0,9,0,10,12,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37718 : Forces 15 137 15 [1,3,14,9,0,10,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step37719 : Forces 15 137 15 [1,3,0,9,14,10,12,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step41654 : Forces 15 137 17 [1,3,0,9,0,10,12,11,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41655 : Forces 15 137 17 [1,3,16,9,0,10,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41656 : Forces 15 137 17 [1,3,0,9,16,10,12,11,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step41657 : Forces 15 137 17 [1,3,0,9,0,10,12,11,14,6,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step40098 : Forces 15 137 16 [1,3,0,9,0,10,12,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41655⟩, True.intro⟩, step41656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37720 : Forces 15 137 15 [1,3,0,9,0,10,12,11,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40098
  decide +kernel

theorem step37721 : Forces 15 137 15 [1,3,0,9,0,10,12,11,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33881 : Forces 15 137 14 [1,3,0,9,0,10,12,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37718⟩, True.intro⟩, step37719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37720⟩, True.intro⟩, step37721⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26379 : Forces 15 137 13 [1,3,0,9,0,10,12,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33881
  decide +kernel

theorem step37722 : Forces 15 137 15 [1,3,0,9,0,10,0,11,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37723 : Forces 15 137 15 [1,3,14,9,0,10,0,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37724 : Forces 15 137 15 [1,3,0,9,14,10,0,11,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step41658 : Forces 15 137 17 [1,3,0,9,0,10,14,11,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41659 : Forces 15 137 17 [1,3,16,9,0,10,14,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step41660 : Forces 15 137 17 [1,3,0,9,16,10,14,11,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 25 ?_
  decide +kernel

theorem step41661 : Forces 15 137 17 [1,3,0,9,0,10,14,11,12,6,16,8,5,2] [] Required := by
  refine collision 7 10 10 13 29 ?_
  decide +kernel

theorem step40099 : Forces 15 137 16 [1,3,0,9,0,10,14,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41659⟩, True.intro⟩, step41660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37725 : Forces 15 137 15 [1,3,0,9,0,10,14,11,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40099
  decide +kernel

theorem step37726 : Forces 15 137 15 [1,3,0,9,0,10,0,11,12,6,14,8,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step33882 : Forces 15 137 14 [1,3,0,9,0,10,0,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37723⟩, True.intro⟩, step37724⟩, True.intro⟩, step37725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26380 : Forces 15 137 13 [1,3,0,9,0,10,0,11,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33882
  decide +kernel

theorem step26381 : Forces 15 137 13 [1,3,0,9,0,10,0,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14870 : Forces 15 137 12 [1,3,0,9,0,10,0,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26377⟩, True.intro⟩, step26378⟩, True.intro⟩, step26379⟩, True.intro⟩, step26380⟩, True.intro⟩, step26381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14871 : Forces 15 137 12 [1,3,0,9,0,10,0,0,11,6,0,8,5,2] [] Required := by
  refine priced 10003 [(455,p 0x74e5a872d25d528e622394834618830c2),(454,p 0x74e5a85ad255520e61e31482c418820c2),(1364,p 0x88e738529418c6),(454,p 0x2239ce)] ?_
  decide +kernel

theorem step14872 : Forces 15 137 12 [1,3,0,9,0,10,0,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step6381 : Forces 15 137 11 [1,3,0,9,0,10,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14867⟩, True.intro⟩, step14868⟩, True.intro⟩, step14869⟩, step14870⟩, step14871⟩, True.intro⟩, step14872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14873 : Forces 15 137 12 [1,3,0,9,0,0,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c9a2394834518828c2),(2,p 0xe96b51754941c89e314824418820c2),(2,p 0x5ad655321071e314a1c318818c2)] ?_
  decide +kernel

theorem step14874 : Forces 15 137 12 [1,3,11,9,0,0,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14875 : Forces 15 137 12 [1,3,0,9,11,0,10,0,0,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step26382 : Forces 15 137 13 [1,3,0,9,0,11,10,0,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26383 : Forces 15 137 13 [1,3,12,9,0,11,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26384 : Forces 15 137 13 [1,3,0,9,12,11,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step37727 : Forces 15 137 15 [1,3,0,9,0,11,10,12,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37728 : Forces 15 137 15 [1,3,14,9,0,11,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step37729 : Forces 15 137 15 [1,3,0,9,14,11,10,12,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step41662 : Forces 15 137 17 [1,3,0,9,0,11,10,12,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41663 : Forces 15 137 17 [1,3,16,9,0,11,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41664 : Forces 15 137 17 [1,3,0,9,16,11,10,12,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41665 : Forces 15 137 17 [1,3,0,9,0,11,10,12,14,6,16,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step40100 : Forces 15 137 16 [1,3,0,9,0,11,10,12,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41663⟩, True.intro⟩, step41664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37730 : Forces 15 137 15 [1,3,0,9,0,11,10,12,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40100
  decide +kernel

theorem step37731 : Forces 15 137 15 [1,3,0,9,0,11,10,12,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33883 : Forces 15 137 14 [1,3,0,9,0,11,10,12,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37728⟩, True.intro⟩, step37729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37730⟩, True.intro⟩, step37731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26385 : Forces 15 137 13 [1,3,0,9,0,11,10,12,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33883
  decide +kernel

theorem step26386 : Forces 15 137 13 [1,3,0,9,0,11,10,0,12,6,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e25061e39482c518828c2),(1,p 0x10840529418c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step26387 : Forces 15 137 13 [1,3,0,9,0,11,10,0,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step14876 : Forces 15 137 12 [1,3,0,9,0,11,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26383⟩, True.intro⟩, step26384⟩, True.intro⟩, True.intro⟩, step26385⟩, step26386⟩, True.intro⟩, step26387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26388 : Forces 15 137 13 [1,3,0,9,0,0,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26389 : Forces 15 137 13 [1,3,12,9,0,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26390 : Forces 15 137 13 [1,3,0,9,12,0,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37732 : Forces 15 137 15 [1,3,0,9,0,12,10,11,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37733 : Forces 15 137 15 [1,3,14,9,0,12,10,11,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(357,p 0x1d396a32525029271293111ca40c51852882942),(357,p 0xe9cb517292814938f18a40a51852882942),(1072,p 0xc96b51529281a2948)] ?_
  decide +kernel

theorem step37734 : Forces 15 137 15 [1,3,0,9,14,12,10,11,0,6,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x74e5a8c94940a49c4a4c34518828c2),(527,p 0x74e5a8b94940a49c4a4c2c518828c2),(1052,p 0x4a52)] ?_
  decide +kernel

theorem step41666 : Forces 15 137 17 [1,3,0,9,0,12,10,11,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41667 : Forces 15 137 17 [1,3,16,9,0,12,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41668 : Forces 15 137 17 [1,3,0,9,16,12,10,11,14,6,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step41669 : Forces 15 137 17 [1,3,0,9,0,12,10,11,14,6,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step40101 : Forces 15 137 16 [1,3,0,9,0,12,10,11,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41667⟩, True.intro⟩, step41668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37735 : Forces 15 137 15 [1,3,0,9,0,12,10,11,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40101
  decide +kernel

theorem step37736 : Forces 15 137 15 [1,3,0,9,0,12,10,11,0,6,14,8,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step33884 : Forces 15 137 14 [1,3,0,9,0,12,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37733⟩, True.intro⟩, step37734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37735⟩, True.intro⟩, step37736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26391 : Forces 15 137 13 [1,3,0,9,0,12,10,11,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33884
  decide +kernel

theorem step26392 : Forces 15 137 13 [1,3,0,9,0,0,10,11,12,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cb50b5a499e31482c518828c2),(1,p 0x1a294a),(1,p 0x318c)] ?_
  decide +kernel

theorem step26393 : Forces 15 137 13 [1,3,0,9,0,0,10,11,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14877 : Forces 15 137 12 [1,3,0,9,0,0,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26389⟩, True.intro⟩, step26390⟩, step26391⟩, True.intro⟩, True.intro⟩, step26392⟩, True.intro⟩, step26393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14878 : Forces 15 137 12 [1,3,0,9,0,0,10,0,11,6,0,8,5,2] [] Required := by
  refine priced 10001 [(455,p 0x74e5a86ad25ca41caa2394834518828c2),(454,p 0x74e5a862d254a41c99e31482c518828c2),(1364,p 0x421034529418c6)] ?_
  decide +kernel

theorem step14879 : Forces 15 137 12 [1,3,0,9,0,0,10,0,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c9a2394834518828c2),(2,p 0x1754941c89e314824418820c2),(2,p 0x55321071e314a1c318818c2)] ?_
  decide +kernel

theorem step6382 : Forces 15 137 11 [1,3,0,9,0,0,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14874⟩, True.intro⟩, step14875⟩, step14876⟩, True.intro⟩, step14877⟩, step14878⟩, True.intro⟩, step14879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14880 : Forces 15 137 12 [1,3,0,9,0,0,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step14881 : Forces 15 137 12 [1,3,11,9,0,0,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step14882 : Forces 15 137 12 [1,3,0,9,11,0,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 80 [(1,p 0x74e5a8c9694154c8314398834618830c2),(5,p 0x74e5a8c9694154c8314398834518828c2),(2,p 0x74c5a8b94941544731431882c518828c2),(6,p 0x25291e318c)] ?_
  decide +kernel

theorem step26394 : Forces 15 137 13 [1,3,0,9,0,11,0,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step26395 : Forces 15 137 13 [1,3,12,9,0,11,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26396 : Forces 15 137 13 [1,3,0,9,12,11,0,10,0,6,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a92730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(909,p 0x94a439ce)] ?_
  decide +kernel

theorem step37737 : Forces 15 137 15 [1,3,0,9,0,11,12,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37738 : Forces 15 137 15 [1,3,14,9,0,11,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step37739 : Forces 15 137 15 [1,3,0,9,14,11,12,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step41670 : Forces 15 137 17 [1,3,0,9,0,11,12,10,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41671 : Forces 15 137 17 [1,3,16,9,0,11,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step41672 : Forces 15 137 17 [1,3,0,9,16,11,12,10,14,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41673 : Forces 15 137 17 [1,3,0,9,0,11,12,10,14,6,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step40102 : Forces 15 137 16 [1,3,0,9,0,11,12,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41671⟩, True.intro⟩, step41672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37740 : Forces 15 137 15 [1,3,0,9,0,11,12,10,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40102
  decide +kernel

theorem step37741 : Forces 15 137 15 [1,3,0,9,0,11,12,10,0,6,14,8,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step33885 : Forces 15 137 14 [1,3,0,9,0,11,12,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37738⟩, True.intro⟩, step37739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37740⟩, True.intro⟩, step37741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26397 : Forces 15 137 13 [1,3,0,9,0,11,12,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33885
  decide +kernel

theorem step37742 : Forces 15 137 15 [1,3,0,9,0,11,0,10,12,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step37743 : Forces 15 137 15 [1,3,14,9,0,11,0,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step37744 : Forces 15 137 15 [1,3,0,9,14,11,0,10,12,6,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1d396a1cb48b5a0a94730839439c834618830c2),(769,p 0x739c18c6),(770,p 0x39ce)] ?_
  decide +kernel

theorem step41674 : Forces 15 137 17 [1,3,0,9,0,11,14,10,12,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41675 : Forces 15 137 17 [1,3,16,9,0,11,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step41676 : Forces 15 137 17 [1,3,0,9,16,11,14,10,12,6,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 36 ?_
  decide +kernel

theorem step41677 : Forces 15 137 17 [1,3,0,9,0,11,14,10,12,6,16,8,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step40103 : Forces 15 137 16 [1,3,0,9,0,11,14,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41675⟩, True.intro⟩, step41676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37745 : Forces 15 137 15 [1,3,0,9,0,11,14,10,12,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40103
  decide +kernel

theorem step37746 : Forces 15 137 15 [1,3,0,9,0,11,0,10,12,6,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step33886 : Forces 15 137 14 [1,3,0,9,0,11,0,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37743⟩, True.intro⟩, step37744⟩, True.intro⟩, step37745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26398 : Forces 15 137 13 [1,3,0,9,0,11,0,10,12,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33886
  decide +kernel

theorem step26399 : Forces 15 137 13 [1,3,0,9,0,11,0,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step14883 : Forces 15 137 12 [1,3,0,9,0,11,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26395⟩, True.intro⟩, step26396⟩, True.intro⟩, step26397⟩, True.intro⟩, step26398⟩, True.intro⟩, step26399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26400 : Forces 15 137 13 [1,3,0,9,0,0,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c9a2394834518828c2),(2,p 0x74b5a8b94940949c89e314824418820c2),(2,p 0x16b59525281e314a1c318818c2)] ?_
  decide +kernel

theorem step26401 : Forces 15 137 13 [1,3,12,9,0,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step26402 : Forces 15 137 13 [1,3,0,9,12,0,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step37747 : Forces 15 137 15 [1,3,0,9,0,12,11,10,0,6,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step37748 : Forces 15 137 15 [1,3,14,9,0,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step37749 : Forces 15 137 15 [1,3,0,9,14,12,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step41678 : Forces 15 137 17 [1,3,0,9,0,12,11,10,14,6,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step41679 : Forces 15 137 17 [1,3,16,9,0,12,11,10,14,6,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step42405 : Forces 15 137 18 [1,3,0,9,16,12,11,10,14,6,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42406 : Forces 15 137 18 [1,3,17,9,16,12,11,10,14,6,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step42407 : Forces 15 137 18 [1,3,0,9,16,12,11,10,14,6,17,8,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step41680 : Forces 15 137 17 [1,3,0,9,16,12,11,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step42405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41681 : Forces 15 137 17 [1,3,0,9,0,12,11,10,14,6,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step40104 : Forces 15 137 16 [1,3,0,9,0,12,11,10,14,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step41678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41679⟩, True.intro⟩, step41680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37750 : Forces 15 137 15 [1,3,0,9,0,12,11,10,14,6,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step40104
  decide +kernel

theorem step37751 : Forces 15 137 15 [1,3,0,9,0,12,11,10,0,6,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step33887 : Forces 15 137 14 [1,3,0,9,0,12,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step37747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37748⟩, True.intro⟩, step37749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37750⟩, True.intro⟩, step37751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26403 : Forces 15 137 13 [1,3,0,9,0,12,11,10,0,6,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step33887
  decide +kernel

theorem step26404 : Forces 15 137 13 [1,3,0,9,0,0,11,10,12,6,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cb50b5a499e31482c518828c2),(1,p 0x1a294a),(1,p 0x318c)] ?_
  decide +kernel

theorem step26405 : Forces 15 137 13 [1,3,0,9,0,0,11,10,0,6,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96940a49c9a2394834518828c2),(2,p 0xb94940949c89e314824418820c2),(2,p 0x1525281e314a1c318818c2)] ?_
  decide +kernel

theorem step14884 : Forces 15 137 12 [1,3,0,9,0,0,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step26400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26401⟩, True.intro⟩, step26402⟩, step26403⟩, True.intro⟩, True.intro⟩, step26404⟩, True.intro⟩, step26405⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14885 : Forces 15 137 12 [1,3,0,9,0,0,0,10,11,6,0,8,5,2] [] Required := by
  refine priced 10005 [(435,p 0x74e5a872d22d682aaa2394834518828c2),(435,p 0x3a72d431692a99e31482c518828c2),(1739,p 0xf34529418c6)] ?_
  decide +kernel

theorem step14886 : Forces 15 137 12 [1,3,0,9,0,0,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step6383 : Forces 15 137 11 [1,3,0,9,0,0,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step14880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14881⟩, True.intro⟩, step14882⟩, step14883⟩, step14884⟩, True.intro⟩, step14885⟩, True.intro⟩, step14886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6384 : Forces 15 137 11 [1,3,0,9,0,0,0,0,10,6,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cb50e5a4baa99e39482c518828c2),(3077,p 0x44f34529418c6)] ?_
  decide +kernel

theorem step6385 : Forces 15 137 11 [1,3,0,9,0,0,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa9a2394834518828c2),(2,p 0x2eaa689e314824418820c2),(2,p 0xaa689e314a1c318818c2)] ?_
  decide +kernel

theorem step2627 : Forces 15 137 10 [1,3,0,9,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step6378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6379⟩, True.intro⟩, step6380⟩, step6381⟩, step6382⟩, step6383⟩, step6384⟩, True.intro⟩, step6385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
