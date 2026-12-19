import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29255 : Forces 14 118 11 [1,3,0,0,0,6,0,5,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step29256 : Forces 14 118 11 [1,3,10,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step53990 : Forces 14 118 12 [1,3,0,10,0,6,0,5,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step53991 : Forces 14 118 12 [1,3,11,10,0,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step53992 : Forces 14 118 12 [1,3,0,10,11,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step53993 : Forces 14 118 12 [1,3,0,10,0,6,11,5,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step93632 : Forces 14 118 13 [1,3,0,10,0,6,0,5,11,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step93633 : Forces 14 118 13 [1,3,12,10,0,6,0,5,11,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136349 : Forces 14 118 14 [1,3,0,10,12,6,0,5,11,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136350 : Forces 14 118 14 [1,3,13,10,12,6,0,5,11,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136351 : Forces 14 118 14 [1,3,0,10,12,6,13,5,11,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step136352 : Forces 14 118 14 [1,3,0,10,12,6,0,5,11,13,8,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step93634 : Forces 14 118 13 [1,3,0,10,12,6,0,5,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step136349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136351⟩, True.intro⟩, True.intro⟩, step136352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93635 : Forces 14 118 13 [1,3,0,10,0,6,12,5,11,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93636 : Forces 14 118 13 [1,3,0,10,0,6,0,5,11,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step53994 : Forces 14 118 12 [1,3,0,10,0,6,0,5,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step93632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93633⟩, True.intro⟩, step93634⟩, True.intro⟩, step93635⟩, True.intro⟩, True.intro⟩, step93636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93637 : Forces 14 118 13 [1,3,0,10,0,6,0,5,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step93638 : Forces 14 118 13 [1,3,12,10,0,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93639 : Forces 14 118 13 [1,3,0,10,12,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93640 : Forces 14 118 13 [1,3,0,10,0,6,12,5,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93641 : Forces 14 118 13 [1,3,0,10,0,6,0,5,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step53995 : Forces 14 118 12 [1,3,0,10,0,6,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step93637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93638⟩, True.intro⟩, step93639⟩, True.intro⟩, step93640⟩, True.intro⟩, step93641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29257 : Forces 14 118 11 [1,3,0,10,0,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step53990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53991⟩, True.intro⟩, step53992⟩, True.intro⟩, step53993⟩, True.intro⟩, step53994⟩, step53995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53996 : Forces 14 118 12 [1,3,0,0,10,6,0,5,0,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step53997 : Forces 14 118 12 [1,3,11,0,10,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step93642 : Forces 14 118 13 [1,3,0,11,10,6,0,5,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step93643 : Forces 14 118 13 [1,3,12,11,10,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93644 : Forces 14 118 13 [1,3,0,11,10,6,12,5,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93645 : Forces 14 118 13 [1,3,0,11,10,6,0,5,12,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step93646 : Forces 14 118 13 [1,3,0,11,10,6,0,5,0,12,8,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step53998 : Forces 14 118 12 [1,3,0,11,10,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step93642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93644⟩, True.intro⟩, step93645⟩, step93646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53999 : Forces 14 118 12 [1,3,0,0,10,6,11,5,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step54000 : Forces 14 118 12 [1,3,0,0,10,6,0,5,11,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step93647 : Forces 14 118 13 [1,3,0,0,10,6,0,5,0,11,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step93648 : Forces 14 118 13 [1,3,12,0,10,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step93649 : Forces 14 118 13 [1,3,0,12,10,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step93650 : Forces 14 118 13 [1,3,0,0,10,6,12,5,0,11,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93651 : Forces 14 118 13 [1,3,0,0,10,6,0,5,12,11,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step54001 : Forces 14 118 12 [1,3,0,0,10,6,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step93647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93648⟩, step93649⟩, True.intro⟩, True.intro⟩, step93650⟩, True.intro⟩, step93651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29258 : Forces 14 118 11 [1,3,0,0,10,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step53996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53997⟩, step53998⟩, True.intro⟩, True.intro⟩, step53999⟩, True.intro⟩, step54000⟩, step54001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29259 : Forces 14 118 11 [1,3,0,0,0,6,10,5,0,0,8,7,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step29260 : Forces 14 118 11 [1,3,0,0,0,6,0,5,10,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step54002 : Forces 14 118 12 [1,3,0,0,0,6,0,5,0,10,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step54003 : Forces 14 118 12 [1,3,11,0,0,6,0,5,0,10,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step54004 : Forces 14 118 12 [1,3,0,11,0,6,0,5,0,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step54005 : Forces 14 118 12 [1,3,0,0,11,6,0,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step54006 : Forces 14 118 12 [1,3,0,0,0,6,11,5,0,10,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step54007 : Forces 14 118 12 [1,3,0,0,0,6,0,5,11,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29261 : Forces 14 118 11 [1,3,0,0,0,6,0,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step54002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54003⟩, step54004⟩, step54005⟩, True.intro⟩, step54006⟩, True.intro⟩, step54007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15656 : Forces 14 118 10 [1,3,0,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step29255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29256⟩, step29257⟩, step29258⟩, True.intro⟩, step29259⟩, True.intro⟩, step29260⟩, step29261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7585 : Forces 14 118 9 [1,3,0,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15656
  decide +kernel

theorem step3246 : Forces 14 118 8 [1,3,0,0,0,0,6,5,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d2814939344f34518828c2),(2,p 0x6db6d529281293913cd24418820c2),(2,p 0x36daa992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3247 : Forces 14 118 8 [1,3,7,0,0,0,6,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step7586 : Forces 14 118 9 [1,3,0,7,0,0,6,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c9a2394834518828c2),(2,p 0x36db6a94940949c89e314824418820c2),(2,p 0x6db55325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7587 : Forces 14 118 9 [1,3,8,7,0,0,6,5,0,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step7588 : Forces 14 118 9 [1,3,0,7,8,0,6,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(170,p 0x1b6db6cb4a0524e4c8314418834518828c2),(625,p 0x1b6db6cb4a0524e4c8314398834518828c2),(171,p 0x1b6db54a4a04a4e4c831439882c518828c2),(57,p 0x1b6d95494a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step7589 : Forces 14 118 9 [1,3,0,7,0,8,6,5,0,0,0,0,2] [] Required := by
  refine priced 9996 [(173,p 0x1b6db6cd4a06a4e35262a494844818840c2),(40,p 0x1b6db6cd4a05a4e292626494844818840c2),(200,p 0x1b6db54a4a04a4e25261e314824418820c2),(627,p 0xdb6daa525025271e314824418820c2),(200,p 0xdb6baa525025271e314824418820c2)] ?_
  decide +kernel

theorem step7590 : Forces 14 118 9 [1,3,0,7,0,0,6,5,8,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x1b6db354916a40b51c9a641482c518828c2),(606,p 0x1b6db354916a40a51c9a641482c518828c2),(76,p 0x1b6db354916a40a51c9a239482c518828c2),(530,p 0x6db5ca524896294824418820c2),(227,p 0x6cb5ac318c)] ?_
  decide +kernel

theorem step7591 : Forces 14 118 9 [1,3,0,7,0,0,6,5,0,8,0,0,2] [] Required := by
  refine priced 10002 [(142,p 0x1b6cd5a8d9a940b49caa241482c518828c2),(158,p 0x1b6cd5a8b96940a49caa239482c518828c2),(348,p 0x1b6cd5a8b96940a49c8a239482c518828c2),(31,p 0x1b6cd5a8a94940a49c89e314824418820c2),(632,p 0x1b6cd5a8a94940949c89e314824418820c2),(32,p 0x1b6cb5a8a94940949c896294824418820c2)] ?_
  decide +kernel

theorem step7592 : Forces 14 118 9 [1,3,0,7,0,0,6,5,0,0,8,0,2] [] Required := by
  refine priced 10001 [(167,p 0x1b358b36d96940b49c9a241482c518828c2),(500,p 0x1b358b36c96940a49c9a241482c518828c2),(333,p 0x1b358b36a94940949c89e314824418820c2),(333,p 0x1b358b2ea92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step15657 : Forces 14 118 10 [1,3,0,7,0,0,6,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step15658 : Forces 14 118 10 [1,3,9,7,0,0,6,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step15659 : Forces 14 118 10 [1,3,0,7,9,0,6,5,0,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x6db5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15660 : Forces 14 118 10 [1,3,0,7,0,9,6,5,0,0,0,8,2] [] Required := by
  refine priced 10002 [(521,p 0x6db5ca4a0524e252622394824418820c2),(312,p 0x6db54a4a04a4e252622394824418820c2),(105,p 0x6db54a4a04a4e25261e314824418820c2),(312,p 0x36daa525025271e314824418820c2),(104,p 0x36caa525025271e314824418820c2),(313,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step15661 : Forces 14 118 10 [1,3,0,7,0,0,6,5,9,0,0,8,2] [] Required := by
  refine priced 10003 [(82,p 0x6db35491aa40b51caa641482c518828c2),(124,p 0x6db354916a40b51c9a641482c518828c2),(370,p 0x6db354916a40a51c9a641482c518828c2),(124,p 0x6db354916a40a51c9a239482c518828c2),(617,p 0x1b5ca52489a294824418820c2),(164,p 0x5ad6)] ?_
  decide +kernel

theorem step15662 : Forces 14 118 10 [1,3,0,7,0,0,6,5,0,9,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8c96940a49c9a239482c518828c2),(666,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step93652 : Forces 14 118 13 [1,3,0,7,0,0,6,5,0,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step93653 : Forces 14 118 13 [1,3,12,7,0,0,6,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step93654 : Forces 14 118 13 [1,3,0,7,12,0,6,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step136353 : Forces 14 118 14 [1,3,0,7,0,12,6,5,0,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136354 : Forces 14 118 14 [1,3,13,7,0,12,6,5,0,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136355 : Forces 14 118 14 [1,3,0,7,13,12,6,5,0,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0x36b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step136356 : Forces 14 118 14 [1,3,0,7,0,12,6,5,13,0,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136357 : Forces 14 118 14 [1,3,0,7,0,12,6,5,0,13,9,8,2] [] Required := by
  refine priced 10003 [(556,p 0x5ca4a0524e252622394824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93655 : Forces 14 118 13 [1,3,0,7,0,12,6,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step136353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136354⟩, True.intro⟩, step136355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136356⟩, step136357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93656 : Forces 14 118 13 [1,3,0,7,0,0,6,5,12,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step93657 : Forces 14 118 13 [1,3,0,7,0,0,6,5,0,12,9,8,2] [] Required := by
  refine priced 10000 [(667,p 0xc96940a49c9a239482c518828c2),(666,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step54008 : Forces 14 118 12 [1,3,0,7,0,0,6,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step93652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93653⟩, True.intro⟩, step93654⟩, step93655⟩, True.intro⟩, True.intro⟩, step93656⟩, step93657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29262 : Forces 14 118 11 [1,3,0,7,0,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step54008
  decide +kernel

theorem step15663 : Forces 14 118 10 [1,3,0,7,0,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29262
  decide +kernel

theorem step7593 : Forces 14 118 9 [1,3,0,7,0,0,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15658⟩, True.intro⟩, step15659⟩, step15660⟩, True.intro⟩, True.intro⟩, step15661⟩, step15662⟩, step15663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3248 : Forces 14 118 8 [1,3,0,7,0,0,6,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7587⟩, True.intro⟩, step7588⟩, step7589⟩, True.intro⟩, True.intro⟩, step7590⟩, step7591⟩, step7592⟩, step7593⟩, True.intro⟩
  decide +kernel

theorem step7594 : Forces 14 118 9 [1,3,0,0,7,0,6,5,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c990628f34518828c2),(2,p 0x36db6a94940949c88e628d24418820c2),(2,p 0x1b6d54c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7595 : Forces 14 118 9 [1,3,8,0,7,0,6,5,0,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step7596 : Forces 14 118 9 [1,3,0,8,7,0,6,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(170,p 0x1b6db6cb4a0524e4c8314418834518828c2),(625,p 0x1b6db6cb4a0524e4c8314398834518828c2),(171,p 0x1b6db54a4a04a4e4c831439882c518828c2),(57,p 0x1b6d95494a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step7597 : Forces 14 118 9 [1,3,0,0,7,8,6,5,0,0,0,0,2] [] Required := by
  refine priced 9999 [(238,p 0x1b6db6cd4a06a4e2d2616929544818840c2),(714,p 0x6db6d5292812938d24418820c2),(477,p 0x36daa99294091c318818c2)] ?_
  decide +kernel

theorem step7598 : Forces 14 118 9 [1,3,0,0,7,0,6,5,8,0,0,0,2] [] Required := by
  refine priced 10003 [(247,p 0x1b6db354916a40b51c99262912c518828c2),(741,p 0x1b6db2d4916a40a51c990628d2c518828c2),(247,p 0x1b6ca52878e628b1c318818c2),(123,p 0x1b6ca52878c62891c318818c2),(247,p 0x325ad6)] ?_
  decide +kernel

theorem step7599 : Forces 14 118 9 [1,3,0,0,7,0,6,5,0,8,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step15664 : Forces 14 118 10 [1,3,0,0,7,0,6,5,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15665 : Forces 14 118 10 [1,3,9,0,7,0,6,5,0,0,8,0,2] [] Required := by
  refine priced 10003 [(606,p 0xd9ac59b5cb4a0524e4c831468a41852082902),(455,p 0xd9ac59b5ca4a04a4e44831468a41852082902),(454,p 0x6cd62cba64a503c63142108),(76,p 0x366b1655325281e318a),(379,p 0xd9ac5954c94a0318c)] ?_
  decide +kernel

theorem step15666 : Forces 14 118 10 [1,3,0,9,7,0,6,5,0,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15667 : Forces 14 118 10 [1,3,0,0,7,9,6,5,0,0,8,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15668 : Forces 14 118 10 [1,3,0,0,7,0,6,5,9,0,8,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15669 : Forces 14 118 10 [1,3,0,0,7,0,6,5,0,9,8,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step15670 : Forces 14 118 10 [1,3,0,0,7,0,6,5,0,0,8,9,2] [] Required := by
  refine collision 6 8 11 13 11 ?_
  decide +kernel

theorem step7600 : Forces 14 118 9 [1,3,0,0,7,0,6,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step15664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15665⟩, step15666⟩, True.intro⟩, step15667⟩, True.intro⟩, True.intro⟩, step15668⟩, step15669⟩, True.intro⟩, step15670⟩, True.intro⟩
  decide +kernel

theorem step15671 : Forces 14 118 10 [1,3,0,0,7,0,6,5,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step15672 : Forces 14 118 10 [1,3,9,0,7,0,6,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(741,p 0x6db5ca4a0524e44831458a41852082902),(740,p 0x6d754a4a04a4e44831458841842082102),(371,p 0x36aa64a503c63142108),(741,p 0x2e5294)] ?_
  decide +kernel

theorem step15673 : Forces 14 118 10 [1,3,0,9,7,0,6,5,0,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x6db5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15674 : Forces 14 118 10 [1,3,0,0,7,9,6,5,0,0,0,8,2] [] Required := by
  refine priced 10008 [(73,p 0x6db6cd4a06a4e35261a92954c818840c2),(48,p 0x6db6cd4a06a4e2d261492954c818840c2),(73,p 0x6db6cd4a06a4e2d2614929544718838c2),(896,p 0x1b6d5292812938d24418820c2),(387,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step15675 : Forces 14 118 10 [1,3,0,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine priced 9999 [(321,p 0x6db354916a40b51c992628f2c518828c2),(184,p 0x6db2d4916a40a51c992628f2c518828c2),(321,p 0x6db2d4916a40a51c992628d2c518828c2),(137,p 0x6db2d4916a40a51c990628b2c518828c2),(367,p 0x6ca52878c628b1c318818c2),(230,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step15676 : Forces 14 118 10 [1,3,0,0,7,0,6,5,0,9,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step93658 : Forces 14 118 13 [1,3,0,0,7,0,6,5,0,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93659 : Forces 14 118 13 [1,3,12,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step93660 : Forces 14 118 13 [1,3,0,12,7,0,6,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step93661 : Forces 14 118 13 [1,3,0,0,7,12,6,5,0,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step93662 : Forces 14 118 13 [1,3,0,0,7,0,6,5,12,0,9,8,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step136358 : Forces 14 118 14 [1,3,0,0,7,0,6,5,0,12,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136359 : Forces 14 118 14 [1,3,13,0,7,0,6,5,0,12,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136360 : Forces 14 118 14 [1,3,0,13,7,0,6,5,0,12,9,8,2] [] Required := by
  refine priced 10000 [(370,p 0x64b4a0524e4c831441882c518828c2),(371,p 0x64b4a0524e4c831439882c518828c2),(370,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step136361 : Forces 14 118 14 [1,3,0,0,7,13,6,5,0,12,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step136362 : Forces 14 118 14 [1,3,0,0,7,0,6,5,13,12,9,8,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step93663 : Forces 14 118 13 [1,3,0,0,7,0,6,5,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step136358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136359⟩, step136360⟩, True.intro⟩, step136361⟩, True.intro⟩, True.intro⟩, step136362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54009 : Forces 14 118 12 [1,3,0,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step93658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93659⟩, step93660⟩, True.intro⟩, step93661⟩, True.intro⟩, True.intro⟩, step93662⟩, step93663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29263 : Forces 14 118 11 [1,3,0,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step54009
  decide +kernel

theorem step15677 : Forces 14 118 10 [1,3,0,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29263
  decide +kernel

theorem step7601 : Forces 14 118 9 [1,3,0,0,7,0,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15672⟩, step15673⟩, True.intro⟩, step15674⟩, True.intro⟩, True.intro⟩, step15675⟩, step15676⟩, step15677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3249 : Forces 14 118 8 [1,3,0,0,7,0,6,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7595⟩, step7596⟩, True.intro⟩, step7597⟩, True.intro⟩, True.intro⟩, step7598⟩, step7599⟩, step7600⟩, step7601⟩, True.intro⟩
  decide +kernel

theorem step3250 : Forces 14 118 8 [1,3,0,0,0,7,6,5,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step3251 : Forces 14 118 8 [1,3,0,0,0,0,6,5,7,0,0,0,2] [] Required := by
  refine priced 10000 [(156,p 0x36db66a9235481aa3954d33c618830c2),(52,p 0x36db66a922d4816a3934d12c518828c2),(261,p 0x36db66a922d4816a3934cf2c518828c2),(52,p 0x36db65a922d4814a3934cf2c518828c2),(521,p 0x1b6d7294914a4113cb24418820c2),(520,p 0xdb6a94a48f2cb1c318818c2),(157,p 0x1b2d6b162108)] ?_
  decide +kernel

theorem step3252 : Forces 14 118 8 [1,3,0,0,0,0,6,5,0,7,0,0,2] [] Required := by
  refine priced 10003 [(714,p 0x36d9ab517292814939144f2c418820c2),(715,p 0x36d9ab517292814939144b2c418820c2)] ?_
  decide +kernel

end Pure14L118
