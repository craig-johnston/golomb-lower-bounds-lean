import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22487 : Forces 14 118 10 [3,1,0,0,0,6,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22488 : Forces 14 118 10 [3,1,9,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step42387 : Forces 14 118 11 [3,1,0,9,0,6,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step42388 : Forces 14 118 11 [3,1,10,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(517,p 0x36daea9273111ca40c51852882942),(62,p 0x36baa99073111ca40a51852882942),(27,p 0x36baa990730f18a40a51852882942),(418,p 0x6d755320e61e3148),(27,p 0x6d74d31ce61e3148),(10,p 0x6534d11ce61a3148),(99,p 0x5d34d11ce61a2948),(275,p 0x154d3447398314a),(89,p 0x5534c839c314a),(10,p 0x55344839c294a),(179,p 0x1344739c294a)] ?_
  decide +kernel

theorem step42389 : Forces 14 118 11 [3,1,0,9,10,6,0,0,0,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x36dae992730839441c834618828c2),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step42390 : Forces 14 118 11 [3,1,0,9,0,6,10,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x36aa64a0e21061e314824418820c2),(1666,p 0x154c8420294a)] ?_
  decide +kernel

theorem step80993 : Forces 14 118 12 [3,1,0,9,0,6,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80994 : Forces 14 118 12 [3,1,11,9,0,6,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129099 : Forces 14 118 13 [3,1,0,9,11,6,0,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129100 : Forces 14 118 13 [3,1,12,9,11,6,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129101 : Forces 14 118 13 [3,1,0,9,11,6,12,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52)] ?_
  decide +kernel

theorem step172677 : Forces 14 118 15 [3,1,0,9,11,6,0,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172678 : Forces 14 118 15 [3,1,14,9,11,6,0,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172679 : Forces 14 118 15 [3,1,0,9,11,6,14,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step172680 : Forces 14 118 15 [3,1,0,9,11,6,0,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step158716 : Forces 14 118 14 [3,1,0,9,11,6,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172679⟩, True.intro⟩, True.intro⟩, step172680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129102 : Forces 14 118 13 [3,1,0,9,11,6,0,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158716
  decide +kernel

theorem step129103 : Forces 14 118 13 [3,1,0,9,11,6,0,10,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step80995 : Forces 14 118 12 [3,1,0,9,11,6,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129101⟩, True.intro⟩, step129102⟩, step129103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80996 : Forces 14 118 12 [3,1,0,9,0,6,11,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step129104 : Forces 14 118 13 [3,1,0,9,0,6,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129105 : Forces 14 118 13 [3,1,12,9,0,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129106 : Forces 14 118 13 [3,1,0,9,12,6,0,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129107 : Forces 14 118 13 [3,1,0,9,0,6,12,10,11,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x365a9229481e314824418820c2),(834,p 0x1b29491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step129108 : Forces 14 118 13 [3,1,0,9,0,6,0,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80997 : Forces 14 118 12 [3,1,0,9,0,6,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129105⟩, True.intro⟩, step129106⟩, True.intro⟩, step129107⟩, True.intro⟩, True.intro⟩, step129108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80998 : Forces 14 118 12 [3,1,0,9,0,6,0,10,0,11,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42391 : Forces 14 118 11 [3,1,0,9,0,6,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step80993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80994⟩, True.intro⟩, step80995⟩, True.intro⟩, step80996⟩, True.intro⟩, step80997⟩, step80998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80999 : Forces 14 118 12 [3,1,0,9,0,6,0,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step81000 : Forces 14 118 12 [3,1,11,9,0,6,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step81001 : Forces 14 118 12 [3,1,0,9,11,6,0,0,10,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step81002 : Forces 14 118 12 [3,1,0,9,0,6,11,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step129109 : Forces 14 118 13 [3,1,0,9,0,6,0,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129110 : Forces 14 118 13 [3,1,12,9,0,6,0,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129111 : Forces 14 118 13 [3,1,0,9,12,6,0,11,10,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129112 : Forces 14 118 13 [3,1,0,9,0,6,12,11,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step129113 : Forces 14 118 13 [3,1,0,9,0,6,0,11,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81003 : Forces 14 118 12 [3,1,0,9,0,6,0,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129110⟩, True.intro⟩, step129111⟩, True.intro⟩, step129112⟩, True.intro⟩, True.intro⟩, step129113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81004 : Forces 14 118 12 [3,1,0,9,0,6,0,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42392 : Forces 14 118 11 [3,1,0,9,0,6,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step80999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81000⟩, True.intro⟩, step81001⟩, True.intro⟩, step81002⟩, step81003⟩, True.intro⟩, step81004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42393 : Forces 14 118 11 [3,1,0,9,0,6,0,0,0,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x174d120e61e314824418820c2),(1666,p 0x1344739c294a)] ?_
  decide +kernel

theorem step22489 : Forces 14 118 10 [3,1,0,9,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42388⟩, True.intro⟩, step42389⟩, True.intro⟩, step42390⟩, step42391⟩, step42392⟩, step42393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22490 : Forces 14 118 10 [3,1,0,0,9,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step22491 : Forces 14 118 10 [3,1,0,0,0,6,9,0,0,0,8,5,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step42394 : Forces 14 118 11 [3,1,0,0,0,6,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step42395 : Forces 14 118 11 [3,1,10,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9a941324e62268c41862083102),(4,p 0x1b5494a088e730d2c420c2104),(4,p 0x2a99294111ce61a2108),(4,p 0x2a992940f1ce61a2108)] ?_
  decide +kernel

theorem step81005 : Forces 14 118 12 [3,1,0,10,0,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81006 : Forces 14 118 12 [3,1,11,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129114 : Forces 14 118 13 [3,1,0,10,11,6,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129115 : Forces 14 118 13 [3,1,12,10,11,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129116 : Forces 14 118 13 [3,1,0,10,11,6,12,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step129117 : Forces 14 118 13 [3,1,0,10,11,6,0,9,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129118 : Forces 14 118 13 [3,1,0,10,11,6,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step81007 : Forces 14 118 12 [3,1,0,10,11,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129116⟩, True.intro⟩, step129117⟩, step129118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81008 : Forces 14 118 12 [3,1,0,10,0,6,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa4a5025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step129119 : Forces 14 118 13 [3,1,0,10,0,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129120 : Forces 14 118 13 [3,1,12,10,0,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172681 : Forces 14 118 15 [3,1,0,10,12,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172682 : Forces 14 118 15 [3,1,14,10,12,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172683 : Forces 14 118 15 [3,1,0,10,12,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172684 : Forces 14 118 15 [3,1,0,10,12,6,0,9,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step158717 : Forces 14 118 14 [3,1,0,10,12,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172683⟩, True.intro⟩, True.intro⟩, step172684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129121 : Forces 14 118 13 [3,1,0,10,12,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158717
  decide +kernel

theorem step172685 : Forces 14 118 15 [3,1,0,10,0,6,12,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172686 : Forces 14 118 15 [3,1,14,10,0,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172687 : Forces 14 118 15 [3,1,0,10,14,6,12,9,11,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step172688 : Forces 14 118 15 [3,1,0,10,0,6,12,9,11,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step158718 : Forces 14 118 14 [3,1,0,10,0,6,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172686⟩, True.intro⟩, step172687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129122 : Forces 14 118 13 [3,1,0,10,0,6,12,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158718
  decide +kernel

theorem step129123 : Forces 14 118 13 [3,1,0,10,0,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step81009 : Forces 14 118 12 [3,1,0,10,0,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129120⟩, True.intro⟩, step129121⟩, True.intro⟩, step129122⟩, True.intro⟩, True.intro⟩, step129123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81010 : Forces 14 118 12 [3,1,0,10,0,6,0,9,0,11,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42396 : Forces 14 118 11 [3,1,0,10,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81006⟩, True.intro⟩, step81007⟩, True.intro⟩, step81008⟩, True.intro⟩, step81009⟩, step81010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81011 : Forces 14 118 12 [3,1,0,0,10,6,0,9,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step81012 : Forces 14 118 12 [3,1,11,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129124 : Forces 14 118 13 [3,1,0,11,10,6,0,9,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step129125 : Forces 14 118 13 [3,1,12,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129126 : Forces 14 118 13 [3,1,0,11,10,6,12,9,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step129127 : Forces 14 118 13 [3,1,0,11,10,6,0,9,12,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129128 : Forces 14 118 13 [3,1,0,11,10,6,0,9,0,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step81013 : Forces 14 118 12 [3,1,0,11,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step129124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129126⟩, True.intro⟩, step129127⟩, step129128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81014 : Forces 14 118 12 [3,1,0,0,10,6,11,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x1b6cd4a0524e252612929134618830c2),(476,p 0x32a92940d1c318818c2),(953,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step129129 : Forces 14 118 13 [3,1,0,0,10,6,0,9,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129130 : Forces 14 118 13 [3,1,12,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172689 : Forces 14 118 15 [3,1,0,12,10,6,0,9,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172690 : Forces 14 118 15 [3,1,14,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172691 : Forces 14 118 15 [3,1,0,12,10,6,14,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172692 : Forces 14 118 15 [3,1,0,12,10,6,0,9,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step158719 : Forces 14 118 14 [3,1,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172691⟩, True.intro⟩, True.intro⟩, step172692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129131 : Forces 14 118 13 [3,1,0,12,10,6,0,9,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158719
  decide +kernel

theorem step129132 : Forces 14 118 13 [3,1,0,0,10,6,12,9,11,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x14a5091c318818c2),(6667,p 0xa5282108)] ?_
  decide +kernel

theorem step129133 : Forces 14 118 13 [3,1,0,0,10,6,0,9,11,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step81015 : Forces 14 118 12 [3,1,0,0,10,6,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step129129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129130⟩, step129131⟩, True.intro⟩, True.intro⟩, step129132⟩, True.intro⟩, True.intro⟩, step129133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81016 : Forces 14 118 12 [3,1,0,0,10,6,0,9,0,11,8,5,2] [] Required := by
  refine priced 9999 [(172,p 0xd9a941524e612729134618830c2),(345,p 0xd96941324e610728f34618828c2),(690,p 0xa9294111ce60e728d1c318818c2),(690,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step42397 : Forces 14 118 11 [3,1,0,0,10,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81012⟩, step81013⟩, True.intro⟩, True.intro⟩, step81014⟩, True.intro⟩, step81015⟩, step81016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42398 : Forces 14 118 11 [3,1,0,0,0,6,10,9,0,0,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x36c94940949c4a4c44f24418820c2),(370,p 0x1b54a4a04a4e3cd24418820c2),(741,p 0xba64a5034b1c318818c2),(370,p 0xaa64a503491c318818c2)] ?_
  decide +kernel

theorem step81017 : Forces 14 118 12 [3,1,0,0,0,6,0,9,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step81018 : Forces 14 118 12 [3,1,11,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129134 : Forces 14 118 13 [3,1,0,11,0,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129135 : Forces 14 118 13 [3,1,12,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172693 : Forces 14 118 15 [3,1,0,11,12,6,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172694 : Forces 14 118 15 [3,1,14,11,12,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172695 : Forces 14 118 15 [3,1,0,11,12,6,14,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172696 : Forces 14 118 15 [3,1,0,11,12,6,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step158720 : Forces 14 118 14 [3,1,0,11,12,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172695⟩, True.intro⟩, True.intro⟩, step172696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129136 : Forces 14 118 13 [3,1,0,11,12,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158720
  decide +kernel

theorem step129137 : Forces 14 118 13 [3,1,0,11,0,6,12,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step129138 : Forces 14 118 13 [3,1,0,11,0,6,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81019 : Forces 14 118 12 [3,1,0,11,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129135⟩, True.intro⟩, step129136⟩, True.intro⟩, step129137⟩, True.intro⟩, True.intro⟩, step129138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129139 : Forces 14 118 13 [3,1,0,0,11,6,0,9,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129140 : Forces 14 118 13 [3,1,12,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172697 : Forces 14 118 15 [3,1,0,12,11,6,0,9,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172698 : Forces 14 118 15 [3,1,14,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172699 : Forces 14 118 15 [3,1,0,12,11,6,14,9,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step172700 : Forces 14 118 15 [3,1,0,12,11,6,0,9,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step158721 : Forces 14 118 14 [3,1,0,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172699⟩, True.intro⟩, True.intro⟩, step172700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129141 : Forces 14 118 13 [3,1,0,12,11,6,0,9,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158721
  decide +kernel

theorem step129142 : Forces 14 118 13 [3,1,0,0,11,6,12,9,10,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b314914a40d24418820c2),(2,p 0xa52848e18c4),(2,p 0x2108)] ?_
  decide +kernel

theorem step129143 : Forces 14 118 13 [3,1,0,0,11,6,0,9,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step81020 : Forces 14 118 12 [3,1,0,0,11,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step129139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129140⟩, step129141⟩, True.intro⟩, True.intro⟩, step129142⟩, True.intro⟩, True.intro⟩, step129143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81021 : Forces 14 118 12 [3,1,0,0,0,6,11,9,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cb524529044d24418820c2),(1,p 0x294a1a48e18c4)] ?_
  decide +kernel

theorem step81022 : Forces 14 118 12 [3,1,0,0,0,6,0,9,10,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step42399 : Forces 14 118 11 [3,1,0,0,0,6,0,9,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step81017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81018⟩, step81019⟩, step81020⟩, True.intro⟩, step81021⟩, True.intro⟩, True.intro⟩, step81022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42400 : Forces 14 118 11 [3,1,0,0,0,6,0,9,0,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22492 : Forces 14 118 10 [3,1,0,0,0,6,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42395⟩, step42396⟩, step42397⟩, True.intro⟩, step42398⟩, True.intro⟩, step42399⟩, step42400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42401 : Forces 14 118 11 [3,1,0,0,0,6,0,0,9,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step42402 : Forces 14 118 11 [3,1,10,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x366a9255324e61e68a41852082902),(1,p 0x52944d11ce61a2108)] ?_
  decide +kernel

theorem step81023 : Forces 14 118 12 [3,1,0,10,0,6,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step81024 : Forces 14 118 12 [3,1,11,10,0,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129144 : Forces 14 118 13 [3,1,0,10,11,6,0,0,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step129145 : Forces 14 118 13 [3,1,12,10,11,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step129146 : Forces 14 118 13 [3,1,0,10,11,6,12,0,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step129147 : Forces 14 118 13 [3,1,0,10,11,6,0,12,9,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step129148 : Forces 14 118 13 [3,1,0,10,11,6,0,0,9,12,8,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step81025 : Forces 14 118 12 [3,1,0,10,11,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129146⟩, step129147⟩, True.intro⟩, step129148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81026 : Forces 14 118 12 [3,1,0,10,0,6,11,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step129149 : Forces 14 118 13 [3,1,0,10,0,6,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129150 : Forces 14 118 13 [3,1,12,10,0,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172701 : Forces 14 118 15 [3,1,0,10,12,6,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172702 : Forces 14 118 15 [3,1,14,10,12,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172703 : Forces 14 118 15 [3,1,0,10,12,6,14,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172704 : Forces 14 118 15 [3,1,0,10,12,6,0,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step158722 : Forces 14 118 14 [3,1,0,10,12,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172703⟩, True.intro⟩, True.intro⟩, step172704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129151 : Forces 14 118 13 [3,1,0,10,12,6,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158722
  decide +kernel

theorem step172705 : Forces 14 118 15 [3,1,0,10,0,6,12,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172706 : Forces 14 118 15 [3,1,14,10,0,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172707 : Forces 14 118 15 [3,1,0,10,14,6,12,11,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step172708 : Forces 14 118 15 [3,1,0,10,0,6,12,11,9,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step158723 : Forces 14 118 14 [3,1,0,10,0,6,12,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172706⟩, True.intro⟩, step172707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129152 : Forces 14 118 13 [3,1,0,10,0,6,12,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158723
  decide +kernel

theorem step129153 : Forces 14 118 13 [3,1,0,10,0,6,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step81027 : Forces 14 118 12 [3,1,0,10,0,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129150⟩, True.intro⟩, step129151⟩, True.intro⟩, step129152⟩, True.intro⟩, True.intro⟩, step129153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81028 : Forces 14 118 12 [3,1,0,10,0,6,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42403 : Forces 14 118 11 [3,1,0,10,0,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81024⟩, True.intro⟩, step81025⟩, True.intro⟩, step81026⟩, step81027⟩, True.intro⟩, step81028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81029 : Forces 14 118 12 [3,1,0,0,10,6,0,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step81030 : Forces 14 118 12 [3,1,11,0,10,6,0,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step81031 : Forces 14 118 12 [3,1,0,11,10,6,0,0,9,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x294a2239ce),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step81032 : Forces 14 118 12 [3,1,0,0,10,6,11,0,9,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x14a50842048e18c4),(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step129154 : Forces 14 118 13 [3,1,0,0,10,6,0,11,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129155 : Forces 14 118 13 [3,1,12,0,10,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172709 : Forces 14 118 15 [3,1,0,12,10,6,0,11,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172710 : Forces 14 118 15 [3,1,14,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172711 : Forces 14 118 15 [3,1,0,12,10,6,14,11,9,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172712 : Forces 14 118 15 [3,1,0,12,10,6,0,11,9,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step158724 : Forces 14 118 14 [3,1,0,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172711⟩, True.intro⟩, True.intro⟩, step172712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129156 : Forces 14 118 13 [3,1,0,12,10,6,0,11,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158724
  decide +kernel

theorem step129157 : Forces 14 118 13 [3,1,0,0,10,6,12,11,9,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0xa52848e18c4),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step129158 : Forces 14 118 13 [3,1,0,0,10,6,0,11,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step81033 : Forces 14 118 12 [3,1,0,0,10,6,0,11,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129155⟩, step129156⟩, True.intro⟩, True.intro⟩, step129157⟩, True.intro⟩, True.intro⟩, step129158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81034 : Forces 14 118 12 [3,1,0,0,10,6,0,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step42404 : Forces 14 118 11 [3,1,0,0,10,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81030⟩, step81031⟩, True.intro⟩, True.intro⟩, step81032⟩, step81033⟩, True.intro⟩, step81034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81035 : Forces 14 118 12 [3,1,0,0,0,6,10,0,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step81036 : Forces 14 118 12 [3,1,11,0,0,6,10,0,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step81037 : Forces 14 118 12 [3,1,0,11,0,6,10,0,9,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d49264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step81038 : Forces 14 118 12 [3,1,0,0,11,6,10,0,9,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x14a50842048e18c4),(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step81039 : Forces 14 118 12 [3,1,0,0,0,6,10,11,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc52452903cd24418820c2),(1,p 0x52943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step81040 : Forces 14 118 12 [3,1,0,0,0,6,10,0,9,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step42405 : Forces 14 118 11 [3,1,0,0,0,6,10,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81036⟩, step81037⟩, step81038⟩, True.intro⟩, True.intro⟩, step81039⟩, True.intro⟩, step81040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81041 : Forces 14 118 12 [3,1,0,0,0,6,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step81042 : Forces 14 118 12 [3,1,11,0,0,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step129159 : Forces 14 118 13 [3,1,0,11,0,6,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129160 : Forces 14 118 13 [3,1,12,11,0,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172713 : Forces 14 118 15 [3,1,0,11,12,6,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172714 : Forces 14 118 15 [3,1,14,11,12,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184648 : Forces 14 118 17 [3,1,0,11,12,6,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184649 : Forces 14 118 17 [3,1,16,11,12,6,14,10,9,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step184650 : Forces 14 118 17 [3,1,0,11,12,6,14,10,9,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step180321 : Forces 14 118 16 [3,1,0,11,12,6,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step184648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172715 : Forces 14 118 15 [3,1,0,11,12,6,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180321
  decide +kernel

theorem step172716 : Forces 14 118 15 [3,1,0,11,12,6,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step158725 : Forces 14 118 14 [3,1,0,11,12,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172715⟩, True.intro⟩, True.intro⟩, step172716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129161 : Forces 14 118 13 [3,1,0,11,12,6,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158725
  decide +kernel

theorem step172717 : Forces 14 118 15 [3,1,0,11,0,6,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172718 : Forces 14 118 15 [3,1,14,11,0,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172719 : Forces 14 118 15 [3,1,0,11,14,6,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172720 : Forces 14 118 15 [3,1,0,11,0,6,12,10,9,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step158726 : Forces 14 118 14 [3,1,0,11,0,6,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172718⟩, True.intro⟩, step172719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129162 : Forces 14 118 13 [3,1,0,11,0,6,12,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158726
  decide +kernel

theorem step129163 : Forces 14 118 13 [3,1,0,11,0,6,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81043 : Forces 14 118 12 [3,1,0,11,0,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129160⟩, True.intro⟩, step129161⟩, True.intro⟩, step129162⟩, True.intro⟩, True.intro⟩, step129163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129164 : Forces 14 118 13 [3,1,0,0,11,6,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129165 : Forces 14 118 13 [3,1,12,0,11,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172721 : Forces 14 118 15 [3,1,0,12,11,6,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172722 : Forces 14 118 15 [3,1,14,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184651 : Forces 14 118 17 [3,1,0,12,11,6,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184652 : Forces 14 118 17 [3,1,16,12,11,6,14,10,9,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step184653 : Forces 14 118 17 [3,1,0,12,11,6,14,10,9,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step180322 : Forces 14 118 16 [3,1,0,12,11,6,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step184651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172723 : Forces 14 118 15 [3,1,0,12,11,6,14,10,9,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180322
  decide +kernel

theorem step172724 : Forces 14 118 15 [3,1,0,12,11,6,0,10,9,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step158727 : Forces 14 118 14 [3,1,0,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step172721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172723⟩, True.intro⟩, True.intro⟩, step172724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129166 : Forces 14 118 13 [3,1,0,12,11,6,0,10,9,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step158727
  decide +kernel

theorem step129167 : Forces 14 118 13 [3,1,0,0,11,6,12,10,9,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b314914a40d24418820c2),(2,p 0xa52848e18c4),(2,p 0x2108)] ?_
  decide +kernel

theorem step129168 : Forces 14 118 13 [3,1,0,0,11,6,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step81044 : Forces 14 118 12 [3,1,0,0,11,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step129164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129165⟩, step129166⟩, True.intro⟩, True.intro⟩, step129167⟩, True.intro⟩, True.intro⟩, step129168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81045 : Forces 14 118 12 [3,1,0,0,0,6,11,10,9,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc52452903cd24418820c2),(1,p 0x52943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step81046 : Forces 14 118 12 [3,1,0,0,0,6,0,10,9,11,8,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step42406 : Forces 14 118 11 [3,1,0,0,0,6,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step81041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81042⟩, step81043⟩, step81044⟩, True.intro⟩, step81045⟩, True.intro⟩, True.intro⟩, step81046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42407 : Forces 14 118 11 [3,1,0,0,0,6,0,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22493 : Forces 14 118 10 [3,1,0,0,0,6,0,0,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42402⟩, step42403⟩, step42404⟩, True.intro⟩, step42405⟩, step42406⟩, True.intro⟩, step42407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22494 : Forces 14 118 10 [3,1,0,0,0,6,0,0,0,9,8,5,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12139 : Forces 14 118 9 [3,1,0,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step22487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22488⟩, step22489⟩, step22490⟩, True.intro⟩, step22491⟩, step22492⟩, step22493⟩, step22494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12140 : Forces 14 118 9 [3,1,0,0,0,0,6,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f34518828c2),(2,p 0x36daaa9283913cd24418820c2),(2,p 0x36aa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step12141 : Forces 14 118 9 [3,1,8,0,0,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1b6d754a41c89e58a41852082102),(2,p 0x1b5d54c841c79e58841842082102),(2,p 0x1755344841c7962108),(1,p 0x5d54c84207962108),(1,p 0x1755321081a294a),(1,p 0x5d54c8420294a),(1,p 0x5494a4294a)] ?_
  decide +kernel

end Pure14L118
