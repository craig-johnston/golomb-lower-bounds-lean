import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27125 : Forces 14 118 11 [1,3,0,5,0,0,9,0,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step27126 : Forces 14 118 11 [1,3,10,5,0,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step27127 : Forces 14 118 11 [1,3,0,5,10,0,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step50128 : Forces 14 118 12 [1,3,0,5,0,10,9,0,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250622394834518828c2),(2,p 0x36aaa4a0e21061e314824418820c2),(2,p 0x5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step50129 : Forces 14 118 12 [1,3,11,5,0,10,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step50130 : Forces 14 118 12 [1,3,0,5,11,10,9,0,0,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x6d74c941c420c2c518828c2),(3333,p 0xaa64210),(1112,p 0x264210)] ?_
  decide +kernel

theorem step88555 : Forces 14 118 13 [1,3,0,5,0,10,9,11,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88556 : Forces 14 118 13 [1,3,12,5,0,10,9,11,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88557 : Forces 14 118 13 [1,3,0,5,12,10,9,11,0,0,7,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5c94a04a4e2c418820c2),(1428,p 0x2a4a52),(1429,p 0x4a52)] ?_
  decide +kernel

theorem step160916 : Forces 14 118 15 [1,3,0,5,0,10,9,11,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160917 : Forces 14 118 15 [1,3,14,5,0,10,9,11,12,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step160918 : Forces 14 118 15 [1,3,0,5,14,10,9,11,12,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step160919 : Forces 14 118 15 [1,3,0,5,0,10,9,11,12,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133764 : Forces 14 118 14 [1,3,0,5,0,10,9,11,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160917⟩, True.intro⟩, step160918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88558 : Forces 14 118 13 [1,3,0,5,0,10,9,11,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133764
  decide +kernel

theorem step88559 : Forces 14 118 13 [1,3,0,5,0,10,9,11,0,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step50131 : Forces 14 118 12 [1,3,0,5,0,10,9,11,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88556⟩, True.intro⟩, step88557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88558⟩, step88559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88560 : Forces 14 118 13 [1,3,0,5,0,10,9,0,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88561 : Forces 14 118 13 [1,3,12,5,0,10,9,0,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88562 : Forces 14 118 13 [1,3,0,5,12,10,9,0,11,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step160920 : Forces 14 118 15 [1,3,0,5,0,10,9,12,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160921 : Forces 14 118 15 [1,3,14,5,0,10,9,12,11,0,7,6,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step160922 : Forces 14 118 15 [1,3,0,5,14,10,9,12,11,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step160923 : Forces 14 118 15 [1,3,0,5,0,10,9,12,11,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133765 : Forces 14 118 14 [1,3,0,5,0,10,9,12,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160921⟩, True.intro⟩, step160922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88563 : Forces 14 118 13 [1,3,0,5,0,10,9,12,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133765
  decide +kernel

theorem step88564 : Forces 14 118 13 [1,3,0,5,0,10,9,0,11,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step50132 : Forces 14 118 12 [1,3,0,5,0,10,9,0,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step88560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88561⟩, True.intro⟩, step88562⟩, True.intro⟩, True.intro⟩, step88563⟩, True.intro⟩, step88564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50133 : Forces 14 118 12 [1,3,0,5,0,10,9,0,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step27128 : Forces 14 118 11 [1,3,0,5,0,10,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step50128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50129⟩, True.intro⟩, step50130⟩, True.intro⟩, True.intro⟩, step50131⟩, step50132⟩, step50133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50134 : Forces 14 118 12 [1,3,0,5,0,0,9,10,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step50135 : Forces 14 118 12 [1,3,11,5,0,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step88565 : Forces 14 118 13 [1,3,0,5,11,0,9,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step88566 : Forces 14 118 13 [1,3,12,5,11,0,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160924 : Forces 14 118 15 [1,3,0,5,11,12,9,10,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160925 : Forces 14 118 15 [1,3,14,5,11,12,9,10,0,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step184926 : Forces 14 118 18 [1,3,0,5,11,12,9,10,14,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184927 : Forces 14 118 18 [1,3,17,5,11,12,9,10,14,0,7,6,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step184928 : Forces 14 118 18 [1,3,0,5,11,12,9,10,14,17,7,6,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step180797 : Forces 14 118 17 [1,3,0,5,11,12,9,10,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step184926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173766 : Forces 14 118 16 [1,3,0,5,11,12,9,10,14,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180797
  decide +kernel

theorem step160926 : Forces 14 118 15 [1,3,0,5,11,12,9,10,14,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173766
  decide +kernel

theorem step160927 : Forces 14 118 15 [1,3,0,5,11,12,9,10,0,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step133766 : Forces 14 118 14 [1,3,0,5,11,12,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160926⟩, step160927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88567 : Forces 14 118 13 [1,3,0,5,11,12,9,10,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133766
  decide +kernel

theorem step160928 : Forces 14 118 15 [1,3,0,5,11,0,9,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160929 : Forces 14 118 15 [1,3,14,5,11,0,9,10,12,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step184929 : Forces 14 118 18 [1,3,0,5,11,14,9,10,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184930 : Forces 14 118 18 [1,3,17,5,11,14,9,10,12,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step184931 : Forces 14 118 18 [1,3,0,5,11,14,9,10,12,17,7,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180798 : Forces 14 118 17 [1,3,0,5,11,14,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step184929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173767 : Forces 14 118 16 [1,3,0,5,11,14,9,10,12,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180798
  decide +kernel

theorem step160930 : Forces 14 118 15 [1,3,0,5,11,14,9,10,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173767
  decide +kernel

theorem step160931 : Forces 14 118 15 [1,3,0,5,11,0,9,10,12,14,7,6,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step133767 : Forces 14 118 14 [1,3,0,5,11,0,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160929⟩, True.intro⟩, True.intro⟩, step160930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88568 : Forces 14 118 13 [1,3,0,5,11,0,9,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133767
  decide +kernel

theorem step88569 : Forces 14 118 13 [1,3,0,5,11,0,9,10,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50136 : Forces 14 118 12 [1,3,0,5,11,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88566⟩, True.intro⟩, True.intro⟩, step88567⟩, True.intro⟩, True.intro⟩, step88568⟩, step88569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88570 : Forces 14 118 13 [1,3,0,5,0,11,9,10,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88571 : Forces 14 118 13 [1,3,12,5,0,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160932 : Forces 14 118 15 [1,3,0,5,12,11,9,10,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160933 : Forces 14 118 15 [1,3,14,5,12,11,9,10,0,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step180799 : Forces 14 118 17 [1,3,0,5,12,11,9,10,14,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180800 : Forces 14 118 17 [1,3,16,5,12,11,9,10,14,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step180801 : Forces 14 118 17 [1,3,0,5,12,11,9,10,14,16,7,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step173768 : Forces 14 118 16 [1,3,0,5,12,11,9,10,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step180799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160934 : Forces 14 118 15 [1,3,0,5,12,11,9,10,14,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173768
  decide +kernel

theorem step160935 : Forces 14 118 15 [1,3,0,5,12,11,9,10,0,14,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x5494a04a4e24418820c2),(3333,p 0x4a52)] ?_
  decide +kernel

theorem step133768 : Forces 14 118 14 [1,3,0,5,12,11,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160934⟩, step160935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88572 : Forces 14 118 13 [1,3,0,5,12,11,9,10,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133768
  decide +kernel

theorem step160936 : Forces 14 118 15 [1,3,0,5,0,11,9,10,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160937 : Forces 14 118 15 [1,3,14,5,0,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160938 : Forces 14 118 15 [1,3,0,5,14,11,9,10,12,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step160939 : Forces 14 118 15 [1,3,0,5,0,11,9,10,12,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133769 : Forces 14 118 14 [1,3,0,5,0,11,9,10,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160937⟩, True.intro⟩, step160938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88573 : Forces 14 118 13 [1,3,0,5,0,11,9,10,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133769
  decide +kernel

theorem step88574 : Forces 14 118 13 [1,3,0,5,0,11,9,10,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50137 : Forces 14 118 12 [1,3,0,5,0,11,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88571⟩, True.intro⟩, step88572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88573⟩, step88574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88575 : Forces 14 118 13 [1,3,0,5,0,0,9,10,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88576 : Forces 14 118 13 [1,3,12,5,0,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160940 : Forces 14 118 15 [1,3,0,5,12,0,9,10,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160941 : Forces 14 118 15 [1,3,14,5,12,0,9,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step180802 : Forces 14 118 17 [1,3,0,5,12,14,9,10,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180803 : Forces 14 118 17 [1,3,16,5,12,14,9,10,11,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180804 : Forces 14 118 17 [1,3,0,5,12,14,9,10,11,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173769 : Forces 14 118 16 [1,3,0,5,12,14,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step180802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160942 : Forces 14 118 15 [1,3,0,5,12,14,9,10,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173769
  decide +kernel

theorem step160943 : Forces 14 118 15 [1,3,0,5,12,0,9,10,11,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step133770 : Forces 14 118 14 [1,3,0,5,12,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160941⟩, True.intro⟩, True.intro⟩, step160942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88577 : Forces 14 118 13 [1,3,0,5,12,0,9,10,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133770
  decide +kernel

theorem step88578 : Forces 14 118 13 [1,3,0,5,0,12,9,10,11,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88579 : Forces 14 118 13 [1,3,0,5,0,0,9,10,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50138 : Forces 14 118 12 [1,3,0,5,0,0,9,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step88575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88576⟩, True.intro⟩, step88577⟩, step88578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50139 : Forces 14 118 12 [1,3,0,5,0,0,9,10,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step27129 : Forces 14 118 11 [1,3,0,5,0,0,9,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step50134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50135⟩, True.intro⟩, step50136⟩, step50137⟩, True.intro⟩, True.intro⟩, step50138⟩, step50139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50140 : Forces 14 118 12 [1,3,0,5,0,0,9,0,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step50141 : Forces 14 118 12 [1,3,11,5,0,0,9,0,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step50142 : Forces 14 118 12 [1,3,0,5,11,0,9,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step88580 : Forces 14 118 13 [1,3,0,5,0,11,9,0,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step88581 : Forces 14 118 13 [1,3,12,5,0,11,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88582 : Forces 14 118 13 [1,3,0,5,12,11,9,0,10,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step160944 : Forces 14 118 15 [1,3,0,5,0,11,9,12,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160945 : Forces 14 118 15 [1,3,14,5,0,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step180805 : Forces 14 118 17 [1,3,0,5,14,11,9,12,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180806 : Forces 14 118 17 [1,3,16,5,14,11,9,12,10,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step180807 : Forces 14 118 17 [1,3,0,5,14,11,9,12,10,16,7,6,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step173770 : Forces 14 118 16 [1,3,0,5,14,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step180805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160946 : Forces 14 118 15 [1,3,0,5,14,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173770
  decide +kernel

theorem step160947 : Forces 14 118 15 [1,3,0,5,0,11,9,12,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133771 : Forces 14 118 14 [1,3,0,5,0,11,9,12,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160945⟩, True.intro⟩, step160946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88583 : Forces 14 118 13 [1,3,0,5,0,11,9,12,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133771
  decide +kernel

theorem step88584 : Forces 14 118 13 [1,3,0,5,0,11,9,0,10,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step50143 : Forces 14 118 12 [1,3,0,5,0,11,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88581⟩, True.intro⟩, step88582⟩, True.intro⟩, True.intro⟩, step88583⟩, True.intro⟩, step88584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88585 : Forces 14 118 13 [1,3,0,5,0,0,9,11,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88586 : Forces 14 118 13 [1,3,12,5,0,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160948 : Forces 14 118 15 [1,3,0,5,12,0,9,11,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160949 : Forces 14 118 15 [1,3,14,5,12,0,9,11,10,0,7,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step180808 : Forces 14 118 17 [1,3,0,5,12,14,9,11,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180809 : Forces 14 118 17 [1,3,16,5,12,14,9,11,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180810 : Forces 14 118 17 [1,3,0,5,12,14,9,11,10,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173771 : Forces 14 118 16 [1,3,0,5,12,14,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step180808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160950 : Forces 14 118 15 [1,3,0,5,12,14,9,11,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173771
  decide +kernel

theorem step160951 : Forces 14 118 15 [1,3,0,5,12,0,9,11,10,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step133772 : Forces 14 118 14 [1,3,0,5,12,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160949⟩, True.intro⟩, True.intro⟩, step160950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88587 : Forces 14 118 13 [1,3,0,5,12,0,9,11,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133772
  decide +kernel

theorem step88588 : Forces 14 118 13 [1,3,0,5,0,12,9,11,10,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88589 : Forces 14 118 13 [1,3,0,5,0,0,9,11,10,12,7,6,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step50144 : Forces 14 118 12 [1,3,0,5,0,0,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88586⟩, True.intro⟩, step88587⟩, step88588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50145 : Forces 14 118 12 [1,3,0,5,0,0,9,0,10,11,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x5ca41c9a2394834518828c2),(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step27130 : Forces 14 118 11 [1,3,0,5,0,0,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step50140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50141⟩, True.intro⟩, step50142⟩, step50143⟩, True.intro⟩, step50144⟩, True.intro⟩, step50145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27131 : Forces 14 118 11 [1,3,0,5,0,0,9,0,0,10,7,6,2] [] Required := by
  refine priced 10002 [(357,p 0x1b5ca41c8a239482c518828c2),(357,p 0x1754941c89e39482c418820c2),(357,p 0x1754941c89e394824418820c2),(358,p 0x1754941c89e314824418820c2)] ?_
  decide +kernel

theorem step14118 : Forces 14 118 10 [1,3,0,5,0,0,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27126⟩, True.intro⟩, step27127⟩, step27128⟩, True.intro⟩, step27129⟩, step27130⟩, step27131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27132 : Forces 14 118 11 [1,3,0,5,0,0,0,9,0,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step27133 : Forces 14 118 11 [1,3,10,5,0,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step27134 : Forces 14 118 11 [1,3,0,5,10,0,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step50146 : Forces 14 118 12 [1,3,0,5,0,10,0,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step50147 : Forces 14 118 12 [1,3,11,5,0,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step88590 : Forces 14 118 13 [1,3,0,5,11,10,0,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step88591 : Forces 14 118 13 [1,3,12,5,11,10,0,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step88592 : Forces 14 118 13 [1,3,0,5,11,10,12,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step88593 : Forces 14 118 13 [1,3,0,5,11,10,0,9,12,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step88594 : Forces 14 118 13 [1,3,0,5,11,10,0,9,0,12,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1525282239cc24418820c2),(5000,p 0x94a439ce)] ?_
  decide +kernel

theorem step50148 : Forces 14 118 12 [1,3,0,5,11,10,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88592⟩, True.intro⟩, step88593⟩, step88594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88595 : Forces 14 118 13 [1,3,0,5,0,10,11,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88596 : Forces 14 118 13 [1,3,12,5,0,10,11,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160952 : Forces 14 118 15 [1,3,0,5,12,10,11,9,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160953 : Forces 14 118 15 [1,3,14,5,12,10,11,9,0,0,7,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step180811 : Forces 14 118 17 [1,3,0,5,12,10,11,9,14,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180812 : Forces 14 118 17 [1,3,16,5,12,10,11,9,14,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step180813 : Forces 14 118 17 [1,3,0,5,12,10,11,9,14,16,7,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step173772 : Forces 14 118 16 [1,3,0,5,12,10,11,9,14,0,7,6,2] [] Required := by
  refine splitGap ?_ step180811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160954 : Forces 14 118 15 [1,3,0,5,12,10,11,9,14,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173772
  decide +kernel

theorem step160955 : Forces 14 118 15 [1,3,0,5,12,10,11,9,0,14,7,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step133773 : Forces 14 118 14 [1,3,0,5,12,10,11,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160954⟩, step160955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88597 : Forces 14 118 13 [1,3,0,5,12,10,11,9,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133773
  decide +kernel

theorem step88598 : Forces 14 118 13 [1,3,0,5,0,10,11,9,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88599 : Forces 14 118 13 [1,3,0,5,0,10,11,9,0,12,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step50149 : Forces 14 118 12 [1,3,0,5,0,10,11,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88596⟩, True.intro⟩, step88597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88598⟩, step88599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88600 : Forces 14 118 13 [1,3,0,5,0,10,0,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88601 : Forces 14 118 13 [1,3,12,5,0,10,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160956 : Forces 14 118 15 [1,3,0,5,12,10,0,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160957 : Forces 14 118 15 [1,3,14,5,12,10,0,9,11,0,7,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step180814 : Forces 14 118 17 [1,3,0,5,12,10,14,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180815 : Forces 14 118 17 [1,3,16,5,12,10,14,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180816 : Forces 14 118 17 [1,3,0,5,12,10,14,9,11,16,7,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step173773 : Forces 14 118 16 [1,3,0,5,12,10,14,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step180814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160958 : Forces 14 118 15 [1,3,0,5,12,10,14,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173773
  decide +kernel

theorem step160959 : Forces 14 118 15 [1,3,0,5,12,10,0,9,11,14,7,6,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step133774 : Forces 14 118 14 [1,3,0,5,12,10,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160958⟩, True.intro⟩, True.intro⟩, step160959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88602 : Forces 14 118 13 [1,3,0,5,12,10,0,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133774
  decide +kernel

theorem step160960 : Forces 14 118 15 [1,3,0,5,0,10,12,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160961 : Forces 14 118 15 [1,3,14,5,0,10,12,9,11,0,7,6,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step180817 : Forces 14 118 17 [1,3,0,5,14,10,12,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180818 : Forces 14 118 17 [1,3,16,5,14,10,12,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180819 : Forces 14 118 17 [1,3,0,5,14,10,12,9,11,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step173774 : Forces 14 118 16 [1,3,0,5,14,10,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step180817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160962 : Forces 14 118 15 [1,3,0,5,14,10,12,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173774
  decide +kernel

theorem step160963 : Forces 14 118 15 [1,3,0,5,0,10,12,9,11,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133775 : Forces 14 118 14 [1,3,0,5,0,10,12,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160961⟩, True.intro⟩, step160962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88603 : Forces 14 118 13 [1,3,0,5,0,10,12,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133775
  decide +kernel

theorem step88604 : Forces 14 118 13 [1,3,0,5,0,10,0,9,11,12,7,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step50150 : Forces 14 118 12 [1,3,0,5,0,10,0,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step88600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88601⟩, True.intro⟩, step88602⟩, True.intro⟩, step88603⟩, True.intro⟩, True.intro⟩, step88604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50151 : Forces 14 118 12 [1,3,0,5,0,10,0,9,0,11,7,6,2] [] Required := by
  refine priced 10002 [(833,p 0xb94941320e61e314824418820c2),(834,p 0xa9294111ce61a314824418820c2),(2500,p 0x12948739c294a)] ?_
  decide +kernel

theorem step27135 : Forces 14 118 11 [1,3,0,5,0,10,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step50146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50147⟩, True.intro⟩, step50148⟩, True.intro⟩, step50149⟩, True.intro⟩, step50150⟩, step50151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50152 : Forces 14 118 12 [1,3,0,5,0,0,10,9,0,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step50153 : Forces 14 118 12 [1,3,11,5,0,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step88605 : Forces 14 118 13 [1,3,0,5,11,0,10,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step88606 : Forces 14 118 13 [1,3,12,5,11,0,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160964 : Forces 14 118 15 [1,3,0,5,11,12,10,9,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160965 : Forces 14 118 15 [1,3,14,5,11,12,10,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step160966 : Forces 14 118 15 [1,3,0,5,11,12,10,9,14,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step160967 : Forces 14 118 15 [1,3,0,5,11,12,10,9,0,14,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x5494a04a4e24418820c2),(3333,p 0x4a52)] ?_
  decide +kernel

theorem step133776 : Forces 14 118 14 [1,3,0,5,11,12,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160966⟩, step160967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88607 : Forces 14 118 13 [1,3,0,5,11,12,10,9,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133776
  decide +kernel

theorem step160968 : Forces 14 118 15 [1,3,0,5,11,0,10,9,12,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160969 : Forces 14 118 15 [1,3,14,5,11,0,10,9,12,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step184932 : Forces 14 118 18 [1,3,0,5,11,14,10,9,12,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184933 : Forces 14 118 18 [1,3,17,5,11,14,10,9,12,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step184934 : Forces 14 118 18 [1,3,0,5,11,14,10,9,12,17,7,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180820 : Forces 14 118 17 [1,3,0,5,11,14,10,9,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step184932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173775 : Forces 14 118 16 [1,3,0,5,11,14,10,9,12,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180820
  decide +kernel

theorem step160970 : Forces 14 118 15 [1,3,0,5,11,14,10,9,12,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173775
  decide +kernel

theorem step160971 : Forces 14 118 15 [1,3,0,5,11,0,10,9,12,14,7,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step133777 : Forces 14 118 14 [1,3,0,5,11,0,10,9,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step160968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160969⟩, True.intro⟩, True.intro⟩, step160970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88608 : Forces 14 118 13 [1,3,0,5,11,0,10,9,12,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133777
  decide +kernel

theorem step88609 : Forces 14 118 13 [1,3,0,5,11,0,10,9,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50154 : Forces 14 118 12 [1,3,0,5,11,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88606⟩, True.intro⟩, True.intro⟩, step88607⟩, True.intro⟩, True.intro⟩, step88608⟩, step88609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88610 : Forces 14 118 13 [1,3,0,5,0,11,10,9,0,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step88611 : Forces 14 118 13 [1,3,12,5,0,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160972 : Forces 14 118 15 [1,3,0,5,12,11,10,9,0,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160973 : Forces 14 118 15 [1,3,14,5,12,11,10,9,0,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step160974 : Forces 14 118 15 [1,3,0,5,12,11,10,9,14,0,7,6,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step160975 : Forces 14 118 15 [1,3,0,5,12,11,10,9,0,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step133778 : Forces 14 118 14 [1,3,0,5,12,11,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step160972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160974⟩, step160975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88612 : Forces 14 118 13 [1,3,0,5,12,11,10,9,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133778
  decide +kernel

theorem step88613 : Forces 14 118 13 [1,3,0,5,0,11,10,9,12,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step88614 : Forces 14 118 13 [1,3,0,5,0,11,10,9,0,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50155 : Forces 14 118 12 [1,3,0,5,0,11,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step88610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88611⟩, True.intro⟩, step88612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88613⟩, step88614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88615 : Forces 14 118 13 [1,3,0,5,0,0,10,9,11,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88616 : Forces 14 118 13 [1,3,12,5,0,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160976 : Forces 14 118 15 [1,3,0,5,12,0,10,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160977 : Forces 14 118 15 [1,3,14,5,12,0,10,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step180821 : Forces 14 118 17 [1,3,0,5,12,14,10,9,11,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180822 : Forces 14 118 17 [1,3,16,5,12,14,10,9,11,0,7,6,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180823 : Forces 14 118 17 [1,3,0,5,12,14,10,9,11,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173776 : Forces 14 118 16 [1,3,0,5,12,14,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step180821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160978 : Forces 14 118 15 [1,3,0,5,12,14,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173776
  decide +kernel

theorem step160979 : Forces 14 118 15 [1,3,0,5,12,0,10,9,11,14,7,6,2] [] Required := by
  refine priced 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step133779 : Forces 14 118 14 [1,3,0,5,12,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160977⟩, True.intro⟩, True.intro⟩, step160978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88617 : Forces 14 118 13 [1,3,0,5,12,0,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133779
  decide +kernel

theorem step160980 : Forces 14 118 15 [1,3,0,5,0,12,10,9,11,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160981 : Forces 14 118 15 [1,3,14,5,0,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step160982 : Forces 14 118 15 [1,3,0,5,14,12,10,9,11,0,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step160983 : Forces 14 118 15 [1,3,0,5,0,12,10,9,11,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133780 : Forces 14 118 14 [1,3,0,5,0,12,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step160980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160981⟩, True.intro⟩, step160982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88618 : Forces 14 118 13 [1,3,0,5,0,12,10,9,11,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133780
  decide +kernel

theorem step88619 : Forces 14 118 13 [1,3,0,5,0,0,10,9,11,12,7,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step50156 : Forces 14 118 12 [1,3,0,5,0,0,10,9,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step88615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88616⟩, True.intro⟩, step88617⟩, step88618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50157 : Forces 14 118 12 [1,3,0,5,0,0,10,9,0,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step27136 : Forces 14 118 11 [1,3,0,5,0,0,10,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step50152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50153⟩, True.intro⟩, step50154⟩, step50155⟩, True.intro⟩, True.intro⟩, step50156⟩, step50157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50158 : Forces 14 118 12 [1,3,0,5,0,0,0,9,10,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step50159 : Forces 14 118 12 [1,3,11,5,0,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step88620 : Forces 14 118 13 [1,3,0,5,11,0,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step88621 : Forces 14 118 13 [1,3,12,5,11,0,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160984 : Forces 14 118 15 [1,3,0,5,11,12,0,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160985 : Forces 14 118 15 [1,3,14,5,11,12,0,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160986 : Forces 14 118 15 [1,3,0,5,11,12,14,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step160987 : Forces 14 118 15 [1,3,0,5,11,12,0,9,10,14,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] ?_
  decide +kernel

theorem step133781 : Forces 14 118 14 [1,3,0,5,11,12,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160986⟩, True.intro⟩, True.intro⟩, step160987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88622 : Forces 14 118 13 [1,3,0,5,11,12,0,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133781
  decide +kernel

theorem step160988 : Forces 14 118 15 [1,3,0,5,11,0,12,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160989 : Forces 14 118 15 [1,3,14,5,11,0,12,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step184935 : Forces 14 118 18 [1,3,0,5,11,14,12,9,10,0,7,6,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184936 : Forces 14 118 18 [1,3,17,5,11,14,12,9,10,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step184937 : Forces 14 118 18 [1,3,0,5,11,14,12,9,10,17,7,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step180824 : Forces 14 118 17 [1,3,0,5,11,14,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step184935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173777 : Forces 14 118 16 [1,3,0,5,11,14,12,9,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step180824
  decide +kernel

theorem step160990 : Forces 14 118 15 [1,3,0,5,11,14,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173777
  decide +kernel

theorem step160991 : Forces 14 118 15 [1,3,0,5,11,0,12,9,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133782 : Forces 14 118 14 [1,3,0,5,11,0,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160989⟩, True.intro⟩, True.intro⟩, step160990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88623 : Forces 14 118 13 [1,3,0,5,11,0,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133782
  decide +kernel

theorem step88624 : Forces 14 118 13 [1,3,0,5,11,0,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50160 : Forces 14 118 12 [1,3,0,5,11,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88621⟩, True.intro⟩, True.intro⟩, step88622⟩, step88623⟩, True.intro⟩, True.intro⟩, step88624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88625 : Forces 14 118 13 [1,3,0,5,0,11,0,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step88626 : Forces 14 118 13 [1,3,12,5,0,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160992 : Forces 14 118 15 [1,3,0,5,12,11,0,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160993 : Forces 14 118 15 [1,3,14,5,12,11,0,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160994 : Forces 14 118 15 [1,3,0,5,12,11,14,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step160995 : Forces 14 118 15 [1,3,0,5,12,11,0,9,10,14,7,6,2] [] Required := by
  refine priced 10000 [(175,p 0xa92730839441c834518828c2),(351,p 0xa92730839439c834518828c2),(176,p 0x992730739439c82c518828c2),(351,p 0x4c839839ca24418820c2),(175,p 0x2641cc24418820c2),(176,p 0x39ce)] ?_
  decide +kernel

theorem step133783 : Forces 14 118 14 [1,3,0,5,12,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160994⟩, True.intro⟩, True.intro⟩, step160995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88627 : Forces 14 118 13 [1,3,0,5,12,11,0,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133783
  decide +kernel

theorem step160996 : Forces 14 118 15 [1,3,0,5,0,11,12,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160997 : Forces 14 118 15 [1,3,14,5,0,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160998 : Forces 14 118 15 [1,3,0,5,14,11,12,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step160999 : Forces 14 118 15 [1,3,0,5,0,11,12,9,10,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step133784 : Forces 14 118 14 [1,3,0,5,0,11,12,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step160996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160997⟩, True.intro⟩, step160998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88628 : Forces 14 118 13 [1,3,0,5,0,11,12,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133784
  decide +kernel

theorem step88629 : Forces 14 118 13 [1,3,0,5,0,11,0,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50161 : Forces 14 118 12 [1,3,0,5,0,11,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88626⟩, True.intro⟩, step88627⟩, True.intro⟩, step88628⟩, True.intro⟩, True.intro⟩, step88629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88630 : Forces 14 118 13 [1,3,0,5,0,0,11,9,10,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step88631 : Forces 14 118 13 [1,3,12,5,0,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161000 : Forces 14 118 15 [1,3,0,5,12,0,11,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161001 : Forces 14 118 15 [1,3,14,5,12,0,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step180825 : Forces 14 118 17 [1,3,0,5,12,14,11,9,10,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180826 : Forces 14 118 17 [1,3,16,5,12,14,11,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step180827 : Forces 14 118 17 [1,3,0,5,12,14,11,9,10,16,7,6,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173778 : Forces 14 118 16 [1,3,0,5,12,14,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step180825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161002 : Forces 14 118 15 [1,3,0,5,12,14,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step173778
  decide +kernel

theorem step161003 : Forces 14 118 15 [1,3,0,5,12,0,11,9,10,14,7,6,2] [] Required := by
  refine priced 4998 [(128,p 0x4c831439882c518828c2),(641,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step133785 : Forces 14 118 14 [1,3,0,5,12,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161001⟩, True.intro⟩, True.intro⟩, step161002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88632 : Forces 14 118 13 [1,3,0,5,12,0,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133785
  decide +kernel

theorem step161004 : Forces 14 118 15 [1,3,0,5,0,12,11,9,10,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step161005 : Forces 14 118 15 [1,3,14,5,0,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step161006 : Forces 14 118 15 [1,3,0,5,14,12,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161007 : Forces 14 118 15 [1,3,0,5,0,12,11,9,10,14,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step133786 : Forces 14 118 14 [1,3,0,5,0,12,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step161004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161005⟩, True.intro⟩, step161006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88633 : Forces 14 118 13 [1,3,0,5,0,12,11,9,10,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step133786
  decide +kernel

theorem step88634 : Forces 14 118 13 [1,3,0,5,0,0,11,9,10,12,7,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step50162 : Forces 14 118 12 [1,3,0,5,0,0,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step88630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88631⟩, True.intro⟩, step88632⟩, step88633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50163 : Forces 14 118 12 [1,3,0,5,0,0,0,9,10,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step27137 : Forces 14 118 11 [1,3,0,5,0,0,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step50158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50159⟩, True.intro⟩, step50160⟩, step50161⟩, step50162⟩, True.intro⟩, True.intro⟩, step50163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27138 : Forces 14 118 11 [1,3,0,5,0,0,0,9,0,10,7,6,2] [] Required := by
  refine priced 9997 [(333,p 0x1b31282a9a241482c518828c2),(1000,p 0x1729282689e31482c418820c2),(334,p 0x79a294a)] ?_
  decide +kernel

theorem step14119 : Forces 14 118 10 [1,3,0,5,0,0,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step27132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27133⟩, True.intro⟩, step27134⟩, step27135⟩, step27136⟩, True.intro⟩, step27137⟩, step27138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
