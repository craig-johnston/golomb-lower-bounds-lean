import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26929 : Forces 14 118 11 [1,3,0,5,0,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26930 : Forces 14 118 11 [1,3,10,5,0,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step26931 : Forces 14 118 11 [1,3,0,5,10,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step26932 : Forces 14 118 11 [1,3,0,5,0,10,8,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x36ba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step49642 : Forces 14 118 12 [1,3,0,5,0,0,8,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49643 : Forces 14 118 12 [1,3,11,5,0,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step87730 : Forces 14 118 13 [1,3,0,5,11,0,8,10,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step87731 : Forces 14 118 13 [1,3,12,5,11,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87732 : Forces 14 118 13 [1,3,0,5,11,12,8,10,0,0,6,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5c94a04a4e2c418820c2),(1428,p 0x2a4a52),(1429,p 0x4a52)] ?_
  decide +kernel

theorem step160726 : Forces 14 118 15 [1,3,0,5,11,0,8,10,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160727 : Forces 14 118 15 [1,3,14,5,11,0,8,10,12,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160728 : Forces 14 118 15 [1,3,0,5,11,14,8,10,12,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step160729 : Forces 14 118 15 [1,3,0,5,11,0,8,10,12,14,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step133324 : Forces 14 118 14 [1,3,0,5,11,0,8,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160727⟩, True.intro⟩, True.intro⟩, step160728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87733 : Forces 14 118 13 [1,3,0,5,11,0,8,10,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133324
  decide +kernel

theorem step87734 : Forces 14 118 13 [1,3,0,5,11,0,8,10,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49644 : Forces 14 118 12 [1,3,0,5,11,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87731⟩, True.intro⟩, True.intro⟩, step87732⟩, True.intro⟩, True.intro⟩, step87733⟩, step87734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87735 : Forces 14 118 13 [1,3,0,5,0,11,8,10,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87736 : Forces 14 118 13 [1,3,12,5,0,11,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87737 : Forces 14 118 13 [1,3,0,5,12,11,8,10,0,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5c94a04a4e24418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step160730 : Forces 14 118 15 [1,3,0,5,0,11,8,10,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160731 : Forces 14 118 15 [1,3,14,5,0,11,8,10,12,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160732 : Forces 14 118 15 [1,3,0,5,14,11,8,10,12,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160733 : Forces 14 118 15 [1,3,0,5,0,11,8,10,12,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133325 : Forces 14 118 14 [1,3,0,5,0,11,8,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160731⟩, True.intro⟩, step160732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87738 : Forces 14 118 13 [1,3,0,5,0,11,8,10,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133325
  decide +kernel

theorem step87739 : Forces 14 118 13 [1,3,0,5,0,11,8,10,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49645 : Forces 14 118 12 [1,3,0,5,0,11,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87736⟩, True.intro⟩, step87737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87738⟩, step87739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87740 : Forces 14 118 13 [1,3,0,5,0,0,8,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87741 : Forces 14 118 13 [1,3,12,5,0,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160734 : Forces 14 118 15 [1,3,0,5,12,0,8,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160735 : Forces 14 118 15 [1,3,14,5,12,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step180755 : Forces 14 118 17 [1,3,0,5,12,14,8,10,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180756 : Forces 14 118 17 [1,3,16,5,12,14,8,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180757 : Forces 14 118 17 [1,3,0,5,12,14,8,10,11,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173750 : Forces 14 118 16 [1,3,0,5,12,14,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step180755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160736 : Forces 14 118 15 [1,3,0,5,12,14,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173750
  decide +kernel

theorem step160737 : Forces 14 118 15 [1,3,0,5,12,0,8,10,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133326 : Forces 14 118 14 [1,3,0,5,12,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160735⟩, True.intro⟩, True.intro⟩, step160736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87742 : Forces 14 118 13 [1,3,0,5,12,0,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133326
  decide +kernel

theorem step160738 : Forces 14 118 15 [1,3,0,5,0,12,8,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160739 : Forces 14 118 15 [1,3,14,5,0,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step180758 : Forces 14 118 17 [1,3,0,5,14,12,8,10,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180759 : Forces 14 118 17 [1,3,16,5,14,12,8,10,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180760 : Forces 14 118 17 [1,3,0,5,14,12,8,10,11,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173751 : Forces 14 118 16 [1,3,0,5,14,12,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step180758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160740 : Forces 14 118 15 [1,3,0,5,14,12,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173751
  decide +kernel

theorem step160741 : Forces 14 118 15 [1,3,0,5,0,12,8,10,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133327 : Forces 14 118 14 [1,3,0,5,0,12,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160739⟩, True.intro⟩, step160740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87743 : Forces 14 118 13 [1,3,0,5,0,12,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133327
  decide +kernel

theorem step87744 : Forces 14 118 13 [1,3,0,5,0,0,8,10,11,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49646 : Forces 14 118 12 [1,3,0,5,0,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step87740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87741⟩, True.intro⟩, step87742⟩, step87743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49647 : Forces 14 118 12 [1,3,0,5,0,0,8,10,0,11,6,7,2] [] Required := by
  refine priced 10004 [(455,p 0xd96940a49c9a239482c518828c2),(454,p 0xb94940949c89e39482c418820c2),(455,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step26933 : Forces 14 118 11 [1,3,0,5,0,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step49642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49643⟩, True.intro⟩, step49644⟩, step49645⟩, True.intro⟩, True.intro⟩, step49646⟩, step49647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49648 : Forces 14 118 12 [1,3,0,5,0,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49649 : Forces 14 118 12 [1,3,11,5,0,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step87745 : Forces 14 118 13 [1,3,0,5,11,0,8,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step87746 : Forces 14 118 13 [1,3,12,5,11,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87747 : Forces 14 118 13 [1,3,0,5,11,12,8,0,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step160742 : Forces 14 118 15 [1,3,0,5,11,0,8,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160743 : Forces 14 118 15 [1,3,14,5,11,0,8,12,10,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160744 : Forces 14 118 15 [1,3,0,5,11,14,8,12,10,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step160745 : Forces 14 118 15 [1,3,0,5,11,0,8,12,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step133328 : Forces 14 118 14 [1,3,0,5,11,0,8,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160743⟩, True.intro⟩, True.intro⟩, step160744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87748 : Forces 14 118 13 [1,3,0,5,11,0,8,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133328
  decide +kernel

theorem step87749 : Forces 14 118 13 [1,3,0,5,11,0,8,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step49650 : Forces 14 118 12 [1,3,0,5,11,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87746⟩, True.intro⟩, True.intro⟩, step87747⟩, True.intro⟩, step87748⟩, True.intro⟩, step87749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87750 : Forces 14 118 13 [1,3,0,5,0,11,8,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87751 : Forces 14 118 13 [1,3,12,5,0,11,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87752 : Forces 14 118 13 [1,3,0,5,12,11,8,0,10,0,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step160746 : Forces 14 118 15 [1,3,0,5,0,11,8,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160747 : Forces 14 118 15 [1,3,14,5,0,11,8,12,10,0,6,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step160748 : Forces 14 118 15 [1,3,0,5,14,11,8,12,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160749 : Forces 14 118 15 [1,3,0,5,0,11,8,12,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step133329 : Forces 14 118 14 [1,3,0,5,0,11,8,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160747⟩, True.intro⟩, step160748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87753 : Forces 14 118 13 [1,3,0,5,0,11,8,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133329
  decide +kernel

theorem step87754 : Forces 14 118 13 [1,3,0,5,0,11,8,0,10,12,6,7,2] [] Required := by
  refine priced 10000 [(175,p 0x2e520e250622414834518828c2),(351,p 0x2e520e250622394834518828c2),(176,p 0x2a4a0e25061e39482c518828c2),(351,p 0x2a4a0e21061e314824418820c2),(175,p 0x264a0e21061a314824418820c2),(351,p 0x4210)] ?_
  decide +kernel

theorem step49651 : Forces 14 118 12 [1,3,0,5,0,11,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87751⟩, True.intro⟩, step87752⟩, True.intro⟩, True.intro⟩, step87753⟩, True.intro⟩, step87754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87755 : Forces 14 118 13 [1,3,0,5,0,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87756 : Forces 14 118 13 [1,3,12,5,0,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160750 : Forces 14 118 15 [1,3,0,5,12,0,8,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160751 : Forces 14 118 15 [1,3,14,5,12,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step180761 : Forces 14 118 17 [1,3,0,5,12,14,8,11,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180762 : Forces 14 118 17 [1,3,16,5,12,14,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step180763 : Forces 14 118 17 [1,3,0,5,12,14,8,11,10,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173752 : Forces 14 118 16 [1,3,0,5,12,14,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step180761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160752 : Forces 14 118 15 [1,3,0,5,12,14,8,11,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173752
  decide +kernel

theorem step160753 : Forces 14 118 15 [1,3,0,5,12,0,8,11,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133330 : Forces 14 118 14 [1,3,0,5,12,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160751⟩, True.intro⟩, True.intro⟩, step160752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87757 : Forces 14 118 13 [1,3,0,5,12,0,8,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133330
  decide +kernel

theorem step160754 : Forces 14 118 15 [1,3,0,5,0,12,8,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160755 : Forces 14 118 15 [1,3,14,5,0,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step160756 : Forces 14 118 15 [1,3,0,5,14,12,8,11,10,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step160757 : Forces 14 118 15 [1,3,0,5,0,12,8,11,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133331 : Forces 14 118 14 [1,3,0,5,0,12,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160755⟩, True.intro⟩, step160756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87758 : Forces 14 118 13 [1,3,0,5,0,12,8,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133331
  decide +kernel

theorem step87759 : Forces 14 118 13 [1,3,0,5,0,0,8,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step49652 : Forces 14 118 12 [1,3,0,5,0,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87756⟩, True.intro⟩, step87757⟩, step87758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49653 : Forces 14 118 12 [1,3,0,5,0,0,8,0,10,11,6,7,2] [] Required := by
  refine priced 10001 [(417,p 0x64a41c9a2414834518828c2),(416,p 0x54941c99e39482c418820c2),(417,p 0x4c941c89a31482c418820c2)] ?_
  decide +kernel

theorem step26934 : Forces 14 118 11 [1,3,0,5,0,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step49648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49649⟩, True.intro⟩, step49650⟩, step49651⟩, True.intro⟩, step49652⟩, True.intro⟩, step49653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26935 : Forces 14 118 11 [1,3,0,5,0,0,8,0,0,10,6,7,2] [] Required := by
  refine priced 10002 [(294,p 0x1b5ca41c89e39482c518828c2),(294,p 0x1754941c89e39482c418820c2),(588,p 0x1754941c89e394824418820c2),(295,p 0x1754941c89e314824418820c2),(294,p 0x8420294a)] ?_
  decide +kernel

theorem step14071 : Forces 14 118 10 [1,3,0,5,0,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step26929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26930⟩, True.intro⟩, step26931⟩, step26932⟩, True.intro⟩, step26933⟩, step26934⟩, step26935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6700 : Forces 14 118 9 [1,3,0,5,0,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14071
  decide +kernel

theorem step26936 : Forces 14 118 11 [1,3,0,5,0,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step26937 : Forces 14 118 11 [1,3,10,5,0,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step26938 : Forces 14 118 11 [1,3,0,5,10,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step49654 : Forces 14 118 12 [1,3,0,5,0,10,0,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step49655 : Forces 14 118 12 [1,3,11,5,0,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step87760 : Forces 14 118 13 [1,3,0,5,11,10,0,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step87761 : Forces 14 118 13 [1,3,12,5,11,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160758 : Forces 14 118 15 [1,3,0,5,11,10,12,8,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160759 : Forces 14 118 15 [1,3,14,5,11,10,12,8,0,0,6,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step160760 : Forces 14 118 15 [1,3,0,5,11,10,12,8,14,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step160761 : Forces 14 118 15 [1,3,0,5,11,10,12,8,0,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step133332 : Forces 14 118 14 [1,3,0,5,11,10,12,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step160758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160760⟩, step160761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87762 : Forces 14 118 13 [1,3,0,5,11,10,12,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133332
  decide +kernel

theorem step160762 : Forces 14 118 15 [1,3,0,5,11,10,0,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160763 : Forces 14 118 15 [1,3,14,5,11,10,0,8,12,0,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184917 : Forces 14 118 18 [1,3,0,5,11,10,14,8,12,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184918 : Forces 14 118 18 [1,3,17,5,11,10,14,8,12,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step184919 : Forces 14 118 18 [1,3,0,5,11,10,14,8,12,17,6,7,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step180764 : Forces 14 118 17 [1,3,0,5,11,10,14,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step184917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173753 : Forces 14 118 16 [1,3,0,5,11,10,14,8,12,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step180764
  decide +kernel

theorem step160764 : Forces 14 118 15 [1,3,0,5,11,10,14,8,12,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173753
  decide +kernel

theorem step160765 : Forces 14 118 15 [1,3,0,5,11,10,0,8,12,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step133333 : Forces 14 118 14 [1,3,0,5,11,10,0,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160764⟩, True.intro⟩, True.intro⟩, step160765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87763 : Forces 14 118 13 [1,3,0,5,11,10,0,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133333
  decide +kernel

theorem step87764 : Forces 14 118 13 [1,3,0,5,11,10,0,8,0,12,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1525282239cc24418820c2),(5000,p 0x94a439ce)] ?_
  decide +kernel

theorem step49656 : Forces 14 118 12 [1,3,0,5,11,10,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87762⟩, True.intro⟩, step87763⟩, step87764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87765 : Forces 14 118 13 [1,3,0,5,0,10,11,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87766 : Forces 14 118 13 [1,3,12,5,0,10,11,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160766 : Forces 14 118 15 [1,3,0,5,12,10,11,8,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160767 : Forces 14 118 15 [1,3,14,5,12,10,11,8,0,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step160768 : Forces 14 118 15 [1,3,0,5,12,10,11,8,14,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step160769 : Forces 14 118 15 [1,3,0,5,12,10,11,8,0,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133334 : Forces 14 118 14 [1,3,0,5,12,10,11,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step160766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160768⟩, step160769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87767 : Forces 14 118 13 [1,3,0,5,12,10,11,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133334
  decide +kernel

theorem step160770 : Forces 14 118 15 [1,3,0,5,0,10,11,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160771 : Forces 14 118 15 [1,3,14,5,0,10,11,8,12,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step160772 : Forces 14 118 15 [1,3,0,5,14,10,11,8,12,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step160773 : Forces 14 118 15 [1,3,0,5,0,10,11,8,12,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133335 : Forces 14 118 14 [1,3,0,5,0,10,11,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160771⟩, True.intro⟩, step160772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87768 : Forces 14 118 13 [1,3,0,5,0,10,11,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133335
  decide +kernel

theorem step87769 : Forces 14 118 13 [1,3,0,5,0,10,11,8,0,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step49657 : Forces 14 118 12 [1,3,0,5,0,10,11,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87766⟩, True.intro⟩, step87767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87768⟩, step87769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87770 : Forces 14 118 13 [1,3,0,5,0,10,0,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87771 : Forces 14 118 13 [1,3,12,5,0,10,0,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160774 : Forces 14 118 15 [1,3,0,5,12,10,0,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160775 : Forces 14 118 15 [1,3,14,5,12,10,0,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160776 : Forces 14 118 15 [1,3,0,5,12,10,14,8,11,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step160777 : Forces 14 118 15 [1,3,0,5,12,10,0,8,11,14,6,7,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step133336 : Forces 14 118 14 [1,3,0,5,12,10,0,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160776⟩, True.intro⟩, True.intro⟩, step160777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87772 : Forces 14 118 13 [1,3,0,5,12,10,0,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133336
  decide +kernel

theorem step160778 : Forces 14 118 15 [1,3,0,5,0,10,12,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160779 : Forces 14 118 15 [1,3,14,5,0,10,12,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160780 : Forces 14 118 15 [1,3,0,5,14,10,12,8,11,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step160781 : Forces 14 118 15 [1,3,0,5,0,10,12,8,11,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step133337 : Forces 14 118 14 [1,3,0,5,0,10,12,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160779⟩, True.intro⟩, step160780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87773 : Forces 14 118 13 [1,3,0,5,0,10,12,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133337
  decide +kernel

theorem step87774 : Forces 14 118 13 [1,3,0,5,0,10,0,8,11,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49658 : Forces 14 118 12 [1,3,0,5,0,10,0,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step87770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87771⟩, True.intro⟩, step87772⟩, True.intro⟩, step87773⟩, True.intro⟩, True.intro⟩, step87774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49659 : Forces 14 118 12 [1,3,0,5,0,10,0,8,0,11,6,7,2] [] Required := by
  refine priced 9997 [(256,p 0xd9a941524e622414834618830c2),(129,p 0xc94941320e61e394824418820c2),(512,p 0xb94941320e61e394824418820c2),(129,p 0xb94941320e61e314824418820c2),(384,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step26939 : Forces 14 118 11 [1,3,0,5,0,10,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step49654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49655⟩, True.intro⟩, step49656⟩, True.intro⟩, step49657⟩, True.intro⟩, step49658⟩, step49659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49660 : Forces 14 118 12 [1,3,0,5,0,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step49661 : Forces 14 118 12 [1,3,11,5,0,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step87775 : Forces 14 118 13 [1,3,0,5,11,0,10,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step87776 : Forces 14 118 13 [1,3,12,5,11,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160782 : Forces 14 118 15 [1,3,0,5,11,12,10,8,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160783 : Forces 14 118 15 [1,3,14,5,11,12,10,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step160784 : Forces 14 118 15 [1,3,0,5,11,12,10,8,14,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step160785 : Forces 14 118 15 [1,3,0,5,11,12,10,8,0,14,6,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x5494a04a4e24418820c2),(3333,p 0x4a52)] ?_
  decide +kernel

theorem step133338 : Forces 14 118 14 [1,3,0,5,11,12,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step160782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160784⟩, step160785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87777 : Forces 14 118 13 [1,3,0,5,11,12,10,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133338
  decide +kernel

theorem step160786 : Forces 14 118 15 [1,3,0,5,11,0,10,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160787 : Forces 14 118 15 [1,3,14,5,11,0,10,8,12,0,6,7,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step160788 : Forces 14 118 15 [1,3,0,5,11,14,10,8,12,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160789 : Forces 14 118 15 [1,3,0,5,11,0,10,8,12,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step133339 : Forces 14 118 14 [1,3,0,5,11,0,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160787⟩, True.intro⟩, True.intro⟩, step160788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87778 : Forces 14 118 13 [1,3,0,5,11,0,10,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133339
  decide +kernel

theorem step87779 : Forces 14 118 13 [1,3,0,5,11,0,10,8,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49662 : Forces 14 118 12 [1,3,0,5,11,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87776⟩, True.intro⟩, True.intro⟩, step87777⟩, True.intro⟩, True.intro⟩, step87778⟩, step87779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87780 : Forces 14 118 13 [1,3,0,5,0,11,10,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87781 : Forces 14 118 13 [1,3,12,5,0,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160790 : Forces 14 118 15 [1,3,0,5,12,11,10,8,0,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step160791 : Forces 14 118 15 [1,3,14,5,12,11,10,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step180765 : Forces 14 118 17 [1,3,0,5,12,11,10,8,14,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180766 : Forces 14 118 17 [1,3,16,5,12,11,10,8,14,0,6,7,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180767 : Forces 14 118 17 [1,3,0,5,12,11,10,8,14,16,6,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step173754 : Forces 14 118 16 [1,3,0,5,12,11,10,8,14,0,6,7,2] [] Required := by
  refine splitGap ?_ step180765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160792 : Forces 14 118 15 [1,3,0,5,12,11,10,8,14,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173754
  decide +kernel

theorem step160793 : Forces 14 118 15 [1,3,0,5,12,11,10,8,0,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133340 : Forces 14 118 14 [1,3,0,5,12,11,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step160790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160792⟩, step160793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87782 : Forces 14 118 13 [1,3,0,5,12,11,10,8,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133340
  decide +kernel

theorem step160794 : Forces 14 118 15 [1,3,0,5,0,11,10,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160795 : Forces 14 118 15 [1,3,14,5,0,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step160796 : Forces 14 118 15 [1,3,0,5,14,11,10,8,12,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160797 : Forces 14 118 15 [1,3,0,5,0,11,10,8,12,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step133341 : Forces 14 118 14 [1,3,0,5,0,11,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step160794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160795⟩, True.intro⟩, step160796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87783 : Forces 14 118 13 [1,3,0,5,0,11,10,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133341
  decide +kernel

theorem step87784 : Forces 14 118 13 [1,3,0,5,0,11,10,8,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49663 : Forces 14 118 12 [1,3,0,5,0,11,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step87780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87781⟩, True.intro⟩, step87782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87783⟩, step87784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87785 : Forces 14 118 13 [1,3,0,5,0,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87786 : Forces 14 118 13 [1,3,12,5,0,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160798 : Forces 14 118 15 [1,3,0,5,12,0,10,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160799 : Forces 14 118 15 [1,3,14,5,12,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step180768 : Forces 14 118 17 [1,3,0,5,12,14,10,8,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180769 : Forces 14 118 17 [1,3,16,5,12,14,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step180770 : Forces 14 118 17 [1,3,0,5,12,14,10,8,11,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173755 : Forces 14 118 16 [1,3,0,5,12,14,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step180768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160800 : Forces 14 118 15 [1,3,0,5,12,14,10,8,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173755
  decide +kernel

theorem step160801 : Forces 14 118 15 [1,3,0,5,12,0,10,8,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133342 : Forces 14 118 14 [1,3,0,5,12,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160799⟩, True.intro⟩, True.intro⟩, step160800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87787 : Forces 14 118 13 [1,3,0,5,12,0,10,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133342
  decide +kernel

theorem step160802 : Forces 14 118 15 [1,3,0,5,0,12,10,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160803 : Forces 14 118 15 [1,3,14,5,0,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160804 : Forces 14 118 15 [1,3,0,5,14,12,10,8,11,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step160805 : Forces 14 118 15 [1,3,0,5,0,12,10,8,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133343 : Forces 14 118 14 [1,3,0,5,0,12,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step160802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160803⟩, True.intro⟩, step160804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87788 : Forces 14 118 13 [1,3,0,5,0,12,10,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133343
  decide +kernel

theorem step87789 : Forces 14 118 13 [1,3,0,5,0,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step49664 : Forces 14 118 12 [1,3,0,5,0,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step87785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87786⟩, True.intro⟩, step87787⟩, step87788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49665 : Forces 14 118 12 [1,3,0,5,0,0,10,8,0,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step26940 : Forces 14 118 11 [1,3,0,5,0,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step49660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49661⟩, True.intro⟩, step49662⟩, step49663⟩, True.intro⟩, True.intro⟩, step49664⟩, step49665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49666 : Forces 14 118 12 [1,3,0,5,0,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49667 : Forces 14 118 12 [1,3,11,5,0,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step87790 : Forces 14 118 13 [1,3,0,5,11,0,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step87791 : Forces 14 118 13 [1,3,12,5,11,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160806 : Forces 14 118 15 [1,3,0,5,11,12,0,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160807 : Forces 14 118 15 [1,3,14,5,11,12,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step184920 : Forces 14 118 18 [1,3,0,5,11,12,14,8,10,0,6,7,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184921 : Forces 14 118 18 [1,3,17,5,11,12,14,8,10,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step184922 : Forces 14 118 18 [1,3,0,5,11,12,14,8,10,17,6,7,2] [] Required := by
  refine collision 6 9 9 13 32 ?_
  decide +kernel

theorem step180771 : Forces 14 118 17 [1,3,0,5,11,12,14,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step184920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173756 : Forces 14 118 16 [1,3,0,5,11,12,14,8,10,0,6,7,2] [] Required := by
  refine advance 3 5 ?_ step180771
  decide +kernel

theorem step160808 : Forces 14 118 15 [1,3,0,5,11,12,14,8,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173756
  decide +kernel

theorem step160809 : Forces 14 118 15 [1,3,0,5,11,12,0,8,10,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step133344 : Forces 14 118 14 [1,3,0,5,11,12,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160808⟩, True.intro⟩, True.intro⟩, step160809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87792 : Forces 14 118 13 [1,3,0,5,11,12,0,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133344
  decide +kernel

theorem step160810 : Forces 14 118 15 [1,3,0,5,11,0,12,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160811 : Forces 14 118 15 [1,3,14,5,11,0,12,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step160812 : Forces 14 118 15 [1,3,0,5,11,14,12,8,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160813 : Forces 14 118 15 [1,3,0,5,11,0,12,8,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step133345 : Forces 14 118 14 [1,3,0,5,11,0,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160811⟩, True.intro⟩, True.intro⟩, step160812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87793 : Forces 14 118 13 [1,3,0,5,11,0,12,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133345
  decide +kernel

theorem step87794 : Forces 14 118 13 [1,3,0,5,11,0,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49668 : Forces 14 118 12 [1,3,0,5,11,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87791⟩, True.intro⟩, True.intro⟩, step87792⟩, step87793⟩, True.intro⟩, True.intro⟩, step87794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87795 : Forces 14 118 13 [1,3,0,5,0,11,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87796 : Forces 14 118 13 [1,3,12,5,0,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160814 : Forces 14 118 15 [1,3,0,5,12,11,0,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160815 : Forces 14 118 15 [1,3,14,5,12,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180772 : Forces 14 118 17 [1,3,0,5,12,11,14,8,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180773 : Forces 14 118 17 [1,3,16,5,12,11,14,8,10,0,6,7,2] [] Required := by
  refine collision 2 5 5 8 33 ?_
  decide +kernel

theorem step180774 : Forces 14 118 17 [1,3,0,5,12,11,14,8,10,16,6,7,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step173757 : Forces 14 118 16 [1,3,0,5,12,11,14,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step180772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160816 : Forces 14 118 15 [1,3,0,5,12,11,14,8,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173757
  decide +kernel

theorem step160817 : Forces 14 118 15 [1,3,0,5,12,11,0,8,10,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step133346 : Forces 14 118 14 [1,3,0,5,12,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160816⟩, True.intro⟩, True.intro⟩, step160817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87797 : Forces 14 118 13 [1,3,0,5,12,11,0,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133346
  decide +kernel

theorem step160818 : Forces 14 118 15 [1,3,0,5,0,11,12,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160819 : Forces 14 118 15 [1,3,14,5,0,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step160820 : Forces 14 118 15 [1,3,0,5,14,11,12,8,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160821 : Forces 14 118 15 [1,3,0,5,0,11,12,8,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step133347 : Forces 14 118 14 [1,3,0,5,0,11,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160819⟩, True.intro⟩, step160820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87798 : Forces 14 118 13 [1,3,0,5,0,11,12,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133347
  decide +kernel

theorem step87799 : Forces 14 118 13 [1,3,0,5,0,11,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49669 : Forces 14 118 12 [1,3,0,5,0,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87796⟩, True.intro⟩, step87797⟩, True.intro⟩, step87798⟩, True.intro⟩, True.intro⟩, step87799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87800 : Forces 14 118 13 [1,3,0,5,0,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87801 : Forces 14 118 13 [1,3,12,5,0,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160822 : Forces 14 118 15 [1,3,0,5,12,0,11,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160823 : Forces 14 118 15 [1,3,14,5,12,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180775 : Forces 14 118 17 [1,3,0,5,12,14,11,8,10,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180776 : Forces 14 118 17 [1,3,16,5,12,14,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step180777 : Forces 14 118 17 [1,3,0,5,12,14,11,8,10,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173758 : Forces 14 118 16 [1,3,0,5,12,14,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step180775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160824 : Forces 14 118 15 [1,3,0,5,12,14,11,8,10,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173758
  decide +kernel

theorem step160825 : Forces 14 118 15 [1,3,0,5,12,0,11,8,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133348 : Forces 14 118 14 [1,3,0,5,12,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160823⟩, True.intro⟩, True.intro⟩, step160824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87802 : Forces 14 118 13 [1,3,0,5,12,0,11,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133348
  decide +kernel

theorem step160826 : Forces 14 118 15 [1,3,0,5,0,12,11,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160827 : Forces 14 118 15 [1,3,14,5,0,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step160828 : Forces 14 118 15 [1,3,0,5,14,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step160829 : Forces 14 118 15 [1,3,0,5,0,12,11,8,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133349 : Forces 14 118 14 [1,3,0,5,0,12,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step160826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160827⟩, True.intro⟩, step160828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87803 : Forces 14 118 13 [1,3,0,5,0,12,11,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133349
  decide +kernel

theorem step87804 : Forces 14 118 13 [1,3,0,5,0,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49670 : Forces 14 118 12 [1,3,0,5,0,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step87800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87801⟩, True.intro⟩, step87802⟩, step87803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49671 : Forces 14 118 12 [1,3,0,5,0,0,0,8,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step26941 : Forces 14 118 11 [1,3,0,5,0,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step49666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49667⟩, True.intro⟩, step49668⟩, step49669⟩, step49670⟩, True.intro⟩, True.intro⟩, step49671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26942 : Forces 14 118 11 [1,3,0,5,0,0,0,8,0,10,6,7,2] [] Required := by
  refine priced 9997 [(333,p 0x1b31282a9a241482c518828c2),(1000,p 0x1729282689e31482c418820c2),(334,p 0x79a294a)] ?_
  decide +kernel

theorem step14072 : Forces 14 118 10 [1,3,0,5,0,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step26936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26937⟩, True.intro⟩, step26938⟩, step26939⟩, step26940⟩, True.intro⟩, step26941⟩, step26942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6701 : Forces 14 118 9 [1,3,0,5,0,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14072
  decide +kernel

end Pure14L118
