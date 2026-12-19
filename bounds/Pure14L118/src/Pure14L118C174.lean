import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26943 : Forces 14 118 11 [1,3,0,5,0,0,0,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step26944 : Forces 14 118 11 [1,3,10,5,0,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step26945 : Forces 14 118 11 [1,3,0,5,10,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step49672 : Forces 14 118 12 [1,3,0,5,0,10,0,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step49673 : Forces 14 118 12 [1,3,11,5,0,10,0,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step49674 : Forces 14 118 12 [1,3,0,5,11,10,0,0,8,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step87805 : Forces 14 118 13 [1,3,0,5,0,10,11,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87806 : Forces 14 118 13 [1,3,12,5,0,10,11,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87807 : Forces 14 118 13 [1,3,0,5,12,10,11,0,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step160830 : Forces 14 118 15 [1,3,0,5,0,10,11,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160831 : Forces 14 118 15 [1,3,14,5,0,10,11,12,8,0,6,7,2] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step180778 : Forces 14 118 17 [1,3,0,5,14,10,11,12,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180779 : Forces 14 118 17 [1,3,16,5,14,10,11,12,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step180780 : Forces 14 118 17 [1,3,0,5,14,10,11,12,8,16,6,7,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step173759 : Forces 14 118 16 [1,3,0,5,14,10,11,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160832 : Forces 14 118 15 [1,3,0,5,14,10,11,12,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173759
  decide +kernel

theorem step160833 : Forces 14 118 15 [1,3,0,5,0,10,11,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step133350 : Forces 14 118 14 [1,3,0,5,0,10,11,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160831⟩, True.intro⟩, step160832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87808 : Forces 14 118 13 [1,3,0,5,0,10,11,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133350
  decide +kernel

theorem step87809 : Forces 14 118 13 [1,3,0,5,0,10,11,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49675 : Forces 14 118 12 [1,3,0,5,0,10,11,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step87805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87806⟩, True.intro⟩, step87807⟩, True.intro⟩, True.intro⟩, step87808⟩, True.intro⟩, step87809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87810 : Forces 14 118 13 [1,3,0,5,0,10,0,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87811 : Forces 14 118 13 [1,3,12,5,0,10,0,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87812 : Forces 14 118 13 [1,3,0,5,12,10,0,11,8,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step160834 : Forces 14 118 15 [1,3,0,5,0,10,12,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160835 : Forces 14 118 15 [1,3,14,5,0,10,12,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160836 : Forces 14 118 15 [1,3,0,5,14,10,12,11,8,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step160837 : Forces 14 118 15 [1,3,0,5,0,10,12,11,8,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step133351 : Forces 14 118 14 [1,3,0,5,0,10,12,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160835⟩, True.intro⟩, step160836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87813 : Forces 14 118 13 [1,3,0,5,0,10,12,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133351
  decide +kernel

theorem step87814 : Forces 14 118 13 [1,3,0,5,0,10,0,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step49676 : Forces 14 118 12 [1,3,0,5,0,10,0,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step87810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87811⟩, True.intro⟩, step87812⟩, True.intro⟩, step87813⟩, True.intro⟩, True.intro⟩, step87814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49677 : Forces 14 118 12 [1,3,0,5,0,10,0,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step26946 : Forces 14 118 11 [1,3,0,5,0,10,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step49672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49673⟩, True.intro⟩, step49674⟩, True.intro⟩, step49675⟩, step49676⟩, True.intro⟩, step49677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49678 : Forces 14 118 12 [1,3,0,5,0,0,10,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step49679 : Forces 14 118 12 [1,3,11,5,0,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step49680 : Forces 14 118 12 [1,3,0,5,11,0,10,0,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c731439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step87815 : Forces 14 118 13 [1,3,0,5,0,11,10,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87816 : Forces 14 118 13 [1,3,12,5,0,11,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step87817 : Forces 14 118 13 [1,3,0,5,12,11,10,0,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step160838 : Forces 14 118 15 [1,3,0,5,0,11,10,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160839 : Forces 14 118 15 [1,3,14,5,0,11,10,12,8,0,6,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step160840 : Forces 14 118 15 [1,3,0,5,14,11,10,12,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160841 : Forces 14 118 15 [1,3,0,5,0,11,10,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step133352 : Forces 14 118 14 [1,3,0,5,0,11,10,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160839⟩, True.intro⟩, step160840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87818 : Forces 14 118 13 [1,3,0,5,0,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133352
  decide +kernel

theorem step87819 : Forces 14 118 13 [1,3,0,5,0,11,10,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49681 : Forces 14 118 12 [1,3,0,5,0,11,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step87815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87816⟩, True.intro⟩, step87817⟩, True.intro⟩, True.intro⟩, step87818⟩, True.intro⟩, step87819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87820 : Forces 14 118 13 [1,3,0,5,0,0,10,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87821 : Forces 14 118 13 [1,3,12,5,0,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160842 : Forces 14 118 15 [1,3,0,5,12,0,10,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160843 : Forces 14 118 15 [1,3,14,5,12,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step180781 : Forces 14 118 17 [1,3,0,5,12,14,10,11,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180782 : Forces 14 118 17 [1,3,16,5,12,14,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step180783 : Forces 14 118 17 [1,3,0,5,12,14,10,11,8,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173760 : Forces 14 118 16 [1,3,0,5,12,14,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160844 : Forces 14 118 15 [1,3,0,5,12,14,10,11,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173760
  decide +kernel

theorem step160845 : Forces 14 118 15 [1,3,0,5,12,0,10,11,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133353 : Forces 14 118 14 [1,3,0,5,12,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160843⟩, True.intro⟩, True.intro⟩, step160844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87822 : Forces 14 118 13 [1,3,0,5,12,0,10,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133353
  decide +kernel

theorem step160846 : Forces 14 118 15 [1,3,0,5,0,12,10,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160847 : Forces 14 118 15 [1,3,14,5,0,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step160848 : Forces 14 118 15 [1,3,0,5,14,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step160849 : Forces 14 118 15 [1,3,0,5,0,12,10,11,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133354 : Forces 14 118 14 [1,3,0,5,0,12,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160847⟩, True.intro⟩, step160848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87823 : Forces 14 118 13 [1,3,0,5,0,12,10,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133354
  decide +kernel

theorem step87824 : Forces 14 118 13 [1,3,0,5,0,0,10,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step49682 : Forces 14 118 12 [1,3,0,5,0,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step87820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87821⟩, True.intro⟩, step87822⟩, step87823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49683 : Forces 14 118 12 [1,3,0,5,0,0,10,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step26947 : Forces 14 118 11 [1,3,0,5,0,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step49678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49679⟩, True.intro⟩, step49680⟩, step49681⟩, True.intro⟩, step49682⟩, True.intro⟩, step49683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49684 : Forces 14 118 12 [1,3,0,5,0,0,0,10,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step49685 : Forces 14 118 12 [1,3,11,5,0,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step49686 : Forces 14 118 12 [1,3,0,5,11,0,0,10,8,0,6,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1b354916a4134c731439882c518828c2),(370,p 0x1b2d4914a41344731431882c518828c2),(1852,p 0x1e318c)] ?_
  decide +kernel

theorem step87825 : Forces 14 118 13 [1,3,0,5,0,11,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step87826 : Forces 14 118 13 [1,3,12,5,0,11,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160850 : Forces 14 118 15 [1,3,0,5,12,11,0,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step160851 : Forces 14 118 15 [1,3,14,5,12,11,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180784 : Forces 14 118 17 [1,3,0,5,12,11,14,10,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180785 : Forces 14 118 17 [1,3,16,5,12,11,14,10,8,0,6,7,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step180786 : Forces 14 118 17 [1,3,0,5,12,11,14,10,8,16,6,7,2] [] Required := by
  refine collision 4 7 8 12 37 ?_
  decide +kernel

theorem step173761 : Forces 14 118 16 [1,3,0,5,12,11,14,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160852 : Forces 14 118 15 [1,3,0,5,12,11,14,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173761
  decide +kernel

theorem step160853 : Forces 14 118 15 [1,3,0,5,12,11,0,10,8,14,6,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step133355 : Forces 14 118 14 [1,3,0,5,12,11,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160852⟩, True.intro⟩, True.intro⟩, step160853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87827 : Forces 14 118 13 [1,3,0,5,12,11,0,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133355
  decide +kernel

theorem step160854 : Forces 14 118 15 [1,3,0,5,0,11,12,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160855 : Forces 14 118 15 [1,3,14,5,0,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step160856 : Forces 14 118 15 [1,3,0,5,14,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step160857 : Forces 14 118 15 [1,3,0,5,0,11,12,10,8,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step133356 : Forces 14 118 14 [1,3,0,5,0,11,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160855⟩, True.intro⟩, step160856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87828 : Forces 14 118 13 [1,3,0,5,0,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133356
  decide +kernel

theorem step87829 : Forces 14 118 13 [1,3,0,5,0,11,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49687 : Forces 14 118 12 [1,3,0,5,0,11,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step87825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87826⟩, True.intro⟩, step87827⟩, True.intro⟩, step87828⟩, True.intro⟩, True.intro⟩, step87829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87830 : Forces 14 118 13 [1,3,0,5,0,0,11,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step87831 : Forces 14 118 13 [1,3,12,5,0,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step160858 : Forces 14 118 15 [1,3,0,5,12,0,11,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step160859 : Forces 14 118 15 [1,3,14,5,12,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180787 : Forces 14 118 17 [1,3,0,5,12,14,11,10,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180788 : Forces 14 118 17 [1,3,16,5,12,14,11,10,8,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step180789 : Forces 14 118 17 [1,3,0,5,12,14,11,10,8,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173762 : Forces 14 118 16 [1,3,0,5,12,14,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160860 : Forces 14 118 15 [1,3,0,5,12,14,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173762
  decide +kernel

theorem step160861 : Forces 14 118 15 [1,3,0,5,12,0,11,10,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133357 : Forces 14 118 14 [1,3,0,5,12,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160859⟩, True.intro⟩, True.intro⟩, step160860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87832 : Forces 14 118 13 [1,3,0,5,12,0,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133357
  decide +kernel

theorem step160862 : Forces 14 118 15 [1,3,0,5,0,12,11,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step160863 : Forces 14 118 15 [1,3,14,5,0,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180790 : Forces 14 118 17 [1,3,0,5,14,12,11,10,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180791 : Forces 14 118 17 [1,3,16,5,14,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step180792 : Forces 14 118 17 [1,3,0,5,14,12,11,10,8,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173763 : Forces 14 118 16 [1,3,0,5,14,12,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160864 : Forces 14 118 15 [1,3,0,5,14,12,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173763
  decide +kernel

theorem step160865 : Forces 14 118 15 [1,3,0,5,0,12,11,10,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step133358 : Forces 14 118 14 [1,3,0,5,0,12,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step160862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160863⟩, True.intro⟩, step160864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87833 : Forces 14 118 13 [1,3,0,5,0,12,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step133358
  decide +kernel

theorem step87834 : Forces 14 118 13 [1,3,0,5,0,0,11,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step49688 : Forces 14 118 12 [1,3,0,5,0,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step87830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87831⟩, True.intro⟩, step87832⟩, step87833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49689 : Forces 14 118 12 [1,3,0,5,0,0,0,10,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step26948 : Forces 14 118 11 [1,3,0,5,0,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step49684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49685⟩, True.intro⟩, step49686⟩, step49687⟩, step49688⟩, True.intro⟩, True.intro⟩, step49689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26949 : Forces 14 118 11 [1,3,0,5,0,0,0,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step14073 : Forces 14 118 10 [1,3,0,5,0,0,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step26943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26944⟩, True.intro⟩, step26945⟩, step26946⟩, step26947⟩, step26948⟩, True.intro⟩, step26949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6702 : Forces 14 118 9 [1,3,0,5,0,0,0,0,8,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14073
  decide +kernel

theorem step6703 : Forces 14 118 9 [1,3,0,5,0,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 10002 [(357,p 0x32aa689e39482c518828c2),(357,p 0x32aa689e31482c418820c2),(357,p 0x2aaa689e314824418820c2),(358,p 0x2aaa689a314824418820c2),(1428,p 0x9a279a294a)] ?_
  decide +kernel

theorem step3003 : Forces 14 118 8 [1,3,0,5,0,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa9a2394834518828c2),(2,p 0x36daaaa689e314824418820c2),(2,p 0xdaa9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step3004 : Forces 14 118 8 [1,3,7,5,0,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6db6d55531ca40e51862883142),(31,p 0x1b6db5d55531ca40e51862883142),(427,p 0x1b6db5554d118a40c51852882942),(183,p 0x1b6d95534d118a40c51852882942),(183,p 0x6db5554d14452902946),(122,p 0x6db5554d13c52902946),(365,p 0xdaeaa689e314a),(244,p 0xdaaaa689e314a),(61,p 0x2a9a279a294a)] ?_
  decide +kernel

theorem step3005 : Forces 14 118 8 [1,3,0,5,7,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(517,p 0x1b6db5d54c8314418834518828c2),(173,p 0x1b6db5d54c8314398834518828c2),(344,p 0x1b6d755344731439882c518828c2),(173,p 0x2d6b2689e318c),(172,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14074 : Forces 14 118 10 [1,3,0,5,0,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step14075 : Forces 14 118 10 [1,3,9,5,0,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(196,p 0xdb6daaa9273111ca40e51862883142),(327,p 0x36daaaa641cc3c62902946),(588,p 0x1b6d555320e61e3148),(327,p 0x1b6d555120e61a3148),(261,p 0x1b5554d120e61a3148),(66,p 0xaa64210)] ?_
  decide +kernel

theorem step14076 : Forces 14 118 10 [1,3,0,5,9,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 9998 [(215,p 0xdb6db6a94730939449c83c618830c2),(24,p 0xdb6db2992730839441c83c618830c2),(383,p 0xdb6db2992730839441c834618830c2),(24,p 0xdb6daa992730839441c834618830c2),(143,p 0xdb6daa990730839439c834518828c2),(144,p 0x6db55344839839ca24318818c2),(287,p 0x32aa689e39cc)] ?_
  decide +kernel

theorem step26950 : Forces 14 118 11 [1,3,0,5,0,7,9,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step26951 : Forces 14 118 11 [1,3,10,5,0,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 3333 [(111,p 0x6db6d529071283111ca40e51872883942),(778,p 0x1b5534c841c314a)] ?_
  decide +kernel

theorem step26952 : Forces 14 118 11 [1,3,0,5,10,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0x6db6d72907128309414420834618830c2)] ?_
  decide +kernel

theorem step49690 : Forces 14 118 12 [1,3,0,5,0,7,9,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step49691 : Forces 14 118 12 [1,3,11,5,0,7,9,10,0,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step49692 : Forces 14 118 12 [1,3,0,5,11,7,9,10,0,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87835 : Forces 14 118 13 [1,3,0,5,0,7,9,10,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87836 : Forces 14 118 13 [1,3,12,5,0,7,9,10,11,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step87837 : Forces 14 118 13 [1,3,0,5,12,7,9,10,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step133359 : Forces 14 118 14 [1,3,0,5,0,7,9,10,11,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133360 : Forces 14 118 14 [1,3,13,5,0,7,9,10,11,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step133361 : Forces 14 118 14 [1,3,0,5,13,7,9,10,11,12,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133362 : Forces 14 118 14 [1,3,0,5,0,7,9,10,11,12,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87838 : Forces 14 118 13 [1,3,0,5,0,7,9,10,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step133359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133360⟩, True.intro⟩, step133361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133363 : Forces 14 118 14 [1,3,0,5,0,7,9,10,11,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133364 : Forces 14 118 14 [1,3,13,5,0,7,9,10,11,0,12,6,2] [] Required := by
  refine collision 2 4 10 12 18 ?_
  decide +kernel

theorem step133365 : Forces 14 118 14 [1,3,0,5,13,7,9,10,11,0,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step133366 : Forces 14 118 14 [1,3,0,5,0,7,9,10,11,13,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step87839 : Forces 14 118 13 [1,3,0,5,0,7,9,10,11,0,12,6,2] [] Required := by
  refine splitGap ?_ step133363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133364⟩, True.intro⟩, step133365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49693 : Forces 14 118 12 [1,3,0,5,0,7,9,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step87835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87836⟩, True.intro⟩, step87837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87838⟩, step87839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87840 : Forces 14 118 13 [1,3,0,5,0,7,9,10,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87841 : Forces 14 118 13 [1,3,12,5,0,7,9,10,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step87842 : Forces 14 118 13 [1,3,0,5,12,7,9,10,0,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step133367 : Forces 14 118 14 [1,3,0,5,0,7,9,10,12,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133368 : Forces 14 118 14 [1,3,13,5,0,7,9,10,12,11,0,6,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step133369 : Forces 14 118 14 [1,3,0,5,13,7,9,10,12,11,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a46ad034518828c2),(2,p 0x6cd5a862d22c518828c2)] ?_
  decide +kernel

theorem step133370 : Forces 14 118 14 [1,3,0,5,0,7,9,10,12,11,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step87843 : Forces 14 118 13 [1,3,0,5,0,7,9,10,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step133367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133368⟩, True.intro⟩, step133369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87844 : Forces 14 118 13 [1,3,0,5,0,7,9,10,0,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e394824418820c2)] ?_
  decide +kernel

theorem step49694 : Forces 14 118 12 [1,3,0,5,0,7,9,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step87840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87841⟩, True.intro⟩, step87842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87843⟩, True.intro⟩, step87844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49695 : Forces 14 118 12 [1,3,0,5,0,7,9,10,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step26953 : Forces 14 118 11 [1,3,0,5,0,7,9,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step49690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49691⟩, True.intro⟩, step49692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step49693⟩, step49694⟩, step49695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49696 : Forces 14 118 12 [1,3,0,5,0,7,9,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49697 : Forces 14 118 12 [1,3,11,5,0,7,9,0,10,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49698 : Forces 14 118 12 [1,3,0,5,11,7,9,0,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87845 : Forces 14 118 13 [1,3,0,5,0,7,9,11,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step87846 : Forces 14 118 13 [1,3,12,5,0,7,9,11,10,0,0,6,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step87847 : Forces 14 118 13 [1,3,0,5,12,7,9,11,10,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step133371 : Forces 14 118 14 [1,3,0,5,0,7,9,11,10,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133372 : Forces 14 118 14 [1,3,13,5,0,7,9,11,10,12,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133373 : Forces 14 118 14 [1,3,0,5,13,7,9,11,10,12,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step133374 : Forces 14 118 14 [1,3,0,5,0,7,9,11,10,12,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step87848 : Forces 14 118 13 [1,3,0,5,0,7,9,11,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step133371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133372⟩, True.intro⟩, step133373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87849 : Forces 14 118 13 [1,3,0,5,0,7,9,11,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step49699 : Forces 14 118 12 [1,3,0,5,0,7,9,11,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step87845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87846⟩, True.intro⟩, step87847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87848⟩, step87849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87850 : Forces 14 118 13 [1,3,0,5,0,7,9,0,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87851 : Forces 14 118 13 [1,3,12,5,0,7,9,0,10,11,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step87852 : Forces 14 118 13 [1,3,0,5,12,7,9,0,10,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step87853 : Forces 14 118 13 [1,3,0,5,0,7,9,12,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87854 : Forces 14 118 13 [1,3,0,5,0,7,9,0,10,11,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49700 : Forces 14 118 12 [1,3,0,5,0,7,9,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step87850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87851⟩, True.intro⟩, step87852⟩, True.intro⟩, True.intro⟩, step87853⟩, True.intro⟩, True.intro⟩, step87854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87855 : Forces 14 118 13 [1,3,0,5,0,7,9,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87856 : Forces 14 118 13 [1,3,12,5,0,7,9,0,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 12 17 ?_
  decide +kernel

theorem step87857 : Forces 14 118 13 [1,3,0,5,12,7,9,0,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step133375 : Forces 14 118 14 [1,3,0,5,0,7,9,12,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step133376 : Forces 14 118 14 [1,3,13,5,0,7,9,12,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step160866 : Forces 14 118 15 [1,3,0,5,13,7,9,12,10,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step160867 : Forces 14 118 15 [1,3,14,5,13,7,9,12,10,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step160868 : Forces 14 118 15 [1,3,0,5,13,7,9,12,10,14,11,6,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step133377 : Forces 14 118 14 [1,3,0,5,13,7,9,12,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step160866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133378 : Forces 14 118 14 [1,3,0,5,0,7,9,12,10,13,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step87858 : Forces 14 118 13 [1,3,0,5,0,7,9,12,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step133375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133376⟩, True.intro⟩, step133377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87859 : Forces 14 118 13 [1,3,0,5,0,7,9,0,10,12,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49701 : Forces 14 118 12 [1,3,0,5,0,7,9,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step87855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87856⟩, True.intro⟩, step87857⟩, True.intro⟩, True.intro⟩, step87858⟩, True.intro⟩, step87859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26954 : Forces 14 118 11 [1,3,0,5,0,7,9,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step49696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49697⟩, True.intro⟩, step49698⟩, True.intro⟩, True.intro⟩, step49699⟩, True.intro⟩, step49700⟩, step49701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49702 : Forces 14 118 12 [1,3,0,5,0,7,9,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step49703 : Forces 14 118 12 [1,3,11,5,0,7,9,0,0,10,0,6,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step49704 : Forces 14 118 12 [1,3,0,5,11,7,9,0,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step87860 : Forces 14 118 13 [1,3,0,5,0,7,9,11,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step87861 : Forces 14 118 13 [1,3,12,5,0,7,9,11,0,10,0,6,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step87862 : Forces 14 118 13 [1,3,0,5,12,7,9,11,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step133379 : Forces 14 118 14 [1,3,0,5,0,7,9,11,12,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step133380 : Forces 14 118 14 [1,3,13,5,0,7,9,11,12,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 22 ?_
  decide +kernel

theorem step133381 : Forces 14 118 14 [1,3,0,5,13,7,9,11,12,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step133382 : Forces 14 118 14 [1,3,0,5,0,7,9,11,12,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step87863 : Forces 14 118 13 [1,3,0,5,0,7,9,11,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step133379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133380⟩, True.intro⟩, step133381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87864 : Forces 14 118 13 [1,3,0,5,0,7,9,11,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step49705 : Forces 14 118 12 [1,3,0,5,0,7,9,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step87860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87861⟩, True.intro⟩, step87862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87863⟩, True.intro⟩, step87864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87865 : Forces 14 118 13 [1,3,0,5,0,7,9,0,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step87866 : Forces 14 118 13 [1,3,12,5,0,7,9,0,11,10,0,6,2] [] Required := by
  refine collision 0 4 8 10 21 ?_
  decide +kernel

theorem step87867 : Forces 14 118 13 [1,3,0,5,12,7,9,0,11,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step87868 : Forces 14 118 13 [1,3,0,5,0,7,9,12,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step87869 : Forces 14 118 13 [1,3,0,5,0,7,9,0,11,10,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49706 : Forces 14 118 12 [1,3,0,5,0,7,9,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step87865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87866⟩, True.intro⟩, step87867⟩, True.intro⟩, True.intro⟩, step87868⟩, True.intro⟩, True.intro⟩, step87869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49707 : Forces 14 118 12 [1,3,0,5,0,7,9,0,0,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step26955 : Forces 14 118 11 [1,3,0,5,0,7,9,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step49702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49703⟩, True.intro⟩, step49704⟩, True.intro⟩, True.intro⟩, step49705⟩, step49706⟩, True.intro⟩, step49707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26956 : Forces 14 118 11 [1,3,0,5,0,7,9,0,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step14077 : Forces 14 118 10 [1,3,0,5,0,7,9,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step26950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26951⟩, True.intro⟩, step26952⟩, True.intro⟩, True.intro⟩, step26953⟩, step26954⟩, step26955⟩, step26956⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
