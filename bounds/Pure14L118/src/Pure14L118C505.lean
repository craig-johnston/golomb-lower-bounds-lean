import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32785 : Forces 14 118 11 [1,3,0,0,0,9,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step32786 : Forces 14 118 11 [1,3,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62214 : Forces 14 118 12 [1,3,0,10,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step62215 : Forces 14 118 12 [1,3,11,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107912 : Forces 14 118 13 [1,3,0,10,11,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107913 : Forces 14 118 13 [1,3,12,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107914 : Forces 14 118 13 [1,3,0,10,11,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step166905 : Forces 14 118 15 [1,3,0,10,11,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166906 : Forces 14 118 15 [1,3,14,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166907 : Forces 14 118 15 [1,3,0,10,11,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step182782 : Forces 14 118 17 [1,3,0,10,11,9,0,6,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step182783 : Forces 14 118 17 [1,3,16,10,11,9,0,6,12,14,8,5,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step182784 : Forces 14 118 17 [1,3,0,10,11,9,16,6,12,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step176926 : Forces 14 118 16 [1,3,0,10,11,9,0,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166908 : Forces 14 118 15 [1,3,0,10,11,9,0,6,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176926
  decide +kernel

theorem step147296 : Forces 14 118 14 [1,3,0,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166907⟩, True.intro⟩, True.intro⟩, step166908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107915 : Forces 14 118 13 [1,3,0,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147296
  decide +kernel

theorem step107916 : Forces 14 118 13 [1,3,0,10,11,9,0,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62216 : Forces 14 118 12 [1,3,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107914⟩, True.intro⟩, step107915⟩, step107916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107917 : Forces 14 118 13 [1,3,0,10,0,9,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107918 : Forces 14 118 13 [1,3,12,10,0,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166909 : Forces 14 118 15 [1,3,0,10,12,9,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166910 : Forces 14 118 15 [1,3,14,10,12,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166911 : Forces 14 118 15 [1,3,0,10,12,9,11,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166912 : Forces 14 118 15 [1,3,0,10,12,9,11,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step147297 : Forces 14 118 14 [1,3,0,10,12,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166911⟩, step166912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107919 : Forces 14 118 13 [1,3,0,10,12,9,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147297
  decide +kernel

theorem step166913 : Forces 14 118 15 [1,3,0,10,0,9,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166914 : Forces 14 118 15 [1,3,14,10,0,9,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182785 : Forces 14 118 17 [1,3,0,10,14,9,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182786 : Forces 14 118 17 [1,3,16,10,14,9,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182787 : Forces 14 118 17 [1,3,0,10,14,9,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176927 : Forces 14 118 16 [1,3,0,10,14,9,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166915 : Forces 14 118 15 [1,3,0,10,14,9,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176927
  decide +kernel

theorem step166916 : Forces 14 118 15 [1,3,0,10,0,9,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147298 : Forces 14 118 14 [1,3,0,10,0,9,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166914⟩, True.intro⟩, step166915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107920 : Forces 14 118 13 [1,3,0,10,0,9,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147298
  decide +kernel

theorem step107921 : Forces 14 118 13 [1,3,0,10,0,9,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step62217 : Forces 14 118 12 [1,3,0,10,0,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107918⟩, True.intro⟩, step107919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107920⟩, step107921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107922 : Forces 14 118 13 [1,3,0,10,0,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107923 : Forces 14 118 13 [1,3,12,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166917 : Forces 14 118 15 [1,3,0,10,12,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166918 : Forces 14 118 15 [1,3,14,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166919 : Forces 14 118 15 [1,3,0,10,12,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166920 : Forces 14 118 15 [1,3,0,10,12,9,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step147299 : Forces 14 118 14 [1,3,0,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166919⟩, True.intro⟩, True.intro⟩, step166920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107924 : Forces 14 118 13 [1,3,0,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147299
  decide +kernel

theorem step166921 : Forces 14 118 15 [1,3,0,10,0,9,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166922 : Forces 14 118 15 [1,3,14,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182788 : Forces 14 118 17 [1,3,0,10,14,9,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182789 : Forces 14 118 17 [1,3,16,10,14,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182790 : Forces 14 118 17 [1,3,0,10,14,9,12,6,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176928 : Forces 14 118 16 [1,3,0,10,14,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166923 : Forces 14 118 15 [1,3,0,10,14,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176928
  decide +kernel

theorem step166924 : Forces 14 118 15 [1,3,0,10,0,9,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147300 : Forces 14 118 14 [1,3,0,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166922⟩, True.intro⟩, step166923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107925 : Forces 14 118 13 [1,3,0,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147300
  decide +kernel

theorem step107926 : Forces 14 118 13 [1,3,0,10,0,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62218 : Forces 14 118 12 [1,3,0,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step107922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107923⟩, True.intro⟩, step107924⟩, True.intro⟩, step107925⟩, True.intro⟩, True.intro⟩, step107926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107927 : Forces 14 118 13 [1,3,0,10,0,9,0,6,0,11,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step107928 : Forces 14 118 13 [1,3,12,10,0,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166925 : Forces 14 118 15 [1,3,0,10,12,9,0,6,0,11,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166926 : Forces 14 118 15 [1,3,14,10,12,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step182791 : Forces 14 118 17 [1,3,0,10,12,9,14,6,0,11,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step182792 : Forces 14 118 17 [1,3,16,10,12,9,14,6,0,11,8,5,2] [] Required := by
  refine collision 2 4 9 13 26 ?_
  decide +kernel

theorem step182793 : Forces 14 118 17 [1,3,0,10,12,9,14,6,16,11,8,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step176929 : Forces 14 118 16 [1,3,0,10,12,9,14,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step182791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166927 : Forces 14 118 15 [1,3,0,10,12,9,14,6,0,11,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176929
  decide +kernel

theorem step166928 : Forces 14 118 15 [1,3,0,10,12,9,0,6,14,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step147301 : Forces 14 118 14 [1,3,0,10,12,9,0,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step166925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166927⟩, True.intro⟩, step166928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107929 : Forces 14 118 13 [1,3,0,10,12,9,0,6,0,11,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147301
  decide +kernel

theorem step107930 : Forces 14 118 13 [1,3,0,10,0,9,12,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step107931 : Forces 14 118 13 [1,3,0,10,0,9,0,6,12,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62219 : Forces 14 118 12 [1,3,0,10,0,9,0,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step107927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107928⟩, True.intro⟩, step107929⟩, True.intro⟩, step107930⟩, True.intro⟩, step107931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32787 : Forces 14 118 11 [1,3,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62215⟩, True.intro⟩, step62216⟩, True.intro⟩, step62217⟩, True.intro⟩, step62218⟩, step62219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62220 : Forces 14 118 12 [1,3,0,0,10,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step62221 : Forces 14 118 12 [1,3,11,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107932 : Forces 14 118 13 [1,3,0,11,10,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107933 : Forces 14 118 13 [1,3,12,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107934 : Forces 14 118 13 [1,3,0,11,10,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step166929 : Forces 14 118 15 [1,3,0,11,10,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166930 : Forces 14 118 15 [1,3,14,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182794 : Forces 14 118 17 [1,3,0,11,10,9,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182795 : Forces 14 118 17 [1,3,16,11,10,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182796 : Forces 14 118 17 [1,3,0,11,10,9,14,6,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step176930 : Forces 14 118 16 [1,3,0,11,10,9,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166931 : Forces 14 118 15 [1,3,0,11,10,9,14,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176930
  decide +kernel

theorem step182797 : Forces 14 118 17 [1,3,0,11,10,9,0,6,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step182798 : Forces 14 118 17 [1,3,16,11,10,9,0,6,12,14,8,5,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step182799 : Forces 14 118 17 [1,3,0,11,10,9,16,6,12,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step176931 : Forces 14 118 16 [1,3,0,11,10,9,0,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166932 : Forces 14 118 15 [1,3,0,11,10,9,0,6,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176931
  decide +kernel

theorem step147302 : Forces 14 118 14 [1,3,0,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166931⟩, True.intro⟩, True.intro⟩, step166932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107935 : Forces 14 118 13 [1,3,0,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147302
  decide +kernel

theorem step166933 : Forces 14 118 15 [1,3,0,11,10,9,0,6,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166934 : Forces 14 118 15 [1,3,14,11,10,9,0,6,0,12,8,5,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step166935 : Forces 14 118 15 [1,3,0,11,10,9,14,6,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step166936 : Forces 14 118 15 [1,3,0,11,10,9,0,6,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step147303 : Forces 14 118 14 [1,3,0,11,10,9,0,6,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step166933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166935⟩, True.intro⟩, step166936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107936 : Forces 14 118 13 [1,3,0,11,10,9,0,6,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147303
  decide +kernel

theorem step62222 : Forces 14 118 12 [1,3,0,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107934⟩, True.intro⟩, step107935⟩, step107936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107937 : Forces 14 118 13 [1,3,0,0,10,9,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step107938 : Forces 14 118 13 [1,3,12,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166937 : Forces 14 118 15 [1,3,0,12,10,9,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166938 : Forces 14 118 15 [1,3,14,12,10,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166939 : Forces 14 118 15 [1,3,0,12,10,9,11,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step166940 : Forces 14 118 15 [1,3,0,12,10,9,11,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step147304 : Forces 14 118 14 [1,3,0,12,10,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166939⟩, step166940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107939 : Forces 14 118 13 [1,3,0,12,10,9,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147304
  decide +kernel

theorem step107940 : Forces 14 118 13 [1,3,0,0,10,9,11,6,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step107941 : Forces 14 118 13 [1,3,0,0,10,9,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step62223 : Forces 14 118 12 [1,3,0,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107938⟩, step107939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107940⟩, step107941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107942 : Forces 14 118 13 [1,3,0,0,10,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107943 : Forces 14 118 13 [1,3,12,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166941 : Forces 14 118 15 [1,3,0,12,10,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166942 : Forces 14 118 15 [1,3,14,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166943 : Forces 14 118 15 [1,3,0,12,10,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166944 : Forces 14 118 15 [1,3,0,12,10,9,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step147305 : Forces 14 118 14 [1,3,0,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166943⟩, True.intro⟩, True.intro⟩, step166944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107944 : Forces 14 118 13 [1,3,0,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147305
  decide +kernel

theorem step166945 : Forces 14 118 15 [1,3,0,0,10,9,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166946 : Forces 14 118 15 [1,3,14,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182800 : Forces 14 118 17 [1,3,0,14,10,9,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182801 : Forces 14 118 17 [1,3,16,14,10,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step182802 : Forces 14 118 17 [1,3,0,14,10,9,12,6,11,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176932 : Forces 14 118 16 [1,3,0,14,10,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166947 : Forces 14 118 15 [1,3,0,14,10,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176932
  decide +kernel

theorem step166948 : Forces 14 118 15 [1,3,0,0,10,9,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147306 : Forces 14 118 14 [1,3,0,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166946⟩, step166947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107945 : Forces 14 118 13 [1,3,0,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147306
  decide +kernel

theorem step107946 : Forces 14 118 13 [1,3,0,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step62224 : Forces 14 118 12 [1,3,0,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step107942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107943⟩, step107944⟩, True.intro⟩, True.intro⟩, step107945⟩, True.intro⟩, True.intro⟩, step107946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62225 : Forces 14 118 12 [1,3,0,0,10,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step32788 : Forces 14 118 11 [1,3,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62221⟩, step62222⟩, True.intro⟩, True.intro⟩, step62223⟩, True.intro⟩, step62224⟩, step62225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62226 : Forces 14 118 12 [1,3,0,0,0,9,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c44f34518828c2),(2,p 0x1b54a4a04a4e3cd24418820c2),(2,p 0xaa64a503491c318818c2)] ?_
  decide +kernel

theorem step62227 : Forces 14 118 12 [1,3,11,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107947 : Forces 14 118 13 [1,3,0,11,0,9,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107948 : Forces 14 118 13 [1,3,12,11,0,9,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107949 : Forces 14 118 13 [1,3,0,11,12,9,10,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step107950 : Forces 14 118 13 [1,3,0,11,0,9,10,6,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step107951 : Forces 14 118 13 [1,3,0,11,0,9,10,6,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step62228 : Forces 14 118 12 [1,3,0,11,0,9,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107948⟩, True.intro⟩, step107949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107950⟩, step107951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62229 : Forces 14 118 12 [1,3,0,0,11,9,10,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step62230 : Forces 14 118 12 [1,3,0,0,0,9,10,6,11,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x52942c91c318818c2),(6667,p 0x294a162108)] ?_
  decide +kernel

theorem step62231 : Forces 14 118 12 [1,3,0,0,0,9,10,6,0,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step32789 : Forces 14 118 11 [1,3,0,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62227⟩, step62228⟩, step62229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62230⟩, step62231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62232 : Forces 14 118 12 [1,3,0,0,0,9,0,6,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62233 : Forces 14 118 12 [1,3,11,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107952 : Forces 14 118 13 [1,3,0,11,0,9,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107953 : Forces 14 118 13 [1,3,12,11,0,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166949 : Forces 14 118 15 [1,3,0,11,12,9,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166950 : Forces 14 118 15 [1,3,14,11,12,9,0,6,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step166951 : Forces 14 118 15 [1,3,0,11,12,9,14,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step166952 : Forces 14 118 15 [1,3,0,11,12,9,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step147307 : Forces 14 118 14 [1,3,0,11,12,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166951⟩, True.intro⟩, True.intro⟩, step166952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107954 : Forces 14 118 13 [1,3,0,11,12,9,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147307
  decide +kernel

theorem step166953 : Forces 14 118 15 [1,3,0,11,0,9,12,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166954 : Forces 14 118 15 [1,3,14,11,0,9,12,6,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step185604 : Forces 14 118 18 [1,3,0,11,14,9,12,6,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185605 : Forces 14 118 18 [1,3,17,11,14,9,12,6,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step185606 : Forces 14 118 18 [1,3,0,11,14,9,12,6,10,17,8,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step182803 : Forces 14 118 17 [1,3,0,11,14,9,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step185604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176933 : Forces 14 118 16 [1,3,0,11,14,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182803
  decide +kernel

theorem step166955 : Forces 14 118 15 [1,3,0,11,14,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176933
  decide +kernel

theorem step166956 : Forces 14 118 15 [1,3,0,11,0,9,12,6,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step147308 : Forces 14 118 14 [1,3,0,11,0,9,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166954⟩, True.intro⟩, step166955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107955 : Forces 14 118 13 [1,3,0,11,0,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147308
  decide +kernel

theorem step107956 : Forces 14 118 13 [1,3,0,11,0,9,0,6,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62234 : Forces 14 118 12 [1,3,0,11,0,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step107952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107953⟩, True.intro⟩, step107954⟩, True.intro⟩, step107955⟩, True.intro⟩, True.intro⟩, step107956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107957 : Forces 14 118 13 [1,3,0,0,11,9,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107958 : Forces 14 118 13 [1,3,12,0,11,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166957 : Forces 14 118 15 [1,3,0,12,11,9,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166958 : Forces 14 118 15 [1,3,14,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step166959 : Forces 14 118 15 [1,3,0,12,11,9,14,6,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step166960 : Forces 14 118 15 [1,3,0,12,11,9,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step147309 : Forces 14 118 14 [1,3,0,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166959⟩, True.intro⟩, True.intro⟩, step166960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107959 : Forces 14 118 13 [1,3,0,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147309
  decide +kernel

theorem step166961 : Forces 14 118 15 [1,3,0,0,11,9,12,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166962 : Forces 14 118 15 [1,3,14,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step185607 : Forces 14 118 18 [1,3,0,14,11,9,12,6,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185608 : Forces 14 118 18 [1,3,17,14,11,9,12,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step185609 : Forces 14 118 18 [1,3,0,14,11,9,12,6,10,17,8,5,2] [] Required := by
  refine collision 4 7 9 13 32 ?_
  decide +kernel

theorem step182804 : Forces 14 118 17 [1,3,0,14,11,9,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step185607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176934 : Forces 14 118 16 [1,3,0,14,11,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182804
  decide +kernel

theorem step166963 : Forces 14 118 15 [1,3,0,14,11,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176934
  decide +kernel

theorem step166964 : Forces 14 118 15 [1,3,0,0,11,9,12,6,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step147310 : Forces 14 118 14 [1,3,0,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166962⟩, step166963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107960 : Forces 14 118 13 [1,3,0,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147310
  decide +kernel

theorem step107961 : Forces 14 118 13 [1,3,0,0,11,9,0,6,10,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62235 : Forces 14 118 12 [1,3,0,0,11,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step107957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107958⟩, step107959⟩, True.intro⟩, True.intro⟩, step107960⟩, True.intro⟩, True.intro⟩, step107961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62236 : Forces 14 118 12 [1,3,0,0,0,9,11,6,10,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x52942c91c318818c2),(6667,p 0x294a162108)] ?_
  decide +kernel

theorem step62237 : Forces 14 118 12 [1,3,0,0,0,9,0,6,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32790 : Forces 14 118 11 [1,3,0,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step62232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62233⟩, step62234⟩, step62235⟩, True.intro⟩, step62236⟩, True.intro⟩, True.intro⟩, step62237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32791 : Forces 14 118 11 [1,3,0,0,0,9,0,6,0,10,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x1729282641cc3cd24418820c2),(1,p 0x1525282239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step17532 : Forces 14 118 10 [1,3,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32786⟩, step32787⟩, step32788⟩, True.intro⟩, step32789⟩, True.intro⟩, step32790⟩, step32791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17533 : Forces 14 118 10 [1,3,0,0,0,0,9,6,0,0,8,5,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step17534 : Forces 14 118 10 [1,3,0,0,0,0,0,6,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step17535 : Forces 14 118 10 [1,3,0,0,0,0,0,6,0,9,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step8406 : Forces 14 118 9 [1,3,0,0,0,0,0,0,6,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

theorem step8407 : Forces 14 118 9 [1,3,8,0,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca52889e6962108)] ?_
  decide +kernel

theorem step17536 : Forces 14 118 10 [1,3,0,8,0,0,0,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17537 : Forces 14 118 10 [1,3,9,8,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5249a279a2948)] ?_
  decide +kernel

theorem step32792 : Forces 14 118 11 [1,3,0,8,9,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step32793 : Forces 14 118 11 [1,3,10,8,9,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step62238 : Forces 14 118 12 [1,3,0,8,9,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step62239 : Forces 14 118 12 [1,3,11,8,9,10,0,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step107962 : Forces 14 118 13 [1,3,0,8,9,10,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step107963 : Forces 14 118 13 [1,3,12,8,9,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step147311 : Forces 14 118 14 [1,3,0,8,9,10,11,12,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147312 : Forces 14 118 14 [1,3,13,8,9,10,11,12,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step147313 : Forces 14 118 14 [1,3,0,8,9,10,11,12,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step147314 : Forces 14 118 14 [1,3,0,8,9,10,11,12,6,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step107964 : Forces 14 118 13 [1,3,0,8,9,10,11,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147313⟩, step147314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107965 : Forces 14 118 13 [1,3,0,8,9,10,11,0,6,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step107966 : Forces 14 118 13 [1,3,0,8,9,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62240 : Forces 14 118 12 [1,3,0,8,9,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step107962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107964⟩, True.intro⟩, step107965⟩, step107966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62241 : Forces 14 118 12 [1,3,0,8,9,10,0,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step62242 : Forces 14 118 12 [1,3,0,8,9,10,0,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step107967 : Forces 14 118 13 [1,3,0,8,9,10,0,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step107968 : Forces 14 118 13 [1,3,12,8,9,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147315 : Forces 14 118 14 [1,3,0,8,9,10,12,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147316 : Forces 14 118 14 [1,3,13,8,9,10,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147317 : Forces 14 118 14 [1,3,0,8,9,10,12,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147318 : Forces 14 118 14 [1,3,0,8,9,10,12,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step107969 : Forces 14 118 13 [1,3,0,8,9,10,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147317⟩, True.intro⟩, step147318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107970 : Forces 14 118 13 [1,3,0,8,9,10,0,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step107971 : Forces 14 118 13 [1,3,0,8,9,10,0,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62243 : Forces 14 118 12 [1,3,0,8,9,10,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step107967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107969⟩, step107970⟩, True.intro⟩, step107971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32794 : Forces 14 118 11 [1,3,0,8,9,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62240⟩, step62241⟩, True.intro⟩, step62242⟩, step62243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62244 : Forces 14 118 12 [1,3,0,8,9,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62245 : Forces 14 118 12 [1,3,11,8,9,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step107972 : Forces 14 118 13 [1,3,0,8,9,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step107973 : Forces 14 118 13 [1,3,12,8,9,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step107974 : Forces 14 118 13 [1,3,0,8,9,11,10,12,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step107975 : Forces 14 118 13 [1,3,0,8,9,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step107976 : Forces 14 118 13 [1,3,0,8,9,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step62246 : Forces 14 118 12 [1,3,0,8,9,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step107972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107974⟩, True.intro⟩, step107975⟩, step107976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62247 : Forces 14 118 12 [1,3,0,8,9,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step62248 : Forces 14 118 12 [1,3,0,8,9,0,10,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step107977 : Forces 14 118 13 [1,3,0,8,9,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step107978 : Forces 14 118 13 [1,3,12,8,9,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147319 : Forces 14 118 14 [1,3,0,8,9,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147320 : Forces 14 118 14 [1,3,13,8,9,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147321 : Forces 14 118 14 [1,3,0,8,9,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step147322 : Forces 14 118 14 [1,3,0,8,9,12,10,0,6,13,11,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step107979 : Forces 14 118 13 [1,3,0,8,9,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147321⟩, True.intro⟩, step147322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107980 : Forces 14 118 13 [1,3,0,8,9,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step107981 : Forces 14 118 13 [1,3,0,8,9,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62249 : Forces 14 118 12 [1,3,0,8,9,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step107977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107978⟩, True.intro⟩, True.intro⟩, step107979⟩, True.intro⟩, step107980⟩, True.intro⟩, step107981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32795 : Forces 14 118 11 [1,3,0,8,9,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62245⟩, True.intro⟩, True.intro⟩, step62246⟩, True.intro⟩, step62247⟩, True.intro⟩, step62248⟩, step62249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62250 : Forces 14 118 12 [1,3,0,8,9,0,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step62251 : Forces 14 118 12 [1,3,11,8,9,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step107982 : Forces 14 118 13 [1,3,0,8,9,11,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step107983 : Forces 14 118 13 [1,3,12,8,9,11,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107984 : Forces 14 118 13 [1,3,0,8,9,11,12,10,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step107985 : Forces 14 118 13 [1,3,0,8,9,11,0,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step107986 : Forces 14 118 13 [1,3,0,8,9,11,0,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step62252 : Forces 14 118 12 [1,3,0,8,9,11,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step107982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107984⟩, True.intro⟩, True.intro⟩, step107985⟩, step107986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107987 : Forces 14 118 13 [1,3,0,8,9,0,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107988 : Forces 14 118 13 [1,3,12,8,9,0,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107989 : Forces 14 118 13 [1,3,0,8,9,12,11,10,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step107990 : Forces 14 118 13 [1,3,0,8,9,0,11,10,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step107991 : Forces 14 118 13 [1,3,0,8,9,0,11,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step62253 : Forces 14 118 12 [1,3,0,8,9,0,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step107987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107988⟩, True.intro⟩, True.intro⟩, step107989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107990⟩, step107991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62254 : Forces 14 118 12 [1,3,0,8,9,0,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step62255 : Forces 14 118 12 [1,3,0,8,9,0,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32796 : Forces 14 118 11 [1,3,0,8,9,0,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62251⟩, True.intro⟩, True.intro⟩, step62252⟩, step62253⟩, True.intro⟩, True.intro⟩, step62254⟩, step62255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32797 : Forces 14 118 11 [1,3,0,8,9,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step32798 : Forces 14 118 11 [1,3,0,8,9,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17538 : Forces 14 118 10 [1,3,0,8,9,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32793⟩, True.intro⟩, True.intro⟩, step32794⟩, step32795⟩, step32796⟩, True.intro⟩, step32797⟩, step32798⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
