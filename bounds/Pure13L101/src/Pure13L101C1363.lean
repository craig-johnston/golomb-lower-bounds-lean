import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81597 : Forces 13 101 10 [1,4,0,0,0,0,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step81598 : Forces 13 101 10 [1,4,9,0,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step142398 : Forces 13 101 11 [1,4,0,9,0,0,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step142399 : Forces 13 101 11 [1,4,10,9,0,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220551 : Forces 13 101 12 [1,4,0,9,10,0,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220552 : Forces 13 101 12 [1,4,11,9,10,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313857 : Forces 13 101 13 [1,4,0,9,10,11,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313858 : Forces 13 101 13 [1,4,12,9,10,11,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step313859 : Forces 13 101 13 [1,4,0,9,10,11,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313860 : Forces 13 101 13 [1,4,0,9,10,11,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220553 : Forces 13 101 12 [1,4,0,9,10,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313859⟩, True.intro⟩, step313860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313861 : Forces 13 101 13 [1,4,0,9,10,0,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313862 : Forces 13 101 13 [1,4,12,9,10,0,11,3,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step447635 : Forces 13 101 17 [1,4,0,9,10,12,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450074 : Forces 13 101 18 [1,4,16,9,10,12,11,3,0,7,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450075 : Forces 13 101 18 [1,4,16,9,10,12,11,3,17,7,6,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step447636 : Forces 13 101 17 [1,4,16,9,10,12,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step450074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447637 : Forces 13 101 17 [1,4,0,9,10,12,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step440227 : Forces 13 101 16 [1,4,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422270 : Forces 13 101 15 [1,4,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440227
  decide +kernel

theorem step384496 : Forces 13 101 14 [1,4,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step422270
  decide +kernel

theorem step313863 : Forces 13 101 13 [1,4,0,9,10,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384496
  decide +kernel

theorem step313864 : Forces 13 101 13 [1,4,0,9,10,0,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220554 : Forces 13 101 12 [1,4,0,9,10,0,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313862⟩, True.intro⟩, True.intro⟩, step313863⟩, True.intro⟩, True.intro⟩, step313864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220555 : Forces 13 101 12 [1,4,0,9,10,0,0,3,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step142400 : Forces 13 101 11 [1,4,0,9,10,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220552⟩, True.intro⟩, True.intro⟩, step220553⟩, step220554⟩, True.intro⟩, step220555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220556 : Forces 13 101 12 [1,4,0,9,0,10,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220557 : Forces 13 101 12 [1,4,11,9,0,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313865 : Forces 13 101 13 [1,4,0,9,11,10,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step313866 : Forces 13 101 13 [1,4,12,9,11,10,0,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step313867 : Forces 13 101 13 [1,4,0,9,11,10,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313868 : Forces 13 101 13 [1,4,0,9,11,10,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220558 : Forces 13 101 12 [1,4,0,9,11,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313867⟩, True.intro⟩, step313868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313869 : Forces 13 101 13 [1,4,0,9,0,10,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313870 : Forces 13 101 13 [1,4,12,9,0,10,11,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step313871 : Forces 13 101 13 [1,4,0,9,12,10,11,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step313872 : Forces 13 101 13 [1,4,0,9,0,10,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220559 : Forces 13 101 12 [1,4,0,9,0,10,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313870⟩, True.intro⟩, step313871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220560 : Forces 13 101 12 [1,4,0,9,0,10,0,3,11,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step142401 : Forces 13 101 11 [1,4,0,9,0,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220557⟩, True.intro⟩, step220558⟩, True.intro⟩, step220559⟩, True.intro⟩, step220560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142402 : Forces 13 101 11 [1,4,0,9,0,0,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142403 : Forces 13 101 11 [1,4,0,9,0,0,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81599 : Forces 13 101 10 [1,4,0,9,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142399⟩, True.intro⟩, step142400⟩, step142401⟩, step142402⟩, True.intro⟩, step142403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142404 : Forces 13 101 11 [1,4,0,0,9,0,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step142405 : Forces 13 101 11 [1,4,10,0,9,0,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220561 : Forces 13 101 12 [1,4,0,10,9,0,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step220562 : Forces 13 101 12 [1,4,11,10,9,0,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313873 : Forces 13 101 13 [1,4,0,10,9,11,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422271 : Forces 13 101 15 [1,4,12,10,9,11,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422272 : Forces 13 101 15 [1,4,12,10,9,11,14,3,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422273 : Forces 13 101 15 [1,4,12,10,9,11,0,3,14,7,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step384497 : Forces 13 101 14 [1,4,12,10,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422272⟩, True.intro⟩, step422273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313874 : Forces 13 101 13 [1,4,12,10,9,11,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384497
  decide +kernel

theorem step313875 : Forces 13 101 13 [1,4,0,10,9,11,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313876 : Forces 13 101 13 [1,4,0,10,9,11,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220563 : Forces 13 101 12 [1,4,0,10,9,11,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313875⟩, True.intro⟩, step313876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313877 : Forces 13 101 13 [1,4,0,10,9,0,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step313878 : Forces 13 101 13 [1,4,12,10,9,0,11,3,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step447638 : Forces 13 101 17 [1,4,0,10,9,12,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447639 : Forces 13 101 17 [1,4,16,10,9,12,11,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step447640 : Forces 13 101 17 [1,4,0,10,9,12,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step440228 : Forces 13 101 16 [1,4,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422274 : Forces 13 101 15 [1,4,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440228
  decide +kernel

theorem step384498 : Forces 13 101 14 [1,4,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step422274
  decide +kernel

theorem step313879 : Forces 13 101 13 [1,4,0,10,9,12,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384498
  decide +kernel

theorem step313880 : Forces 13 101 13 [1,4,0,10,9,0,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220564 : Forces 13 101 12 [1,4,0,10,9,0,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313878⟩, True.intro⟩, True.intro⟩, step313879⟩, True.intro⟩, True.intro⟩, step313880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220565 : Forces 13 101 12 [1,4,0,10,9,0,0,3,11,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x1544831431882c518828c2),(556,p 0x89a318a)] ?_
  decide +kernel

theorem step142406 : Forces 13 101 11 [1,4,0,10,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220562⟩, True.intro⟩, True.intro⟩, step220563⟩, step220564⟩, True.intro⟩, step220565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220566 : Forces 13 101 12 [1,4,0,0,9,10,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220567 : Forces 13 101 12 [1,4,11,0,9,10,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313881 : Forces 13 101 13 [1,4,0,11,9,10,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422275 : Forces 13 101 15 [1,4,12,11,9,10,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422276 : Forces 13 101 15 [1,4,12,11,9,10,14,3,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422277 : Forces 13 101 15 [1,4,12,11,9,10,0,3,14,7,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step384499 : Forces 13 101 14 [1,4,12,11,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422276⟩, True.intro⟩, step422277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313882 : Forces 13 101 13 [1,4,12,11,9,10,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384499
  decide +kernel

theorem step313883 : Forces 13 101 13 [1,4,0,11,9,10,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313884 : Forces 13 101 13 [1,4,0,11,9,10,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220568 : Forces 13 101 12 [1,4,0,11,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313883⟩, True.intro⟩, step313884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313885 : Forces 13 101 13 [1,4,0,0,9,10,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313886 : Forces 13 101 13 [1,4,12,0,9,10,11,3,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x4c94a02908),(1667,p 0x4c94a02108)] ?_
  decide +kernel

theorem step313887 : Forces 13 101 13 [1,4,0,12,9,10,11,3,0,7,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step313888 : Forces 13 101 13 [1,4,0,0,9,10,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220569 : Forces 13 101 12 [1,4,0,0,9,10,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313886⟩, step313887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220570 : Forces 13 101 12 [1,4,0,0,9,10,0,3,11,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e610728f2c518820c2),(588,p 0x1120e60e728d24418820c2),(589,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step142407 : Forces 13 101 11 [1,4,0,0,9,10,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220567⟩, step220568⟩, True.intro⟩, True.intro⟩, step220569⟩, True.intro⟩, step220570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142408 : Forces 13 101 11 [1,4,0,0,9,0,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142409 : Forces 13 101 11 [1,4,0,0,9,0,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81600 : Forces 13 101 10 [1,4,0,0,9,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142405⟩, step142406⟩, True.intro⟩, step142407⟩, step142408⟩, True.intro⟩, step142409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142410 : Forces 13 101 11 [1,4,0,0,0,9,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step142411 : Forces 13 101 11 [1,4,10,0,0,9,0,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220571 : Forces 13 101 12 [1,4,0,10,0,9,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step220572 : Forces 13 101 12 [1,4,11,10,0,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313889 : Forces 13 101 13 [1,4,0,10,11,9,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422278 : Forces 13 101 15 [1,4,12,10,11,9,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422279 : Forces 13 101 15 [1,4,12,10,11,9,14,3,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422280 : Forces 13 101 15 [1,4,12,10,11,9,0,3,14,7,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step384500 : Forces 13 101 14 [1,4,12,10,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422279⟩, True.intro⟩, step422280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313890 : Forces 13 101 13 [1,4,12,10,11,9,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384500
  decide +kernel

theorem step313891 : Forces 13 101 13 [1,4,0,10,11,9,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313892 : Forces 13 101 13 [1,4,0,10,11,9,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220573 : Forces 13 101 12 [1,4,0,10,11,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313891⟩, True.intro⟩, step313892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313893 : Forces 13 101 13 [1,4,0,10,0,9,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step313894 : Forces 13 101 13 [1,4,12,10,0,9,11,3,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step447641 : Forces 13 101 17 [1,4,0,10,12,9,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447642 : Forces 13 101 17 [1,4,16,10,12,9,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447643 : Forces 13 101 17 [1,4,0,10,12,9,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step440229 : Forces 13 101 16 [1,4,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422281 : Forces 13 101 15 [1,4,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440229
  decide +kernel

theorem step384501 : Forces 13 101 14 [1,4,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step422281
  decide +kernel

theorem step313895 : Forces 13 101 13 [1,4,0,10,12,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384501
  decide +kernel

theorem step313896 : Forces 13 101 13 [1,4,0,10,0,9,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220574 : Forces 13 101 12 [1,4,0,10,0,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313894⟩, True.intro⟩, step313895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220575 : Forces 13 101 12 [1,4,0,10,0,9,0,3,11,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e62239482c518820c2),(588,p 0x1120e61e314824418820c2),(589,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step142412 : Forces 13 101 11 [1,4,0,10,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220572⟩, True.intro⟩, step220573⟩, True.intro⟩, step220574⟩, True.intro⟩, step220575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220576 : Forces 13 101 12 [1,4,0,0,10,9,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step220577 : Forces 13 101 12 [1,4,11,0,10,9,0,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step313897 : Forces 13 101 13 [1,4,0,11,10,9,0,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422282 : Forces 13 101 15 [1,4,12,11,10,9,0,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422283 : Forces 13 101 15 [1,4,12,11,10,9,14,3,0,7,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step422284 : Forces 13 101 15 [1,4,12,11,10,9,0,3,14,7,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step384502 : Forces 13 101 14 [1,4,12,11,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422283⟩, True.intro⟩, step422284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313898 : Forces 13 101 13 [1,4,12,11,10,9,0,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384502
  decide +kernel

theorem step313899 : Forces 13 101 13 [1,4,0,11,10,9,12,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step313900 : Forces 13 101 13 [1,4,0,11,10,9,0,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220578 : Forces 13 101 12 [1,4,0,11,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313899⟩, True.intro⟩, step313900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313901 : Forces 13 101 13 [1,4,0,0,10,9,11,3,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step313902 : Forces 13 101 13 [1,4,12,0,10,9,11,3,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x4c94a02908),(1667,p 0x4c94a02108)] ?_
  decide +kernel

theorem step447644 : Forces 13 101 17 [1,4,0,12,10,9,11,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447645 : Forces 13 101 17 [1,4,16,12,10,9,11,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447646 : Forces 13 101 17 [1,4,0,12,10,9,11,3,16,7,6,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step440230 : Forces 13 101 16 [1,4,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422285 : Forces 13 101 15 [1,4,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440230
  decide +kernel

theorem step384503 : Forces 13 101 14 [1,4,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step422285
  decide +kernel

theorem step313903 : Forces 13 101 13 [1,4,0,12,10,9,11,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384503
  decide +kernel

theorem step313904 : Forces 13 101 13 [1,4,0,0,10,9,11,3,12,7,6,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step220579 : Forces 13 101 12 [1,4,0,0,10,9,11,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step313901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313902⟩, step313903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220580 : Forces 13 101 12 [1,4,0,0,10,9,0,3,11,7,6,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e610728f2c518820c2),(588,p 0x1120e60e728d24418820c2),(589,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step142413 : Forces 13 101 11 [1,4,0,0,10,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220577⟩, step220578⟩, True.intro⟩, True.intro⟩, step220579⟩, True.intro⟩, step220580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142414 : Forces 13 101 11 [1,4,0,0,0,9,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step142415 : Forces 13 101 11 [1,4,0,0,0,9,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81601 : Forces 13 101 10 [1,4,0,0,0,9,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142411⟩, step142412⟩, step142413⟩, True.intro⟩, step142414⟩, True.intro⟩, step142415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142416 : Forces 13 101 11 [1,4,0,0,0,0,9,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step142417 : Forces 13 101 11 [1,4,10,0,0,0,9,3,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step220581 : Forces 13 101 12 [1,4,0,10,0,0,9,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step220582 : Forces 13 101 12 [1,4,11,10,0,0,9,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step422286 : Forces 13 101 15 [1,4,0,10,11,0,9,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447647 : Forces 13 101 17 [1,4,14,10,11,0,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447648 : Forces 13 101 17 [1,4,14,10,11,16,9,3,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step447649 : Forces 13 101 17 [1,4,14,10,11,0,9,3,16,7,6,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step440231 : Forces 13 101 16 [1,4,14,10,11,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447648⟩, True.intro⟩, True.intro⟩, step447649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422287 : Forces 13 101 15 [1,4,14,10,11,0,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440231
  decide +kernel

theorem step447650 : Forces 13 101 17 [1,4,0,10,11,14,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447651 : Forces 13 101 17 [1,4,16,10,11,14,9,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step447652 : Forces 13 101 17 [1,4,0,10,11,14,9,3,16,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step440232 : Forces 13 101 16 [1,4,0,10,11,14,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422288 : Forces 13 101 15 [1,4,0,10,11,14,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440232
  decide +kernel

theorem step422289 : Forces 13 101 15 [1,4,0,10,11,0,9,3,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step384504 : Forces 13 101 14 [1,4,0,10,11,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422287⟩, True.intro⟩, True.intro⟩, step422288⟩, True.intro⟩, True.intro⟩, step422289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313905 : Forces 13 101 13 [1,4,0,10,11,0,9,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384504
  decide +kernel

theorem step220583 : Forces 13 101 12 [1,4,0,10,11,0,9,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step313905
  decide +kernel

theorem step422290 : Forces 13 101 15 [1,4,0,10,0,11,9,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422291 : Forces 13 101 15 [1,4,14,10,0,11,9,3,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step447653 : Forces 13 101 17 [1,4,0,10,14,11,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447654 : Forces 13 101 17 [1,4,16,10,14,11,9,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447655 : Forces 13 101 17 [1,4,0,10,14,11,9,3,16,7,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step440233 : Forces 13 101 16 [1,4,0,10,14,11,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422292 : Forces 13 101 15 [1,4,0,10,14,11,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440233
  decide +kernel

theorem step422293 : Forces 13 101 15 [1,4,0,10,0,11,9,3,14,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step384505 : Forces 13 101 14 [1,4,0,10,0,11,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422291⟩, True.intro⟩, step422292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313906 : Forces 13 101 13 [1,4,0,10,0,11,9,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384505
  decide +kernel

theorem step220584 : Forces 13 101 12 [1,4,0,10,0,11,9,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step313906
  decide +kernel

theorem step220585 : Forces 13 101 12 [1,4,0,10,0,0,9,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step142418 : Forces 13 101 11 [1,4,0,10,0,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220582⟩, True.intro⟩, step220583⟩, step220584⟩, True.intro⟩, True.intro⟩, step220585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220586 : Forces 13 101 12 [1,4,0,0,10,0,9,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step220587 : Forces 13 101 12 [1,4,11,0,10,0,9,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step422294 : Forces 13 101 15 [1,4,0,11,10,0,9,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447656 : Forces 13 101 17 [1,4,14,11,10,0,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447657 : Forces 13 101 17 [1,4,14,11,10,16,9,3,0,7,6,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step447658 : Forces 13 101 17 [1,4,14,11,10,0,9,3,16,7,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step440234 : Forces 13 101 16 [1,4,14,11,10,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447657⟩, True.intro⟩, True.intro⟩, step447658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422295 : Forces 13 101 15 [1,4,14,11,10,0,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440234
  decide +kernel

theorem step447659 : Forces 13 101 17 [1,4,0,11,10,14,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447660 : Forces 13 101 17 [1,4,16,11,10,14,9,3,0,7,6,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step447661 : Forces 13 101 17 [1,4,0,11,10,14,9,3,16,7,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step440235 : Forces 13 101 16 [1,4,0,11,10,14,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422296 : Forces 13 101 15 [1,4,0,11,10,14,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440235
  decide +kernel

theorem step422297 : Forces 13 101 15 [1,4,0,11,10,0,9,3,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step384506 : Forces 13 101 14 [1,4,0,11,10,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422295⟩, True.intro⟩, True.intro⟩, step422296⟩, True.intro⟩, True.intro⟩, step422297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313907 : Forces 13 101 13 [1,4,0,11,10,0,9,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384506
  decide +kernel

theorem step220588 : Forces 13 101 12 [1,4,0,11,10,0,9,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step313907
  decide +kernel

theorem step422298 : Forces 13 101 15 [1,4,0,0,10,11,9,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step422299 : Forces 13 101 15 [1,4,14,0,10,11,9,3,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step447662 : Forces 13 101 17 [1,4,0,14,10,11,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447663 : Forces 13 101 17 [1,4,16,14,10,11,9,3,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step447664 : Forces 13 101 17 [1,4,0,14,10,11,9,3,16,7,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step440236 : Forces 13 101 16 [1,4,0,14,10,11,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422300 : Forces 13 101 15 [1,4,0,14,10,11,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440236
  decide +kernel

theorem step422301 : Forces 13 101 15 [1,4,0,0,10,11,9,3,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step384507 : Forces 13 101 14 [1,4,0,0,10,11,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422299⟩, step422300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313908 : Forces 13 101 13 [1,4,0,0,10,11,9,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384507
  decide +kernel

theorem step220589 : Forces 13 101 12 [1,4,0,0,10,11,9,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step313908
  decide +kernel

theorem step220590 : Forces 13 101 12 [1,4,0,0,10,0,9,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step142419 : Forces 13 101 11 [1,4,0,0,10,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220587⟩, step220588⟩, True.intro⟩, step220589⟩, True.intro⟩, True.intro⟩, step220590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220591 : Forces 13 101 12 [1,4,0,0,0,10,9,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step220592 : Forces 13 101 12 [1,4,11,0,0,10,9,3,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step422302 : Forces 13 101 15 [1,4,0,11,0,10,9,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422303 : Forces 13 101 15 [1,4,14,11,0,10,9,3,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step447665 : Forces 13 101 17 [1,4,0,11,14,10,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450076 : Forces 13 101 18 [1,4,16,11,14,10,9,3,0,7,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450077 : Forces 13 101 18 [1,4,16,11,14,10,9,3,17,7,6,2] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step447666 : Forces 13 101 17 [1,4,16,11,14,10,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step450076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447667 : Forces 13 101 17 [1,4,0,11,14,10,9,3,16,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step440237 : Forces 13 101 16 [1,4,0,11,14,10,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422304 : Forces 13 101 15 [1,4,0,11,14,10,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440237
  decide +kernel

theorem step422305 : Forces 13 101 15 [1,4,0,11,0,10,9,3,14,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step384508 : Forces 13 101 14 [1,4,0,11,0,10,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422303⟩, True.intro⟩, step422304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313909 : Forces 13 101 13 [1,4,0,11,0,10,9,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384508
  decide +kernel

theorem step220593 : Forces 13 101 12 [1,4,0,11,0,10,9,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step313909
  decide +kernel

theorem step422306 : Forces 13 101 15 [1,4,0,0,11,10,9,3,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step422307 : Forces 13 101 15 [1,4,14,0,11,10,9,3,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step447668 : Forces 13 101 17 [1,4,0,14,11,10,9,3,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447669 : Forces 13 101 17 [1,4,16,14,11,10,9,3,0,7,6,2] [] Required := by
  refine collision 2 4 4 7 30 ?_
  decide +kernel

theorem step447670 : Forces 13 101 17 [1,4,0,14,11,10,9,3,16,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step440238 : Forces 13 101 16 [1,4,0,14,11,10,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step447668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422308 : Forces 13 101 15 [1,4,0,14,11,10,9,3,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step440238
  decide +kernel

theorem step422309 : Forces 13 101 15 [1,4,0,0,11,10,9,3,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step384509 : Forces 13 101 14 [1,4,0,0,11,10,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step422306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422307⟩, step422308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313910 : Forces 13 101 13 [1,4,0,0,11,10,9,3,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step384509
  decide +kernel

theorem step220594 : Forces 13 101 12 [1,4,0,0,11,10,9,3,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step313910
  decide +kernel

theorem step220595 : Forces 13 101 12 [1,4,0,0,0,10,9,3,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step142420 : Forces 13 101 11 [1,4,0,0,0,10,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step220591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220592⟩, step220593⟩, step220594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142421 : Forces 13 101 11 [1,4,0,0,0,0,9,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step81602 : Forces 13 101 10 [1,4,0,0,0,0,9,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step142416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142417⟩, step142418⟩, step142419⟩, step142420⟩, True.intro⟩, True.intro⟩, step142421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81603 : Forces 13 101 10 [1,4,0,0,0,0,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step38952 : Forces 13 101 9 [1,4,0,0,0,0,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step81597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81598⟩, step81599⟩, step81600⟩, step81601⟩, step81602⟩, True.intro⟩, step81603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17465 : Forces 13 101 8 [1,4,0,0,0,0,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step38952
  decide +kernel

theorem step3126 : Forces 13 101 6 [1,0,4,0,0,0,0,3,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f1483162882),(1,p 0x32cb24a504d13cd1083122082),(1,p 0xcb299294113cd14840e1882)] ?_
  decide +kernel

end Pure13L101
