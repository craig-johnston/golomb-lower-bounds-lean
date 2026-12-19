import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step125088 : Forces 13 101 11 [1,3,0,7,5,0,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step125089 : Forces 13 101 11 [1,3,10,7,5,0,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step125090 : Forces 13 101 11 [1,3,0,7,5,10,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step198925 : Forces 13 101 12 [1,3,0,7,5,0,10,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198926 : Forces 13 101 12 [1,3,11,7,5,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step368495 : Forces 13 101 14 [1,3,0,7,5,11,10,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step368496 : Forces 13 101 14 [1,3,13,7,5,11,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368497 : Forces 13 101 14 [1,3,0,7,5,11,10,13,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step413907 : Forces 13 101 15 [1,3,0,7,5,11,10,0,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413908 : Forces 13 101 15 [1,3,14,7,5,11,10,0,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450599 : Forces 13 101 19 [1,3,0,7,5,11,10,14,13,9,6,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450600 : Forces 13 101 19 [1,3,18,7,5,11,10,14,13,9,6,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step449629 : Forces 13 101 18 [1,3,0,7,5,11,10,14,13,9,6,2] [] Required := by
  refine splitGap ?_ step450599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445892 : Forces 13 101 17 [1,3,0,7,5,11,10,14,13,9,6,2] [] Required := by
  refine advance 9 12 ?_ step449629
  decide +kernel

theorem step436316 : Forces 13 101 16 [1,3,0,7,5,11,10,14,13,9,6,2] [] Required := by
  refine advance 4 6 ?_ step445892
  decide +kernel

theorem step413909 : Forces 13 101 15 [1,3,0,7,5,11,10,14,13,9,6,2] [] Required := by
  refine advance 9 11 ?_ step436316
  decide +kernel

theorem step368498 : Forces 13 101 14 [1,3,0,7,5,11,10,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step413907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288724 : Forces 13 101 13 [1,3,0,7,5,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step368495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368497⟩, step368498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198927 : Forces 13 101 12 [1,3,0,7,5,11,10,0,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288724
  decide +kernel

theorem step368499 : Forces 13 101 14 [1,3,0,7,5,0,10,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368500 : Forces 13 101 14 [1,3,13,7,5,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413910 : Forces 13 101 15 [1,3,0,7,5,13,10,11,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413911 : Forces 13 101 15 [1,3,14,7,5,13,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413912 : Forces 13 101 15 [1,3,0,7,5,13,10,11,14,9,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step368501 : Forces 13 101 14 [1,3,0,7,5,13,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step413910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413913 : Forces 13 101 15 [1,3,0,7,5,0,10,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413914 : Forces 13 101 15 [1,3,14,7,5,0,10,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413915 : Forces 13 101 15 [1,3,0,7,5,14,10,11,13,9,6,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step368502 : Forces 13 101 14 [1,3,0,7,5,0,10,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step413913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413914⟩, True.intro⟩, True.intro⟩, step413915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288725 : Forces 13 101 13 [1,3,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step368499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368500⟩, True.intro⟩, True.intro⟩, step368501⟩, True.intro⟩, True.intro⟩, step368502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198928 : Forces 13 101 12 [1,3,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288725
  decide +kernel

theorem step368503 : Forces 13 101 14 [1,3,0,7,5,0,10,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368504 : Forces 13 101 14 [1,3,13,7,5,0,10,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368505 : Forces 13 101 14 [1,3,0,7,5,13,10,0,11,9,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step413916 : Forces 13 101 15 [1,3,0,7,5,0,10,13,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413917 : Forces 13 101 15 [1,3,14,7,5,0,10,13,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413918 : Forces 13 101 15 [1,3,0,7,5,14,10,13,11,9,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step368506 : Forces 13 101 14 [1,3,0,7,5,0,10,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step413916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413917⟩, True.intro⟩, True.intro⟩, step413918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288726 : Forces 13 101 13 [1,3,0,7,5,0,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step368503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368504⟩, True.intro⟩, True.intro⟩, step368505⟩, True.intro⟩, step368506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198929 : Forces 13 101 12 [1,3,0,7,5,0,10,0,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288726
  decide +kernel

theorem step125091 : Forces 13 101 11 [1,3,0,7,5,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step198925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198926⟩, True.intro⟩, True.intro⟩, step198927⟩, True.intro⟩, step198928⟩, step198929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198930 : Forces 13 101 12 [1,3,0,7,5,0,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step198931 : Forces 13 101 12 [1,3,11,7,5,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step368507 : Forces 13 101 14 [1,3,0,7,5,11,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step368508 : Forces 13 101 14 [1,3,13,7,5,11,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368509 : Forces 13 101 14 [1,3,0,7,5,11,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step368510 : Forces 13 101 14 [1,3,0,7,5,11,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step288727 : Forces 13 101 13 [1,3,0,7,5,11,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step368507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368509⟩, True.intro⟩, step368510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198932 : Forces 13 101 12 [1,3,0,7,5,11,0,10,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288727
  decide +kernel

theorem step368511 : Forces 13 101 14 [1,3,0,7,5,0,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368512 : Forces 13 101 14 [1,3,13,7,5,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413919 : Forces 13 101 15 [1,3,0,7,5,13,11,10,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413920 : Forces 13 101 15 [1,3,14,7,5,13,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413921 : Forces 13 101 15 [1,3,0,7,5,13,11,10,14,9,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step368513 : Forces 13 101 14 [1,3,0,7,5,13,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step413919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413922 : Forces 13 101 15 [1,3,0,7,5,0,11,10,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413923 : Forces 13 101 15 [1,3,14,7,5,0,11,10,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413924 : Forces 13 101 15 [1,3,0,7,5,14,11,10,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step368514 : Forces 13 101 14 [1,3,0,7,5,0,11,10,13,9,6,2] [] Required := by
  refine splitGap ?_ step413922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413923⟩, True.intro⟩, True.intro⟩, step413924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288728 : Forces 13 101 13 [1,3,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step368511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368512⟩, True.intro⟩, True.intro⟩, step368513⟩, True.intro⟩, True.intro⟩, step368514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198933 : Forces 13 101 12 [1,3,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288728
  decide +kernel

theorem step368515 : Forces 13 101 14 [1,3,0,7,5,0,0,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step368516 : Forces 13 101 14 [1,3,13,7,5,0,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413925 : Forces 13 101 15 [1,3,0,7,5,13,0,10,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413926 : Forces 13 101 15 [1,3,14,7,5,13,0,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445893 : Forces 13 101 17 [1,3,0,7,5,13,14,10,11,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445894 : Forces 13 101 17 [1,3,16,7,5,13,14,10,11,9,6,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step436317 : Forces 13 101 16 [1,3,0,7,5,13,14,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step445893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413927 : Forces 13 101 15 [1,3,0,7,5,13,14,10,11,9,6,2] [] Required := by
  refine advance 9 11 ?_ step436317
  decide +kernel

theorem step368517 : Forces 13 101 14 [1,3,0,7,5,13,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step413925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413928 : Forces 13 101 15 [1,3,0,7,5,0,13,10,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413929 : Forces 13 101 15 [1,3,14,7,5,0,13,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413930 : Forces 13 101 15 [1,3,0,7,5,14,13,10,11,9,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step368518 : Forces 13 101 14 [1,3,0,7,5,0,13,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step413928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413929⟩, True.intro⟩, True.intro⟩, step413930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288729 : Forces 13 101 13 [1,3,0,7,5,0,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step368515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368516⟩, True.intro⟩, True.intro⟩, step368517⟩, step368518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198934 : Forces 13 101 12 [1,3,0,7,5,0,0,10,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288729
  decide +kernel

theorem step125092 : Forces 13 101 11 [1,3,0,7,5,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step198930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198931⟩, True.intro⟩, True.intro⟩, step198932⟩, step198933⟩, True.intro⟩, step198934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198935 : Forces 13 101 12 [1,3,0,7,5,0,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step198936 : Forces 13 101 12 [1,3,11,7,5,0,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step368519 : Forces 13 101 14 [1,3,0,7,5,11,0,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step368520 : Forces 13 101 14 [1,3,13,7,5,11,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413931 : Forces 13 101 15 [1,3,0,7,5,11,13,0,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413932 : Forces 13 101 15 [1,3,14,7,5,11,13,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413933 : Forces 13 101 15 [1,3,0,7,5,11,13,14,10,9,6,2] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step368521 : Forces 13 101 14 [1,3,0,7,5,11,13,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step413931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368522 : Forces 13 101 14 [1,3,0,7,5,11,0,13,10,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step288730 : Forces 13 101 13 [1,3,0,7,5,11,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step368519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368521⟩, step368522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198937 : Forces 13 101 12 [1,3,0,7,5,11,0,0,10,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288730
  decide +kernel

theorem step368523 : Forces 13 101 14 [1,3,0,7,5,0,11,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368524 : Forces 13 101 14 [1,3,13,7,5,0,11,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368525 : Forces 13 101 14 [1,3,0,7,5,13,11,0,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step413934 : Forces 13 101 15 [1,3,0,7,5,0,11,13,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413935 : Forces 13 101 15 [1,3,14,7,5,0,11,13,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413936 : Forces 13 101 15 [1,3,0,7,5,14,11,13,10,9,6,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step368526 : Forces 13 101 14 [1,3,0,7,5,0,11,13,10,9,6,2] [] Required := by
  refine splitGap ?_ step413934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413935⟩, True.intro⟩, True.intro⟩, step413936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288731 : Forces 13 101 13 [1,3,0,7,5,0,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step368523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368524⟩, True.intro⟩, True.intro⟩, step368525⟩, True.intro⟩, step368526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198938 : Forces 13 101 12 [1,3,0,7,5,0,11,0,10,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288731
  decide +kernel

theorem step368527 : Forces 13 101 14 [1,3,0,7,5,0,0,11,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step368528 : Forces 13 101 14 [1,3,13,7,5,0,0,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368529 : Forces 13 101 14 [1,3,0,7,5,13,0,11,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step413937 : Forces 13 101 15 [1,3,0,7,5,0,13,11,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413938 : Forces 13 101 15 [1,3,14,7,5,0,13,11,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413939 : Forces 13 101 15 [1,3,0,7,5,14,13,11,10,9,6,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step368530 : Forces 13 101 14 [1,3,0,7,5,0,13,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step413937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413938⟩, True.intro⟩, True.intro⟩, step413939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288732 : Forces 13 101 13 [1,3,0,7,5,0,0,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step368527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368528⟩, True.intro⟩, True.intro⟩, step368529⟩, step368530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198939 : Forces 13 101 12 [1,3,0,7,5,0,0,11,10,9,6,2] [] Required := by
  refine advance 3 5 ?_ step288732
  decide +kernel

theorem step125093 : Forces 13 101 11 [1,3,0,7,5,0,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step198935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198936⟩, True.intro⟩, True.intro⟩, step198937⟩, step198938⟩, step198939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68521 : Forces 13 101 10 [1,3,0,7,5,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step125088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125089⟩, True.intro⟩, True.intro⟩, step125090⟩, step125091⟩, step125092⟩, step125093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
