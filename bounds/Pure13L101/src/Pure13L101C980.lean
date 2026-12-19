import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33592 : Forces 13 101 9 [1,3,0,0,0,0,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step33593 : Forces 13 101 9 [1,3,8,0,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step131122 : Forces 13 101 11 [1,3,0,8,0,0,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step131123 : Forces 13 101 11 [1,3,10,8,0,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205929 : Forces 13 101 12 [1,3,0,8,10,0,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step205930 : Forces 13 101 12 [1,3,11,8,10,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374022 : Forces 13 101 14 [1,3,0,8,10,11,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step374023 : Forces 13 101 14 [1,3,13,8,10,11,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step437449 : Forces 13 101 16 [1,3,0,8,10,11,13,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437450 : Forces 13 101 16 [1,3,15,8,10,11,13,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437451 : Forces 13 101 16 [1,3,0,8,10,11,13,6,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416529 : Forces 13 101 15 [1,3,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374024 : Forces 13 101 14 [1,3,0,8,10,11,13,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416529
  decide +kernel

theorem step374025 : Forces 13 101 14 [1,3,0,8,10,11,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296804 : Forces 13 101 13 [1,3,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374024⟩, True.intro⟩, step374025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205931 : Forces 13 101 12 [1,3,0,8,10,11,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296804
  decide +kernel

theorem step374026 : Forces 13 101 14 [1,3,0,8,10,0,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step374027 : Forces 13 101 14 [1,3,13,8,10,0,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437452 : Forces 13 101 16 [1,3,0,8,10,13,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437453 : Forces 13 101 16 [1,3,15,8,10,13,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step446196 : Forces 13 101 17 [1,3,0,8,10,13,11,6,15,5,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446197 : Forces 13 101 17 [1,3,16,8,10,13,11,6,15,5,7,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step437454 : Forces 13 101 16 [1,3,0,8,10,13,11,6,15,5,7,2] [] Required := by
  refine splitGap ?_ step446196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416530 : Forces 13 101 15 [1,3,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374028 : Forces 13 101 14 [1,3,0,8,10,13,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416530
  decide +kernel

theorem step374029 : Forces 13 101 14 [1,3,0,8,10,0,11,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296805 : Forces 13 101 13 [1,3,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374027⟩, True.intro⟩, True.intro⟩, step374028⟩, True.intro⟩, True.intro⟩, step374029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205932 : Forces 13 101 12 [1,3,0,8,10,0,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296805
  decide +kernel

theorem step205933 : Forces 13 101 12 [1,3,0,8,10,0,0,6,11,5,7,2] [] Required := by
  refine priced 9999 [(588,p 0x1544831439882c518820c2),(588,p 0x11447314318824418820c2),(589,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step131124 : Forces 13 101 11 [1,3,0,8,10,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205930⟩, True.intro⟩, True.intro⟩, step205931⟩, step205932⟩, True.intro⟩, step205933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205934 : Forces 13 101 12 [1,3,0,8,0,10,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205935 : Forces 13 101 12 [1,3,11,8,0,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374030 : Forces 13 101 14 [1,3,0,8,11,10,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step374031 : Forces 13 101 14 [1,3,13,8,11,10,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step374032 : Forces 13 101 14 [1,3,0,8,11,10,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step374033 : Forces 13 101 14 [1,3,0,8,11,10,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step296806 : Forces 13 101 13 [1,3,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374032⟩, True.intro⟩, step374033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205936 : Forces 13 101 12 [1,3,0,8,11,10,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296806
  decide +kernel

theorem step374034 : Forces 13 101 14 [1,3,0,8,0,10,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step374035 : Forces 13 101 14 [1,3,13,8,0,10,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step374036 : Forces 13 101 14 [1,3,0,8,13,10,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step374037 : Forces 13 101 14 [1,3,0,8,0,10,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296807 : Forces 13 101 13 [1,3,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374035⟩, True.intro⟩, step374036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205937 : Forces 13 101 12 [1,3,0,8,0,10,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296807
  decide +kernel

theorem step205938 : Forces 13 101 12 [1,3,0,8,0,10,0,6,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step131125 : Forces 13 101 11 [1,3,0,8,0,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205935⟩, True.intro⟩, step205936⟩, True.intro⟩, step205937⟩, True.intro⟩, step205938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205939 : Forces 13 101 12 [1,3,0,8,0,0,10,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step205940 : Forces 13 101 12 [1,3,11,8,0,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374038 : Forces 13 101 14 [1,3,0,8,11,0,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step374039 : Forces 13 101 14 [1,3,13,8,11,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step437455 : Forces 13 101 16 [1,3,0,8,11,13,10,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437456 : Forces 13 101 16 [1,3,15,8,11,13,10,6,0,5,7,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step437457 : Forces 13 101 16 [1,3,0,8,11,13,10,6,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step416531 : Forces 13 101 15 [1,3,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374040 : Forces 13 101 14 [1,3,0,8,11,13,10,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416531
  decide +kernel

theorem step374041 : Forces 13 101 14 [1,3,0,8,11,0,10,6,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step296808 : Forces 13 101 13 [1,3,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374039⟩, True.intro⟩, True.intro⟩, step374040⟩, True.intro⟩, True.intro⟩, step374041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205941 : Forces 13 101 12 [1,3,0,8,11,0,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296808
  decide +kernel

theorem step374042 : Forces 13 101 14 [1,3,0,8,0,11,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step374043 : Forces 13 101 14 [1,3,13,8,0,11,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step374044 : Forces 13 101 14 [1,3,0,8,13,11,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step374045 : Forces 13 101 14 [1,3,0,8,0,11,10,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296809 : Forces 13 101 13 [1,3,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374043⟩, True.intro⟩, step374044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205942 : Forces 13 101 12 [1,3,0,8,0,11,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296809
  decide +kernel

theorem step205943 : Forces 13 101 12 [1,3,0,8,0,0,10,6,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step131126 : Forces 13 101 11 [1,3,0,8,0,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205940⟩, True.intro⟩, step205941⟩, step205942⟩, True.intro⟩, True.intro⟩, step205943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131127 : Forces 13 101 11 [1,3,0,8,0,0,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step72350 : Forces 13 101 10 [1,3,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step131122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131123⟩, True.intro⟩, step131124⟩, step131125⟩, step131126⟩, True.intro⟩, step131127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33594 : Forces 13 101 9 [1,3,0,8,0,0,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72350
  decide +kernel

theorem step131128 : Forces 13 101 11 [1,3,0,0,8,0,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step131129 : Forces 13 101 11 [1,3,10,0,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205944 : Forces 13 101 12 [1,3,0,10,8,0,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step205945 : Forces 13 101 12 [1,3,11,10,8,0,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374046 : Forces 13 101 14 [1,3,0,10,8,11,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step374047 : Forces 13 101 14 [1,3,13,10,8,11,0,6,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step374048 : Forces 13 101 14 [1,3,0,10,8,11,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step374049 : Forces 13 101 14 [1,3,0,10,8,11,0,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296810 : Forces 13 101 13 [1,3,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374048⟩, True.intro⟩, step374049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205946 : Forces 13 101 12 [1,3,0,10,8,11,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296810
  decide +kernel

theorem step374050 : Forces 13 101 14 [1,3,0,10,8,0,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step374051 : Forces 13 101 14 [1,3,13,10,8,0,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437458 : Forces 13 101 16 [1,3,0,10,8,13,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437459 : Forces 13 101 16 [1,3,15,10,8,13,11,6,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step437460 : Forces 13 101 16 [1,3,0,10,8,13,11,6,15,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step416532 : Forces 13 101 15 [1,3,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374052 : Forces 13 101 14 [1,3,0,10,8,13,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416532
  decide +kernel

theorem step374053 : Forces 13 101 14 [1,3,0,10,8,0,11,6,13,5,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step296811 : Forces 13 101 13 [1,3,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374051⟩, True.intro⟩, True.intro⟩, step374052⟩, True.intro⟩, True.intro⟩, step374053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205947 : Forces 13 101 12 [1,3,0,10,8,0,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296811
  decide +kernel

theorem step205948 : Forces 13 101 12 [1,3,0,10,8,0,0,6,11,5,7,2] [] Required := by
  refine priced 9999 [(588,p 0x1544831439882c518820c2),(588,p 0x11447314318824418820c2),(589,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step131130 : Forces 13 101 11 [1,3,0,10,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205945⟩, True.intro⟩, True.intro⟩, step205946⟩, step205947⟩, True.intro⟩, step205948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205949 : Forces 13 101 12 [1,3,0,0,8,10,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step205950 : Forces 13 101 12 [1,3,11,0,8,10,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374054 : Forces 13 101 14 [1,3,0,11,8,10,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step374055 : Forces 13 101 14 [1,3,13,11,8,10,0,6,0,5,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step374056 : Forces 13 101 14 [1,3,0,11,8,10,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step374057 : Forces 13 101 14 [1,3,0,11,8,10,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296812 : Forces 13 101 13 [1,3,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374056⟩, True.intro⟩, step374057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205951 : Forces 13 101 12 [1,3,0,11,8,10,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296812
  decide +kernel

theorem step374058 : Forces 13 101 14 [1,3,0,0,8,10,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step374059 : Forces 13 101 14 [1,3,13,0,8,10,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step374060 : Forces 13 101 14 [1,3,0,13,8,10,11,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step374061 : Forces 13 101 14 [1,3,0,0,8,10,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296813 : Forces 13 101 13 [1,3,0,0,8,10,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374059⟩, step374060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205952 : Forces 13 101 12 [1,3,0,0,8,10,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296813
  decide +kernel

theorem step205953 : Forces 13 101 12 [1,3,0,0,8,10,0,6,11,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step131131 : Forces 13 101 11 [1,3,0,0,8,10,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205950⟩, step205951⟩, True.intro⟩, True.intro⟩, step205952⟩, True.intro⟩, step205953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205954 : Forces 13 101 12 [1,3,0,0,8,0,10,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step205955 : Forces 13 101 12 [1,3,11,0,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374062 : Forces 13 101 14 [1,3,0,11,8,0,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step374063 : Forces 13 101 14 [1,3,13,11,8,0,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step437461 : Forces 13 101 16 [1,3,0,11,8,13,10,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437462 : Forces 13 101 16 [1,3,15,11,8,13,10,6,0,5,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step437463 : Forces 13 101 16 [1,3,0,11,8,13,10,6,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step416533 : Forces 13 101 15 [1,3,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374064 : Forces 13 101 14 [1,3,0,11,8,13,10,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416533
  decide +kernel

theorem step374065 : Forces 13 101 14 [1,3,0,11,8,0,10,6,13,5,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step296814 : Forces 13 101 13 [1,3,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374063⟩, True.intro⟩, True.intro⟩, step374064⟩, True.intro⟩, True.intro⟩, step374065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205956 : Forces 13 101 12 [1,3,0,11,8,0,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296814
  decide +kernel

theorem step374066 : Forces 13 101 14 [1,3,0,0,8,11,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step374067 : Forces 13 101 14 [1,3,13,0,8,11,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step374068 : Forces 13 101 14 [1,3,0,13,8,11,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step374069 : Forces 13 101 14 [1,3,0,0,8,11,10,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step296815 : Forces 13 101 13 [1,3,0,0,8,11,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374067⟩, step374068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205957 : Forces 13 101 12 [1,3,0,0,8,11,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296815
  decide +kernel

theorem step205958 : Forces 13 101 12 [1,3,0,0,8,0,10,6,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step131132 : Forces 13 101 11 [1,3,0,0,8,0,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205955⟩, step205956⟩, True.intro⟩, step205957⟩, True.intro⟩, True.intro⟩, step205958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131133 : Forces 13 101 11 [1,3,0,0,8,0,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step72351 : Forces 13 101 10 [1,3,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step131128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131129⟩, step131130⟩, True.intro⟩, step131131⟩, step131132⟩, True.intro⟩, step131133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33595 : Forces 13 101 9 [1,3,0,0,8,0,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72351
  decide +kernel

theorem step131134 : Forces 13 101 11 [1,3,0,0,0,8,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131135 : Forces 13 101 11 [1,3,10,0,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205959 : Forces 13 101 12 [1,3,0,10,0,8,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205960 : Forces 13 101 12 [1,3,11,10,0,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374070 : Forces 13 101 14 [1,3,0,10,11,8,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437464 : Forces 13 101 16 [1,3,13,10,11,8,0,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437465 : Forces 13 101 16 [1,3,13,10,11,8,15,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step437466 : Forces 13 101 16 [1,3,13,10,11,8,0,6,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416534 : Forces 13 101 15 [1,3,13,10,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437465⟩, True.intro⟩, step437466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374071 : Forces 13 101 14 [1,3,13,10,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416534
  decide +kernel

theorem step374072 : Forces 13 101 14 [1,3,0,10,11,8,13,6,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step374073 : Forces 13 101 14 [1,3,0,10,11,8,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step296816 : Forces 13 101 13 [1,3,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374072⟩, True.intro⟩, step374073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205961 : Forces 13 101 12 [1,3,0,10,11,8,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296816
  decide +kernel

theorem step374074 : Forces 13 101 14 [1,3,0,10,0,8,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step374075 : Forces 13 101 14 [1,3,13,10,0,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437467 : Forces 13 101 16 [1,3,0,10,13,8,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437468 : Forces 13 101 16 [1,3,15,10,13,8,11,6,0,5,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step437469 : Forces 13 101 16 [1,3,0,10,13,8,11,6,15,5,7,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step416535 : Forces 13 101 15 [1,3,0,10,13,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374076 : Forces 13 101 14 [1,3,0,10,13,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416535
  decide +kernel

theorem step374077 : Forces 13 101 14 [1,3,0,10,0,8,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step296817 : Forces 13 101 13 [1,3,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374075⟩, True.intro⟩, step374076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205962 : Forces 13 101 12 [1,3,0,10,0,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296817
  decide +kernel

theorem step205963 : Forces 13 101 12 [1,3,0,10,0,8,0,6,11,5,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step131136 : Forces 13 101 11 [1,3,0,10,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205960⟩, True.intro⟩, step205961⟩, True.intro⟩, step205962⟩, True.intro⟩, step205963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205964 : Forces 13 101 12 [1,3,0,0,10,8,0,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step205965 : Forces 13 101 12 [1,3,11,0,10,8,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374078 : Forces 13 101 14 [1,3,0,11,10,8,0,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437470 : Forces 13 101 16 [1,3,13,11,10,8,0,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437471 : Forces 13 101 16 [1,3,13,11,10,8,15,6,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step437472 : Forces 13 101 16 [1,3,13,11,10,8,0,6,15,5,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step416536 : Forces 13 101 15 [1,3,13,11,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437471⟩, True.intro⟩, step437472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374079 : Forces 13 101 14 [1,3,13,11,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416536
  decide +kernel

theorem step374080 : Forces 13 101 14 [1,3,0,11,10,8,13,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step374081 : Forces 13 101 14 [1,3,0,11,10,8,0,6,13,5,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296818 : Forces 13 101 13 [1,3,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374080⟩, True.intro⟩, step374081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205966 : Forces 13 101 12 [1,3,0,11,10,8,0,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296818
  decide +kernel

theorem step374082 : Forces 13 101 14 [1,3,0,0,10,8,11,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step374083 : Forces 13 101 14 [1,3,13,0,10,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step437473 : Forces 13 101 16 [1,3,0,13,10,8,11,6,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437474 : Forces 13 101 16 [1,3,15,13,10,8,11,6,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437475 : Forces 13 101 16 [1,3,0,13,10,8,11,6,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416537 : Forces 13 101 15 [1,3,0,13,10,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step437473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374084 : Forces 13 101 14 [1,3,0,13,10,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416537
  decide +kernel

theorem step374085 : Forces 13 101 14 [1,3,0,0,10,8,11,6,13,5,7,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step296819 : Forces 13 101 13 [1,3,0,0,10,8,11,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374083⟩, step374084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205967 : Forces 13 101 12 [1,3,0,0,10,8,11,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296819
  decide +kernel

theorem step205968 : Forces 13 101 12 [1,3,0,0,10,8,0,6,11,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step131137 : Forces 13 101 11 [1,3,0,0,10,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205965⟩, step205966⟩, True.intro⟩, True.intro⟩, step205967⟩, True.intro⟩, step205968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205969 : Forces 13 101 12 [1,3,0,0,0,8,10,6,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step205970 : Forces 13 101 12 [1,3,11,0,0,8,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step374086 : Forces 13 101 14 [1,3,0,11,0,8,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step374087 : Forces 13 101 14 [1,3,13,11,0,8,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step374088 : Forces 13 101 14 [1,3,0,11,13,8,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step374089 : Forces 13 101 14 [1,3,0,11,0,8,10,6,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step296820 : Forces 13 101 13 [1,3,0,11,0,8,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374087⟩, True.intro⟩, step374088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205971 : Forces 13 101 12 [1,3,0,11,0,8,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296820
  decide +kernel

theorem step374090 : Forces 13 101 14 [1,3,0,0,11,8,10,6,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step374091 : Forces 13 101 14 [1,3,13,0,11,8,10,6,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step374092 : Forces 13 101 14 [1,3,0,13,11,8,10,6,0,5,7,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step374093 : Forces 13 101 14 [1,3,0,0,11,8,10,6,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step296821 : Forces 13 101 13 [1,3,0,0,11,8,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step374090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374091⟩, step374092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205972 : Forces 13 101 12 [1,3,0,0,11,8,10,6,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296821
  decide +kernel

theorem step205973 : Forces 13 101 12 [1,3,0,0,0,8,10,6,11,5,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step131138 : Forces 13 101 11 [1,3,0,0,0,8,10,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step205969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205970⟩, step205971⟩, step205972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131139 : Forces 13 101 11 [1,3,0,0,0,8,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72352 : Forces 13 101 10 [1,3,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step131134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131135⟩, step131136⟩, step131137⟩, True.intro⟩, step131138⟩, True.intro⟩, step131139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33596 : Forces 13 101 9 [1,3,0,0,0,8,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step72352
  decide +kernel

theorem step33597 : Forces 13 101 9 [1,3,0,0,0,0,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step33598 : Forces 13 101 9 [1,3,0,0,0,0,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step14746 : Forces 13 101 8 [1,3,0,0,0,0,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step33592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33593⟩, step33594⟩, step33595⟩, step33596⟩, step33597⟩, True.intro⟩, step33598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14747 : Forces 13 101 8 [1,3,0,0,0,0,0,0,6,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a18b4994d344f2c518828c2),(1,p 0x19316a18b4934d13cd24418820c2),(1,p 0xc98b51344f34b1c318818c2)] ?_
  decide +kernel

theorem step14748 : Forces 13 101 8 [1,3,7,0,0,0,0,0,6,5,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step33599 : Forces 13 101 9 [1,3,0,7,0,0,0,0,6,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step33600 : Forces 13 101 9 [1,3,8,7,0,0,0,0,6,5,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step72353 : Forces 13 101 10 [1,3,0,7,8,0,0,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step72354 : Forces 13 101 10 [1,3,9,7,8,0,0,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step131140 : Forces 13 101 11 [1,3,0,7,8,9,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step131141 : Forces 13 101 11 [1,3,10,7,8,9,0,0,6,5,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step296822 : Forces 13 101 13 [1,3,0,7,8,9,10,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296823 : Forces 13 101 13 [1,3,12,7,8,9,10,0,6,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step296824 : Forces 13 101 13 [1,3,0,7,8,9,10,12,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step296825 : Forces 13 101 13 [1,3,0,7,8,9,10,0,6,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step205974 : Forces 13 101 12 [1,3,0,7,8,9,10,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296824⟩, True.intro⟩, True.intro⟩, step296825⟩, True.intro⟩
  decide +kernel

theorem step131142 : Forces 13 101 11 [1,3,0,7,8,9,10,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205974
  decide +kernel

theorem step131143 : Forces 13 101 11 [1,3,0,7,8,9,0,10,6,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step131144 : Forces 13 101 11 [1,3,0,7,8,9,0,0,6,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72355 : Forces 13 101 10 [1,3,0,7,8,9,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131142⟩, step131143⟩, True.intro⟩, True.intro⟩, step131144⟩, True.intro⟩
  decide +kernel

theorem step131145 : Forces 13 101 11 [1,3,0,7,8,0,9,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131146 : Forces 13 101 11 [1,3,10,7,8,0,9,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step296826 : Forces 13 101 13 [1,3,0,7,8,10,9,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296827 : Forces 13 101 13 [1,3,12,7,8,10,9,0,6,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step296828 : Forces 13 101 13 [1,3,0,7,8,10,9,12,6,5,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step296829 : Forces 13 101 13 [1,3,0,7,8,10,9,0,6,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step205975 : Forces 13 101 12 [1,3,0,7,8,10,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296828⟩, True.intro⟩, True.intro⟩, step296829⟩, True.intro⟩
  decide +kernel

theorem step131147 : Forces 13 101 11 [1,3,0,7,8,10,9,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205975
  decide +kernel

theorem step131148 : Forces 13 101 11 [1,3,0,7,8,0,9,10,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step131149 : Forces 13 101 11 [1,3,0,7,8,0,9,0,6,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72356 : Forces 13 101 10 [1,3,0,7,8,0,9,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131146⟩, True.intro⟩, True.intro⟩, step131147⟩, True.intro⟩, step131148⟩, True.intro⟩, True.intro⟩, step131149⟩, True.intro⟩
  decide +kernel

theorem step72357 : Forces 13 101 10 [1,3,0,7,8,0,0,9,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step72358 : Forces 13 101 10 [1,3,0,7,8,0,0,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33601 : Forces 13 101 9 [1,3,0,7,8,0,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72354⟩, True.intro⟩, True.intro⟩, step72355⟩, step72356⟩, step72357⟩, True.intro⟩, True.intro⟩, step72358⟩, True.intro⟩
  decide +kernel

theorem step72359 : Forces 13 101 10 [1,3,0,7,0,8,0,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72360 : Forces 13 101 10 [1,3,9,7,0,8,0,0,6,5,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step131150 : Forces 13 101 11 [1,3,0,7,9,8,0,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step131151 : Forces 13 101 11 [1,3,10,7,9,8,0,0,6,5,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step296830 : Forces 13 101 13 [1,3,0,7,9,8,10,0,6,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step296831 : Forces 13 101 13 [1,3,12,7,9,8,10,0,6,5,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step296832 : Forces 13 101 13 [1,3,0,7,9,8,10,12,6,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step296833 : Forces 13 101 13 [1,3,0,7,9,8,10,0,6,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step205976 : Forces 13 101 12 [1,3,0,7,9,8,10,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step296830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296832⟩, True.intro⟩, True.intro⟩, step296833⟩, True.intro⟩
  decide +kernel

theorem step131152 : Forces 13 101 11 [1,3,0,7,9,8,10,0,6,5,0,2] [] Required := by
  refine advance 8 10 ?_ step205976
  decide +kernel

theorem step131153 : Forces 13 101 11 [1,3,0,7,9,8,0,10,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step131154 : Forces 13 101 11 [1,3,0,7,9,8,0,0,6,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72361 : Forces 13 101 10 [1,3,0,7,9,8,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131152⟩, step131153⟩, True.intro⟩, True.intro⟩, step131154⟩, True.intro⟩
  decide +kernel

theorem step72362 : Forces 13 101 10 [1,3,0,7,0,8,9,0,6,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step72363 : Forces 13 101 10 [1,3,0,7,0,8,0,9,6,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step72364 : Forces 13 101 10 [1,3,0,7,0,8,0,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33602 : Forces 13 101 9 [1,3,0,7,0,8,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72360⟩, True.intro⟩, step72361⟩, True.intro⟩, step72362⟩, step72363⟩, True.intro⟩, True.intro⟩, step72364⟩, True.intro⟩
  decide +kernel

theorem step72365 : Forces 13 101 10 [1,3,0,7,0,0,8,0,6,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72366 : Forces 13 101 10 [1,3,9,7,0,0,8,0,6,5,0,2] [] Required := by
  refine priced 5001 [(278,p 0x3262d431692a520e54f1ca40a51852882942),(833,p 0x3262d44c841c79a2948)] ?_
  decide +kernel

theorem step131155 : Forces 13 101 11 [1,3,0,7,9,0,8,0,6,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step131156 : Forces 13 101 11 [1,3,10,7,9,0,8,0,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step131157 : Forces 13 101 11 [1,3,0,7,9,10,8,0,6,5,0,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c5a862d254a41c420c2c418820c2),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step131158 : Forces 13 101 11 [1,3,0,7,9,0,8,10,6,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step131159 : Forces 13 101 11 [1,3,0,7,9,0,8,0,6,5,10,2] [] Required := by
  refine priced 10000 [(667,p 0x32520e4c731439882c518828c2),(666,p 0x2a4a0e3c7314318824418820c2),(1334,p 0x318c)] ?_
  decide +kernel

theorem step72367 : Forces 13 101 10 [1,3,0,7,9,0,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step131155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131156⟩, True.intro⟩, True.intro⟩, step131157⟩, True.intro⟩, step131158⟩, True.intro⟩, True.intro⟩, step131159⟩, True.intro⟩
  decide +kernel

theorem step72368 : Forces 13 101 10 [1,3,0,7,0,9,8,0,6,5,0,2] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x19316a18b49525071e314824418820c2)] ?_
  decide +kernel

theorem step72369 : Forces 13 101 10 [1,3,0,7,0,0,8,9,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step72370 : Forces 13 101 10 [1,3,0,7,0,0,8,0,6,5,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33603 : Forces 13 101 9 [1,3,0,7,0,0,8,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step72365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72366⟩, True.intro⟩, step72367⟩, step72368⟩, True.intro⟩, step72369⟩, True.intro⟩, True.intro⟩, step72370⟩, True.intro⟩
  decide +kernel

theorem step33604 : Forces 13 101 9 [1,3,0,7,0,0,0,8,6,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step33605 : Forces 13 101 9 [1,3,0,7,0,0,0,0,6,5,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14749 : Forces 13 101 8 [1,3,0,7,0,0,0,0,6,5,0,2] [] Required := by
  refine splitGap ?_ step33599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33600⟩, True.intro⟩, step33601⟩, step33602⟩, step33603⟩, step33604⟩, True.intro⟩, True.intro⟩, step33605⟩, True.intro⟩
  decide +kernel

end Pure13L101
