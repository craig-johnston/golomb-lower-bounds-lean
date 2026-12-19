import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24454 : Forces 13 101 9 [1,2,0,0,0,0,0,7,0,5,6,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step24455 : Forces 13 101 9 [1,2,8,0,0,0,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54912 : Forces 13 101 10 [1,2,0,8,0,0,0,7,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54913 : Forces 13 101 10 [1,2,9,8,0,0,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258808 : Forces 13 101 13 [1,2,0,8,9,0,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step258809 : Forces 13 101 13 [1,2,12,8,9,0,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351492 : Forces 13 101 14 [1,2,0,8,9,12,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351493 : Forces 13 101 14 [1,2,13,8,9,12,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405065 : Forces 13 101 15 [1,2,0,8,9,12,13,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405066 : Forces 13 101 15 [1,2,14,8,9,12,13,7,0,5,6,4] [] Required := by
  refine collision 0 4 5 7 25 ?_
  decide +kernel

theorem step405067 : Forces 13 101 15 [1,2,0,8,9,12,13,7,14,5,6,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step351494 : Forces 13 101 14 [1,2,0,8,9,12,13,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351495 : Forces 13 101 14 [1,2,0,8,9,12,0,7,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step258810 : Forces 13 101 13 [1,2,0,8,9,12,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351494⟩, True.intro⟩, step351495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351496 : Forces 13 101 14 [1,2,0,8,9,0,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351497 : Forces 13 101 14 [1,2,13,8,9,0,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405068 : Forces 13 101 15 [1,2,0,8,9,13,12,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405069 : Forces 13 101 15 [1,2,14,8,9,13,12,7,0,5,6,4] [] Required := by
  refine collision 0 4 5 7 25 ?_
  decide +kernel

theorem step405070 : Forces 13 101 15 [1,2,0,8,9,13,12,7,14,5,6,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step351498 : Forces 13 101 14 [1,2,0,8,9,13,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351499 : Forces 13 101 14 [1,2,0,8,9,0,12,7,13,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step258811 : Forces 13 101 13 [1,2,0,8,9,0,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351497⟩, True.intro⟩, True.intro⟩, step351498⟩, True.intro⟩, True.intro⟩, step351499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258812 : Forces 13 101 13 [1,2,0,8,9,0,0,7,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171185 : Forces 13 101 12 [1,2,0,8,9,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258809⟩, True.intro⟩, True.intro⟩, step258810⟩, step258811⟩, True.intro⟩, step258812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106068 : Forces 13 101 11 [1,2,0,8,9,0,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171185
  decide +kernel

theorem step54914 : Forces 13 101 10 [1,2,0,8,9,0,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106068
  decide +kernel

theorem step258813 : Forces 13 101 13 [1,2,0,8,0,9,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step258814 : Forces 13 101 13 [1,2,12,8,0,9,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351500 : Forces 13 101 14 [1,2,0,8,12,9,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351501 : Forces 13 101 14 [1,2,13,8,12,9,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351502 : Forces 13 101 14 [1,2,0,8,12,9,13,7,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351503 : Forces 13 101 14 [1,2,0,8,12,9,0,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step258815 : Forces 13 101 13 [1,2,0,8,12,9,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351502⟩, True.intro⟩, step351503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351504 : Forces 13 101 14 [1,2,0,8,0,9,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351505 : Forces 13 101 14 [1,2,13,8,0,9,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351506 : Forces 13 101 14 [1,2,0,8,13,9,12,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step351507 : Forces 13 101 14 [1,2,0,8,0,9,12,7,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258816 : Forces 13 101 13 [1,2,0,8,0,9,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351505⟩, True.intro⟩, step351506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258817 : Forces 13 101 13 [1,2,0,8,0,9,0,7,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step171186 : Forces 13 101 12 [1,2,0,8,0,9,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258814⟩, True.intro⟩, step258815⟩, True.intro⟩, step258816⟩, True.intro⟩, step258817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106069 : Forces 13 101 11 [1,2,0,8,0,9,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171186
  decide +kernel

theorem step54915 : Forces 13 101 10 [1,2,0,8,0,9,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106069
  decide +kernel

theorem step258818 : Forces 13 101 13 [1,2,0,8,0,0,9,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step258819 : Forces 13 101 13 [1,2,12,8,0,0,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351508 : Forces 13 101 14 [1,2,0,8,12,0,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351509 : Forces 13 101 14 [1,2,13,8,12,0,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405071 : Forces 13 101 15 [1,2,0,8,12,13,9,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405072 : Forces 13 101 15 [1,2,14,8,12,13,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405073 : Forces 13 101 15 [1,2,0,8,12,13,9,7,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step351510 : Forces 13 101 14 [1,2,0,8,12,13,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351511 : Forces 13 101 14 [1,2,0,8,12,0,9,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step258820 : Forces 13 101 13 [1,2,0,8,12,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351509⟩, True.intro⟩, True.intro⟩, step351510⟩, True.intro⟩, True.intro⟩, step351511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351512 : Forces 13 101 14 [1,2,0,8,0,12,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351513 : Forces 13 101 14 [1,2,13,8,0,12,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351514 : Forces 13 101 14 [1,2,0,8,13,12,9,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step351515 : Forces 13 101 14 [1,2,0,8,0,12,9,7,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258821 : Forces 13 101 13 [1,2,0,8,0,12,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351513⟩, True.intro⟩, step351514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258822 : Forces 13 101 13 [1,2,0,8,0,0,9,7,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step171187 : Forces 13 101 12 [1,2,0,8,0,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258819⟩, True.intro⟩, step258820⟩, step258821⟩, True.intro⟩, True.intro⟩, step258822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106070 : Forces 13 101 11 [1,2,0,8,0,0,9,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171187
  decide +kernel

theorem step54916 : Forces 13 101 10 [1,2,0,8,0,0,9,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106070
  decide +kernel

theorem step54917 : Forces 13 101 10 [1,2,0,8,0,0,0,7,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24456 : Forces 13 101 9 [1,2,0,8,0,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step54912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54913⟩, True.intro⟩, step54914⟩, step54915⟩, step54916⟩, True.intro⟩, step54917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54918 : Forces 13 101 10 [1,2,0,0,8,0,0,7,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54919 : Forces 13 101 10 [1,2,9,0,8,0,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258823 : Forces 13 101 13 [1,2,0,9,8,0,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step258824 : Forces 13 101 13 [1,2,12,9,8,0,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351516 : Forces 13 101 14 [1,2,0,9,8,12,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351517 : Forces 13 101 14 [1,2,13,9,8,12,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351518 : Forces 13 101 14 [1,2,0,9,8,12,13,7,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step351519 : Forces 13 101 14 [1,2,0,9,8,12,0,7,13,5,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step258825 : Forces 13 101 13 [1,2,0,9,8,12,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351518⟩, True.intro⟩, step351519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351520 : Forces 13 101 14 [1,2,0,9,8,0,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351521 : Forces 13 101 14 [1,2,13,9,8,0,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405074 : Forces 13 101 15 [1,2,0,9,8,13,12,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405075 : Forces 13 101 15 [1,2,14,9,8,13,12,7,0,5,6,4] [] Required := by
  refine collision 1 4 5 7 25 ?_
  decide +kernel

theorem step405076 : Forces 13 101 15 [1,2,0,9,8,13,12,7,14,5,6,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step351522 : Forces 13 101 14 [1,2,0,9,8,13,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351523 : Forces 13 101 14 [1,2,0,9,8,0,12,7,13,5,6,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258826 : Forces 13 101 13 [1,2,0,9,8,0,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351521⟩, True.intro⟩, True.intro⟩, step351522⟩, True.intro⟩, True.intro⟩, step351523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258827 : Forces 13 101 13 [1,2,0,9,8,0,0,7,12,5,6,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step171188 : Forces 13 101 12 [1,2,0,9,8,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258824⟩, True.intro⟩, True.intro⟩, step258825⟩, step258826⟩, True.intro⟩, step258827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106071 : Forces 13 101 11 [1,2,0,9,8,0,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171188
  decide +kernel

theorem step54920 : Forces 13 101 10 [1,2,0,9,8,0,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106071
  decide +kernel

theorem step258828 : Forces 13 101 13 [1,2,0,0,8,9,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step258829 : Forces 13 101 13 [1,2,12,0,8,9,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351524 : Forces 13 101 14 [1,2,0,12,8,9,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351525 : Forces 13 101 14 [1,2,13,12,8,9,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351526 : Forces 13 101 14 [1,2,0,12,8,9,13,7,0,5,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step351527 : Forces 13 101 14 [1,2,0,12,8,9,0,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step258830 : Forces 13 101 13 [1,2,0,12,8,9,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351526⟩, True.intro⟩, step351527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351528 : Forces 13 101 14 [1,2,0,0,8,9,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351529 : Forces 13 101 14 [1,2,13,0,8,9,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351530 : Forces 13 101 14 [1,2,0,13,8,9,12,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step351531 : Forces 13 101 14 [1,2,0,0,8,9,12,7,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258831 : Forces 13 101 13 [1,2,0,0,8,9,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351529⟩, step351530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258832 : Forces 13 101 13 [1,2,0,0,8,9,0,7,12,5,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step171189 : Forces 13 101 12 [1,2,0,0,8,9,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258829⟩, step258830⟩, True.intro⟩, True.intro⟩, step258831⟩, True.intro⟩, step258832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106072 : Forces 13 101 11 [1,2,0,0,8,9,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171189
  decide +kernel

theorem step54921 : Forces 13 101 10 [1,2,0,0,8,9,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106072
  decide +kernel

theorem step258833 : Forces 13 101 13 [1,2,0,0,8,0,9,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step258834 : Forces 13 101 13 [1,2,12,0,8,0,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351532 : Forces 13 101 14 [1,2,0,12,8,0,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351533 : Forces 13 101 14 [1,2,13,12,8,0,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405077 : Forces 13 101 15 [1,2,0,12,8,13,9,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405078 : Forces 13 101 15 [1,2,14,12,8,13,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405079 : Forces 13 101 15 [1,2,0,12,8,13,9,7,14,5,6,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step351534 : Forces 13 101 14 [1,2,0,12,8,13,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351535 : Forces 13 101 14 [1,2,0,12,8,0,9,7,13,5,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step258835 : Forces 13 101 13 [1,2,0,12,8,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351533⟩, True.intro⟩, True.intro⟩, step351534⟩, True.intro⟩, True.intro⟩, step351535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351536 : Forces 13 101 14 [1,2,0,0,8,12,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351537 : Forces 13 101 14 [1,2,13,0,8,12,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351538 : Forces 13 101 14 [1,2,0,13,8,12,9,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step351539 : Forces 13 101 14 [1,2,0,0,8,12,9,7,13,5,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step258836 : Forces 13 101 13 [1,2,0,0,8,12,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351537⟩, step351538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258837 : Forces 13 101 13 [1,2,0,0,8,0,9,7,12,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step171190 : Forces 13 101 12 [1,2,0,0,8,0,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258834⟩, step258835⟩, True.intro⟩, step258836⟩, True.intro⟩, True.intro⟩, step258837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106073 : Forces 13 101 11 [1,2,0,0,8,0,9,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171190
  decide +kernel

theorem step54922 : Forces 13 101 10 [1,2,0,0,8,0,9,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106073
  decide +kernel

theorem step54923 : Forces 13 101 10 [1,2,0,0,8,0,0,7,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24457 : Forces 13 101 9 [1,2,0,0,8,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step54918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54919⟩, step54920⟩, True.intro⟩, step54921⟩, step54922⟩, True.intro⟩, step54923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54924 : Forces 13 101 10 [1,2,0,0,0,8,0,7,0,5,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54925 : Forces 13 101 10 [1,2,9,0,0,8,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step258838 : Forces 13 101 13 [1,2,0,9,0,8,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step258839 : Forces 13 101 13 [1,2,12,9,0,8,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351540 : Forces 13 101 14 [1,2,0,9,12,8,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351541 : Forces 13 101 14 [1,2,13,9,12,8,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351542 : Forces 13 101 14 [1,2,0,9,12,8,13,7,0,5,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step351543 : Forces 13 101 14 [1,2,0,9,12,8,0,7,13,5,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step258840 : Forces 13 101 13 [1,2,0,9,12,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351542⟩, True.intro⟩, step351543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351544 : Forces 13 101 14 [1,2,0,9,0,8,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351545 : Forces 13 101 14 [1,2,13,9,0,8,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405080 : Forces 13 101 15 [1,2,0,9,13,8,12,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405081 : Forces 13 101 15 [1,2,14,9,13,8,12,7,0,5,6,4] [] Required := by
  refine priced 10 [(1,p 0x2a5250),(2,p 0x2a4a50)] ?_
  decide +kernel

theorem step405082 : Forces 13 101 15 [1,2,0,9,13,8,12,7,14,5,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step351546 : Forces 13 101 14 [1,2,0,9,13,8,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351547 : Forces 13 101 14 [1,2,0,9,0,8,12,7,13,5,6,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step258841 : Forces 13 101 13 [1,2,0,9,0,8,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351545⟩, True.intro⟩, step351546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258842 : Forces 13 101 13 [1,2,0,9,0,8,0,7,12,5,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step171191 : Forces 13 101 12 [1,2,0,9,0,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258839⟩, True.intro⟩, step258840⟩, True.intro⟩, step258841⟩, True.intro⟩, step258842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106074 : Forces 13 101 11 [1,2,0,9,0,8,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171191
  decide +kernel

theorem step54926 : Forces 13 101 10 [1,2,0,9,0,8,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106074
  decide +kernel

theorem step258843 : Forces 13 101 13 [1,2,0,0,9,8,0,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step258844 : Forces 13 101 13 [1,2,12,0,9,8,0,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351548 : Forces 13 101 14 [1,2,0,12,9,8,0,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351549 : Forces 13 101 14 [1,2,13,12,9,8,0,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step351550 : Forces 13 101 14 [1,2,0,12,9,8,13,7,0,5,6,4] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step351551 : Forces 13 101 14 [1,2,0,12,9,8,0,7,13,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step258845 : Forces 13 101 13 [1,2,0,12,9,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351550⟩, True.intro⟩, step351551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351552 : Forces 13 101 14 [1,2,0,0,9,8,12,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351553 : Forces 13 101 14 [1,2,13,0,9,8,12,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405083 : Forces 13 101 15 [1,2,0,13,9,8,12,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405084 : Forces 13 101 15 [1,2,14,13,9,8,12,7,0,5,6,4] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step405085 : Forces 13 101 15 [1,2,0,13,9,8,12,7,14,5,6,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step351554 : Forces 13 101 14 [1,2,0,13,9,8,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351555 : Forces 13 101 14 [1,2,0,0,9,8,12,7,13,5,6,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step258846 : Forces 13 101 13 [1,2,0,0,9,8,12,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351553⟩, step351554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258847 : Forces 13 101 13 [1,2,0,0,9,8,0,7,12,5,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step171192 : Forces 13 101 12 [1,2,0,0,9,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258844⟩, step258845⟩, True.intro⟩, True.intro⟩, step258846⟩, True.intro⟩, step258847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106075 : Forces 13 101 11 [1,2,0,0,9,8,0,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171192
  decide +kernel

theorem step54927 : Forces 13 101 10 [1,2,0,0,9,8,0,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106075
  decide +kernel

theorem step258848 : Forces 13 101 13 [1,2,0,0,0,8,9,7,0,5,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step258849 : Forces 13 101 13 [1,2,12,0,0,8,9,7,0,5,6,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step351556 : Forces 13 101 14 [1,2,0,12,0,8,9,7,0,5,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step351557 : Forces 13 101 14 [1,2,13,12,0,8,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step405086 : Forces 13 101 15 [1,2,0,12,13,8,9,7,0,5,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405087 : Forces 13 101 15 [1,2,14,12,13,8,9,7,0,5,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step405088 : Forces 13 101 15 [1,2,0,12,13,8,9,7,14,5,6,4] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step351558 : Forces 13 101 14 [1,2,0,12,13,8,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step405086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351559 : Forces 13 101 14 [1,2,0,12,0,8,9,7,13,5,6,4] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step258850 : Forces 13 101 13 [1,2,0,12,0,8,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step351556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351557⟩, True.intro⟩, step351558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258851 : Forces 13 101 13 [1,2,0,0,12,8,9,7,0,5,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step258852 : Forces 13 101 13 [1,2,0,0,0,8,9,7,12,5,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step171193 : Forces 13 101 12 [1,2,0,0,0,8,9,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step258848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258849⟩, step258850⟩, step258851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106076 : Forces 13 101 11 [1,2,0,0,0,8,9,7,0,5,6,4] [] Required := by
  refine advance 9 11 ?_ step171193
  decide +kernel

theorem step54928 : Forces 13 101 10 [1,2,0,0,0,8,9,7,0,5,6,4] [] Required := by
  refine advance 10 12 ?_ step106076
  decide +kernel

theorem step54929 : Forces 13 101 10 [1,2,0,0,0,8,0,7,9,5,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24458 : Forces 13 101 9 [1,2,0,0,0,8,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step54924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54925⟩, step54926⟩, step54927⟩, True.intro⟩, step54928⟩, True.intro⟩, step54929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24459 : Forces 13 101 9 [1,2,0,0,0,0,8,7,0,5,6,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step24460 : Forces 13 101 9 [1,2,0,0,0,0,0,7,8,5,6,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step11035 : Forces 13 101 8 [1,2,0,0,0,0,0,7,0,5,6,4] [] Required := by
  refine splitGap ?_ step24454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24455⟩, step24456⟩, step24457⟩, step24458⟩, step24459⟩, True.intro⟩, step24460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11036 : Forces 13 101 8 [1,2,0,0,0,0,0,0,7,5,6,4] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step4356 : Forces 13 101 7 [1,2,0,0,0,0,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0x196594d344f2c518828c2),(1,p 0x196534d13cd24418820c2),(1,p 0x194d344f34b1c318818c2)] ?_
  decide +kernel

theorem step4357 : Forces 13 101 7 [1,2,6,0,0,0,0,0,0,0,5,4] [] Required := by
  refine collision 0 3 10 12 9 ?_
  decide +kernel

theorem step11037 : Forces 13 101 8 [1,2,0,6,0,0,0,0,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step11038 : Forces 13 101 8 [1,2,7,6,0,0,0,0,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
