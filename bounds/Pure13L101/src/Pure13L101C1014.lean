import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72663 : Forces 13 101 10 [1,3,0,0,0,0,0,6,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step72664 : Forces 13 101 10 [1,3,9,0,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step132160 : Forces 13 101 11 [1,3,0,9,0,0,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step132161 : Forces 13 101 11 [1,3,10,9,0,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step208358 : Forces 13 101 12 [1,3,0,9,10,0,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step208359 : Forces 13 101 12 [1,3,11,9,10,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300630 : Forces 13 101 13 [1,3,0,9,10,11,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300631 : Forces 13 101 13 [1,3,12,9,10,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417160 : Forces 13 101 15 [1,3,0,9,10,11,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417161 : Forces 13 101 15 [1,3,14,9,10,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417162 : Forces 13 101 15 [1,3,0,9,10,11,12,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375690 : Forces 13 101 14 [1,3,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300632 : Forces 13 101 13 [1,3,0,9,10,11,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375690
  decide +kernel

theorem step417163 : Forces 13 101 15 [1,3,0,9,10,11,0,6,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step417164 : Forces 13 101 15 [1,3,14,9,10,11,0,6,12,8,5,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step417165 : Forces 13 101 15 [1,3,0,9,10,11,14,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step375691 : Forces 13 101 14 [1,3,0,9,10,11,0,6,12,8,5,2] [] Required := by
  refine splitGap ?_ step417163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300633 : Forces 13 101 13 [1,3,0,9,10,11,0,6,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375691
  decide +kernel

theorem step208360 : Forces 13 101 12 [1,3,0,9,10,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300632⟩, True.intro⟩, step300633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300634 : Forces 13 101 13 [1,3,0,9,10,0,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300635 : Forces 13 101 13 [1,3,12,9,10,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417166 : Forces 13 101 15 [1,3,0,9,10,12,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417167 : Forces 13 101 15 [1,3,14,9,10,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417168 : Forces 13 101 15 [1,3,0,9,10,12,11,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375692 : Forces 13 101 14 [1,3,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300636 : Forces 13 101 13 [1,3,0,9,10,12,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375692
  decide +kernel

theorem step417169 : Forces 13 101 15 [1,3,0,9,10,0,11,6,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417170 : Forces 13 101 15 [1,3,14,9,10,0,11,6,12,8,5,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step417171 : Forces 13 101 15 [1,3,0,9,10,14,11,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step375693 : Forces 13 101 14 [1,3,0,9,10,0,11,6,12,8,5,2] [] Required := by
  refine splitGap ?_ step417169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417170⟩, True.intro⟩, True.intro⟩, step417171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300637 : Forces 13 101 13 [1,3,0,9,10,0,11,6,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375693
  decide +kernel

theorem step208361 : Forces 13 101 12 [1,3,0,9,10,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300635⟩, True.intro⟩, True.intro⟩, step300636⟩, True.intro⟩, True.intro⟩, step300637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208362 : Forces 13 101 12 [1,3,0,9,10,0,0,6,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step132162 : Forces 13 101 11 [1,3,0,9,10,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208359⟩, True.intro⟩, True.intro⟩, step208360⟩, step208361⟩, True.intro⟩, step208362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208363 : Forces 13 101 12 [1,3,0,9,0,10,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208364 : Forces 13 101 12 [1,3,11,9,0,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300638 : Forces 13 101 13 [1,3,0,9,11,10,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300639 : Forces 13 101 13 [1,3,12,9,11,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417172 : Forces 13 101 15 [1,3,0,9,11,10,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417173 : Forces 13 101 15 [1,3,14,9,11,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417174 : Forces 13 101 15 [1,3,0,9,11,10,12,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step375694 : Forces 13 101 14 [1,3,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300640 : Forces 13 101 13 [1,3,0,9,11,10,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375694
  decide +kernel

theorem step300641 : Forces 13 101 13 [1,3,0,9,11,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208365 : Forces 13 101 12 [1,3,0,9,11,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300640⟩, True.intro⟩, step300641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300642 : Forces 13 101 13 [1,3,0,9,0,10,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300643 : Forces 13 101 13 [1,3,12,9,0,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300644 : Forces 13 101 13 [1,3,0,9,12,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300645 : Forces 13 101 13 [1,3,0,9,0,10,11,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step208366 : Forces 13 101 12 [1,3,0,9,0,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300643⟩, True.intro⟩, step300644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208367 : Forces 13 101 12 [1,3,0,9,0,10,0,6,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132163 : Forces 13 101 11 [1,3,0,9,0,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208364⟩, True.intro⟩, step208365⟩, True.intro⟩, step208366⟩, True.intro⟩, step208367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208368 : Forces 13 101 12 [1,3,0,9,0,0,10,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step208369 : Forces 13 101 12 [1,3,11,9,0,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300646 : Forces 13 101 13 [1,3,0,9,11,0,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300647 : Forces 13 101 13 [1,3,12,9,11,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417175 : Forces 13 101 15 [1,3,0,9,11,12,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417176 : Forces 13 101 15 [1,3,14,9,11,12,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step417177 : Forces 13 101 15 [1,3,0,9,11,12,10,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step375695 : Forces 13 101 14 [1,3,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300648 : Forces 13 101 13 [1,3,0,9,11,12,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375695
  decide +kernel

theorem step300649 : Forces 13 101 13 [1,3,0,9,11,0,10,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208370 : Forces 13 101 12 [1,3,0,9,11,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300647⟩, True.intro⟩, True.intro⟩, step300648⟩, True.intro⟩, True.intro⟩, step300649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300650 : Forces 13 101 13 [1,3,0,9,0,11,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300651 : Forces 13 101 13 [1,3,12,9,0,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300652 : Forces 13 101 13 [1,3,0,9,12,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300653 : Forces 13 101 13 [1,3,0,9,0,11,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step208371 : Forces 13 101 12 [1,3,0,9,0,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300651⟩, True.intro⟩, step300652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208372 : Forces 13 101 12 [1,3,0,9,0,0,10,6,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step132164 : Forces 13 101 11 [1,3,0,9,0,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208369⟩, True.intro⟩, step208370⟩, step208371⟩, True.intro⟩, True.intro⟩, step208372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132165 : Forces 13 101 11 [1,3,0,9,0,0,0,6,10,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step72665 : Forces 13 101 10 [1,3,0,9,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step132160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132161⟩, True.intro⟩, step132162⟩, step132163⟩, step132164⟩, True.intro⟩, step132165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132166 : Forces 13 101 11 [1,3,0,0,9,0,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step132167 : Forces 13 101 11 [1,3,10,0,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step208373 : Forces 13 101 12 [1,3,0,10,9,0,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step208374 : Forces 13 101 12 [1,3,11,10,9,0,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300654 : Forces 13 101 13 [1,3,0,10,9,11,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300655 : Forces 13 101 13 [1,3,12,10,9,11,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417178 : Forces 13 101 15 [1,3,0,10,9,11,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417179 : Forces 13 101 15 [1,3,14,10,9,11,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417180 : Forces 13 101 15 [1,3,0,10,9,11,12,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375696 : Forces 13 101 14 [1,3,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300656 : Forces 13 101 13 [1,3,0,10,9,11,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375696
  decide +kernel

theorem step300657 : Forces 13 101 13 [1,3,0,10,9,11,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step208375 : Forces 13 101 12 [1,3,0,10,9,11,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300656⟩, True.intro⟩, step300657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300658 : Forces 13 101 13 [1,3,0,10,9,0,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300659 : Forces 13 101 13 [1,3,12,10,9,0,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417181 : Forces 13 101 15 [1,3,0,10,9,12,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417182 : Forces 13 101 15 [1,3,14,10,9,12,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417183 : Forces 13 101 15 [1,3,0,10,9,12,11,6,14,8,5,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step375697 : Forces 13 101 14 [1,3,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300660 : Forces 13 101 13 [1,3,0,10,9,12,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375697
  decide +kernel

theorem step417184 : Forces 13 101 15 [1,3,0,10,9,0,11,6,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417185 : Forces 13 101 15 [1,3,14,10,9,0,11,6,12,8,5,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step417186 : Forces 13 101 15 [1,3,0,10,9,14,11,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step375698 : Forces 13 101 14 [1,3,0,10,9,0,11,6,12,8,5,2] [] Required := by
  refine splitGap ?_ step417184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417185⟩, True.intro⟩, True.intro⟩, step417186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300661 : Forces 13 101 13 [1,3,0,10,9,0,11,6,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375698
  decide +kernel

theorem step208376 : Forces 13 101 12 [1,3,0,10,9,0,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300659⟩, True.intro⟩, True.intro⟩, step300660⟩, True.intro⟩, True.intro⟩, step300661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208377 : Forces 13 101 12 [1,3,0,10,9,0,0,6,11,8,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step132168 : Forces 13 101 11 [1,3,0,10,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208374⟩, True.intro⟩, True.intro⟩, step208375⟩, step208376⟩, True.intro⟩, step208377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208378 : Forces 13 101 12 [1,3,0,0,9,10,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step208379 : Forces 13 101 12 [1,3,11,0,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300662 : Forces 13 101 13 [1,3,0,11,9,10,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300663 : Forces 13 101 13 [1,3,12,11,9,10,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417187 : Forces 13 101 15 [1,3,0,11,9,10,12,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417188 : Forces 13 101 15 [1,3,14,11,9,10,12,6,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step417189 : Forces 13 101 15 [1,3,0,11,9,10,12,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step375699 : Forces 13 101 14 [1,3,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300664 : Forces 13 101 13 [1,3,0,11,9,10,12,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375699
  decide +kernel

theorem step300665 : Forces 13 101 13 [1,3,0,11,9,10,0,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208380 : Forces 13 101 12 [1,3,0,11,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300664⟩, True.intro⟩, step300665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300666 : Forces 13 101 13 [1,3,0,0,9,10,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300667 : Forces 13 101 13 [1,3,12,0,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300668 : Forces 13 101 13 [1,3,0,12,9,10,11,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300669 : Forces 13 101 13 [1,3,0,0,9,10,11,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step208381 : Forces 13 101 12 [1,3,0,0,9,10,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300667⟩, step300668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208382 : Forces 13 101 12 [1,3,0,0,9,10,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step132169 : Forces 13 101 11 [1,3,0,0,9,10,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208379⟩, step208380⟩, True.intro⟩, True.intro⟩, step208381⟩, True.intro⟩, step208382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208383 : Forces 13 101 12 [1,3,0,0,9,0,10,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step208384 : Forces 13 101 12 [1,3,11,0,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300670 : Forces 13 101 13 [1,3,0,11,9,0,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step300671 : Forces 13 101 13 [1,3,12,11,9,0,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417190 : Forces 13 101 15 [1,3,0,11,9,12,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417191 : Forces 13 101 15 [1,3,14,11,9,12,10,6,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step417192 : Forces 13 101 15 [1,3,0,11,9,12,10,6,14,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step375700 : Forces 13 101 14 [1,3,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300672 : Forces 13 101 13 [1,3,0,11,9,12,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375700
  decide +kernel

theorem step300673 : Forces 13 101 13 [1,3,0,11,9,0,10,6,12,8,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step208385 : Forces 13 101 12 [1,3,0,11,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300671⟩, True.intro⟩, True.intro⟩, step300672⟩, True.intro⟩, True.intro⟩, step300673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300674 : Forces 13 101 13 [1,3,0,0,9,11,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300675 : Forces 13 101 13 [1,3,12,0,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300676 : Forces 13 101 13 [1,3,0,12,9,11,10,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300677 : Forces 13 101 13 [1,3,0,0,9,11,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step208386 : Forces 13 101 12 [1,3,0,0,9,11,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300675⟩, step300676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208387 : Forces 13 101 12 [1,3,0,0,9,0,10,6,11,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step132170 : Forces 13 101 11 [1,3,0,0,9,0,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208384⟩, step208385⟩, True.intro⟩, step208386⟩, True.intro⟩, True.intro⟩, step208387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132171 : Forces 13 101 11 [1,3,0,0,9,0,0,6,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step72666 : Forces 13 101 10 [1,3,0,0,9,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step132166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132167⟩, step132168⟩, True.intro⟩, step132169⟩, step132170⟩, True.intro⟩, step132171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132172 : Forces 13 101 11 [1,3,0,0,0,9,0,6,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step132173 : Forces 13 101 11 [1,3,10,0,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step208388 : Forces 13 101 12 [1,3,0,10,0,9,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208389 : Forces 13 101 12 [1,3,11,10,0,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300678 : Forces 13 101 13 [1,3,0,10,11,9,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300679 : Forces 13 101 13 [1,3,12,10,11,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300680 : Forces 13 101 13 [1,3,0,10,11,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step300681 : Forces 13 101 13 [1,3,0,10,11,9,0,6,12,8,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step208390 : Forces 13 101 12 [1,3,0,10,11,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300680⟩, True.intro⟩, step300681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300682 : Forces 13 101 13 [1,3,0,10,0,9,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300683 : Forces 13 101 13 [1,3,12,10,0,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417193 : Forces 13 101 15 [1,3,0,10,12,9,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417194 : Forces 13 101 15 [1,3,14,10,12,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417195 : Forces 13 101 15 [1,3,0,10,12,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step375701 : Forces 13 101 14 [1,3,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300684 : Forces 13 101 13 [1,3,0,10,12,9,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375701
  decide +kernel

theorem step300685 : Forces 13 101 13 [1,3,0,10,0,9,11,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step208391 : Forces 13 101 12 [1,3,0,10,0,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300683⟩, True.intro⟩, step300684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208392 : Forces 13 101 12 [1,3,0,10,0,9,0,6,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step132174 : Forces 13 101 11 [1,3,0,10,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208389⟩, True.intro⟩, step208390⟩, True.intro⟩, step208391⟩, True.intro⟩, step208392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208393 : Forces 13 101 12 [1,3,0,0,10,9,0,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step208394 : Forces 13 101 12 [1,3,11,0,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300686 : Forces 13 101 13 [1,3,0,11,10,9,0,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300687 : Forces 13 101 13 [1,3,12,11,10,9,0,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step300688 : Forces 13 101 13 [1,3,0,11,10,9,12,6,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step417196 : Forces 13 101 15 [1,3,0,11,10,9,0,6,12,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step417197 : Forces 13 101 15 [1,3,14,11,10,9,0,6,12,8,5,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step417198 : Forces 13 101 15 [1,3,0,11,10,9,14,6,12,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step375702 : Forces 13 101 14 [1,3,0,11,10,9,0,6,12,8,5,2] [] Required := by
  refine splitGap ?_ step417196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300689 : Forces 13 101 13 [1,3,0,11,10,9,0,6,12,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375702
  decide +kernel

theorem step208395 : Forces 13 101 12 [1,3,0,11,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300688⟩, True.intro⟩, step300689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300690 : Forces 13 101 13 [1,3,0,0,10,9,11,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300691 : Forces 13 101 13 [1,3,12,0,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417199 : Forces 13 101 15 [1,3,0,12,10,9,11,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417200 : Forces 13 101 15 [1,3,14,12,10,9,11,6,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step417201 : Forces 13 101 15 [1,3,0,12,10,9,11,6,14,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step375703 : Forces 13 101 14 [1,3,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300692 : Forces 13 101 13 [1,3,0,12,10,9,11,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375703
  decide +kernel

theorem step300693 : Forces 13 101 13 [1,3,0,0,10,9,11,6,12,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step208396 : Forces 13 101 12 [1,3,0,0,10,9,11,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300691⟩, step300692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208397 : Forces 13 101 12 [1,3,0,0,10,9,0,6,11,8,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step132175 : Forces 13 101 11 [1,3,0,0,10,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208394⟩, step208395⟩, True.intro⟩, True.intro⟩, step208396⟩, True.intro⟩, step208397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208398 : Forces 13 101 12 [1,3,0,0,0,9,10,6,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step208399 : Forces 13 101 12 [1,3,11,0,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step300694 : Forces 13 101 13 [1,3,0,11,0,9,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300695 : Forces 13 101 13 [1,3,12,11,0,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417202 : Forces 13 101 15 [1,3,0,11,12,9,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417203 : Forces 13 101 15 [1,3,14,11,12,9,10,6,0,8,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step449763 : Forces 13 101 18 [1,3,0,11,12,9,10,6,14,8,5,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449764 : Forces 13 101 18 [1,3,17,11,12,9,10,6,14,8,5,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step446300 : Forces 13 101 17 [1,3,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine splitGap ?_ step449763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437825 : Forces 13 101 16 [1,3,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine advance 6 8 ?_ step446300
  decide +kernel

theorem step417204 : Forces 13 101 15 [1,3,0,11,12,9,10,6,14,8,5,2] [] Required := by
  refine advance 9 12 ?_ step437825
  decide +kernel

theorem step375704 : Forces 13 101 14 [1,3,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300696 : Forces 13 101 13 [1,3,0,11,12,9,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375704
  decide +kernel

theorem step300697 : Forces 13 101 13 [1,3,0,11,0,9,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step208400 : Forces 13 101 12 [1,3,0,11,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300695⟩, True.intro⟩, step300696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300698 : Forces 13 101 13 [1,3,0,0,11,9,10,6,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step300699 : Forces 13 101 13 [1,3,12,0,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step417205 : Forces 13 101 15 [1,3,0,12,11,9,10,6,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417206 : Forces 13 101 15 [1,3,14,12,11,9,10,6,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step417207 : Forces 13 101 15 [1,3,0,12,11,9,10,6,14,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step375705 : Forces 13 101 14 [1,3,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step417205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300700 : Forces 13 101 13 [1,3,0,12,11,9,10,6,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step375705
  decide +kernel

theorem step300701 : Forces 13 101 13 [1,3,0,0,11,9,10,6,12,8,5,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step208401 : Forces 13 101 12 [1,3,0,0,11,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step300698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300699⟩, step300700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208402 : Forces 13 101 12 [1,3,0,0,0,9,10,6,11,8,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step132176 : Forces 13 101 11 [1,3,0,0,0,9,10,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step208398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208399⟩, step208400⟩, step208401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132177 : Forces 13 101 11 [1,3,0,0,0,9,0,6,10,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step72667 : Forces 13 101 10 [1,3,0,0,0,9,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step132172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132173⟩, step132174⟩, step132175⟩, True.intro⟩, step132176⟩, True.intro⟩, step132177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72668 : Forces 13 101 10 [1,3,0,0,0,0,9,6,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72669 : Forces 13 101 10 [1,3,0,0,0,0,0,6,9,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33671 : Forces 13 101 9 [1,3,0,0,0,0,0,6,0,8,5,2] [] Required := by
  refine splitGap ?_ step72663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72664⟩, step72665⟩, step72666⟩, step72667⟩, step72668⟩, True.intro⟩, step72669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33672 : Forces 13 101 9 [1,3,0,0,0,0,0,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step33673 : Forces 13 101 9 [1,3,8,0,0,0,0,0,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52889e6962108)] ?_
  decide +kernel

end Pure13L101
