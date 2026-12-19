import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22543 : Forces 13 101 9 [1,2,0,0,0,0,0,7,0,4,6,5] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step22544 : Forces 13 101 9 [1,2,8,0,0,0,0,7,0,4,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step50657 : Forces 13 101 10 [1,2,0,8,0,0,0,7,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step50658 : Forces 13 101 10 [1,2,9,8,0,0,0,7,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50659 : Forces 13 101 10 [1,2,0,8,9,0,0,7,0,4,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step50660 : Forces 13 101 10 [1,2,0,8,0,9,0,7,0,4,6,5] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step253376 : Forces 13 101 13 [1,2,0,8,0,0,9,7,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step253377 : Forces 13 101 13 [1,2,12,8,0,0,9,7,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349326 : Forces 13 101 14 [1,2,0,8,12,0,9,7,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349327 : Forces 13 101 14 [1,2,13,8,12,0,9,7,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404100 : Forces 13 101 15 [1,2,0,8,12,13,9,7,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404101 : Forces 13 101 15 [1,2,14,8,12,13,9,7,0,4,6,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404102 : Forces 13 101 15 [1,2,0,8,12,13,9,7,14,4,6,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step349328 : Forces 13 101 14 [1,2,0,8,12,13,9,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step404100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349329 : Forces 13 101 14 [1,2,0,8,12,0,9,7,13,4,6,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step253378 : Forces 13 101 13 [1,2,0,8,12,0,9,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step349326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349327⟩, True.intro⟩, True.intro⟩, step349328⟩, True.intro⟩, True.intro⟩, step349329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253379 : Forces 13 101 13 [1,2,0,8,0,12,9,7,0,4,6,5] [] Required := by
  refine priced 10003 [(556,p 0x325a5025271e314824418820c2),(1111,p 0x1729281a294824418820c2)] ?_
  decide +kernel

theorem step253380 : Forces 13 101 13 [1,2,0,8,0,0,9,7,12,4,6,5] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step166020 : Forces 13 101 12 [1,2,0,8,0,0,9,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step253376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253377⟩, True.intro⟩, step253378⟩, step253379⟩, True.intro⟩, True.intro⟩, step253380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101283 : Forces 13 101 11 [1,2,0,8,0,0,9,7,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166020
  decide +kernel

theorem step50661 : Forces 13 101 10 [1,2,0,8,0,0,9,7,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101283
  decide +kernel

theorem step50662 : Forces 13 101 10 [1,2,0,8,0,0,0,7,9,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step22545 : Forces 13 101 9 [1,2,0,8,0,0,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step50657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50658⟩, True.intro⟩, step50659⟩, step50660⟩, step50661⟩, True.intro⟩, step50662⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50663 : Forces 13 101 10 [1,2,0,0,8,0,0,7,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50664 : Forces 13 101 10 [1,2,9,0,8,0,0,7,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50665 : Forces 13 101 10 [1,2,0,9,8,0,0,7,0,4,6,5] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step253381 : Forces 13 101 13 [1,2,0,0,8,9,0,7,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253382 : Forces 13 101 13 [1,2,12,0,8,9,0,7,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349330 : Forces 13 101 14 [1,2,0,12,8,9,0,7,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349331 : Forces 13 101 14 [1,2,13,12,8,9,0,7,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step349332 : Forces 13 101 14 [1,2,0,12,8,9,13,7,0,4,6,5] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step349333 : Forces 13 101 14 [1,2,0,12,8,9,0,7,13,4,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step253383 : Forces 13 101 13 [1,2,0,12,8,9,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step349330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349332⟩, True.intro⟩, step349333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253384 : Forces 13 101 13 [1,2,0,0,8,9,12,7,0,4,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step253385 : Forces 13 101 13 [1,2,0,0,8,9,0,7,12,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step166021 : Forces 13 101 12 [1,2,0,0,8,9,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step253381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253382⟩, step253383⟩, True.intro⟩, True.intro⟩, step253384⟩, True.intro⟩, step253385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101284 : Forces 13 101 11 [1,2,0,0,8,9,0,7,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166021
  decide +kernel

theorem step50666 : Forces 13 101 10 [1,2,0,0,8,9,0,7,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101284
  decide +kernel

theorem step253386 : Forces 13 101 13 [1,2,0,0,8,0,9,7,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step253387 : Forces 13 101 13 [1,2,12,0,8,0,9,7,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349334 : Forces 13 101 14 [1,2,0,12,8,0,9,7,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349335 : Forces 13 101 14 [1,2,13,12,8,0,9,7,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step404103 : Forces 13 101 15 [1,2,0,12,8,13,9,7,0,4,6,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404104 : Forces 13 101 15 [1,2,14,12,8,13,9,7,0,4,6,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404105 : Forces 13 101 15 [1,2,0,12,8,13,9,7,14,4,6,5] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step349336 : Forces 13 101 14 [1,2,0,12,8,13,9,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step404103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349337 : Forces 13 101 14 [1,2,0,12,8,0,9,7,13,4,6,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step253388 : Forces 13 101 13 [1,2,0,12,8,0,9,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step349334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349335⟩, True.intro⟩, True.intro⟩, step349336⟩, True.intro⟩, True.intro⟩, step349337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253389 : Forces 13 101 13 [1,2,0,0,8,12,9,7,0,4,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step253390 : Forces 13 101 13 [1,2,0,0,8,0,9,7,12,4,6,5] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step166022 : Forces 13 101 12 [1,2,0,0,8,0,9,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step253386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253387⟩, step253388⟩, True.intro⟩, step253389⟩, True.intro⟩, True.intro⟩, step253390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101285 : Forces 13 101 11 [1,2,0,0,8,0,9,7,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166022
  decide +kernel

theorem step50667 : Forces 13 101 10 [1,2,0,0,8,0,9,7,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101285
  decide +kernel

theorem step50668 : Forces 13 101 10 [1,2,0,0,8,0,0,7,9,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22546 : Forces 13 101 9 [1,2,0,0,8,0,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step50663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50664⟩, step50665⟩, True.intro⟩, step50666⟩, step50667⟩, True.intro⟩, step50668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50669 : Forces 13 101 10 [1,2,0,0,0,8,0,7,0,4,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step50670 : Forces 13 101 10 [1,2,9,0,0,8,0,7,0,4,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step50671 : Forces 13 101 10 [1,2,0,9,0,8,0,7,0,4,6,5] [] Required := by
  refine priced 10002 [(833,p 0xc96941120e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step253391 : Forces 13 101 13 [1,2,0,0,9,8,0,7,0,4,6,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step253392 : Forces 13 101 13 [1,2,12,0,9,8,0,7,0,4,6,5] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step349338 : Forces 13 101 14 [1,2,0,12,9,8,0,7,0,4,6,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step349339 : Forces 13 101 14 [1,2,13,12,9,8,0,7,0,4,6,5] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step349340 : Forces 13 101 14 [1,2,0,12,9,8,13,7,0,4,6,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step349341 : Forces 13 101 14 [1,2,0,12,9,8,0,7,13,4,6,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step253393 : Forces 13 101 13 [1,2,0,12,9,8,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step349338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349340⟩, True.intro⟩, step349341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253394 : Forces 13 101 13 [1,2,0,0,9,8,12,7,0,4,6,5] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step253395 : Forces 13 101 13 [1,2,0,0,9,8,0,7,12,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step166023 : Forces 13 101 12 [1,2,0,0,9,8,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step253391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253392⟩, step253393⟩, True.intro⟩, True.intro⟩, step253394⟩, True.intro⟩, step253395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101286 : Forces 13 101 11 [1,2,0,0,9,8,0,7,0,4,6,5] [] Required := by
  refine advance 10 12 ?_ step166023
  decide +kernel

theorem step50672 : Forces 13 101 10 [1,2,0,0,9,8,0,7,0,4,6,5] [] Required := by
  refine advance 9 11 ?_ step101286
  decide +kernel

theorem step50673 : Forces 13 101 10 [1,2,0,0,0,8,9,7,0,4,6,5] [] Required := by
  refine priced 10000 [(1667,p 0x2e4a5034b1c318818c2),(1666,p 0x52523491c318818c2),(1667,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step50674 : Forces 13 101 10 [1,2,0,0,0,8,0,7,9,4,6,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22547 : Forces 13 101 9 [1,2,0,0,0,8,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step50669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50670⟩, step50671⟩, step50672⟩, True.intro⟩, step50673⟩, True.intro⟩, step50674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22548 : Forces 13 101 9 [1,2,0,0,0,0,8,7,0,4,6,5] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step22549 : Forces 13 101 9 [1,2,0,0,0,0,0,7,8,4,6,5] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step10539 : Forces 13 101 8 [1,2,0,0,0,0,0,7,0,4,6,5] [] Required := by
  refine splitGap ?_ step22543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22544⟩, step22545⟩, step22546⟩, step22547⟩, step22548⟩, True.intro⟩, step22549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10540 : Forces 13 101 8 [1,2,0,0,0,0,0,0,7,4,6,5] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step1492 : Forces 13 101 6 [1,2,0,0,0,0,0,0,0,0,4,0] [5] Required := by
  refine priced 18 [(1,p 0xc98c5996594d344f2c518828c2),(1,p 0xc98c5996534d13cd24418820c2),(1,p 0xc98c5994d344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1493 : Forces 13 101 6 [1,2,5,0,0,0,0,0,0,0,4,0] [] Required := by
  refine priced 9999 [(96,p 0x64c62ccb2baa9a278c41862083102),(385,p 0x64c62ccb2aa689e68a41852082902),(384,p 0x64c62ccae9a689e58841842082102),(289,p 0x64c62ccaa9a289e58841842082102),(384,p 0x64c62ccaa9a279a58841842082102),(1026,p 0x19318b2a9a679a294a),(353,p 0x318c2a9a279a294a),(96,p 0x6318294a2279a294a),(352,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step4221 : Forces 13 101 7 [1,2,0,5,0,0,0,0,0,0,4,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca69a239482c518828c2),(1,p 0x64c62ccb29a689e314824418820c2),(1,p 0x64c62cca69a279a29481c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4222 : Forces 13 101 7 [1,2,6,5,0,0,0,0,0,0,4,0] [] Required := by
  refine priced 18 [(1,p 0x3263166596534d11ca40a51852882942),(1,p 0x64c62ccb29a689e3148),(1,p 0x64c62cca69a279a2948),(6,p 0x6318)] ?_
  decide +kernel

theorem step4223 : Forces 13 101 7 [1,2,0,5,6,0,0,0,0,0,4,0] [] Required := by
  refine priced 100 [(1,p 0x3263166596534c831441883c718828c2),(8,p 0x3263166596534c831439882c518828c2),(1,p 0x3263166594d344831439882c518828c2),(1,p 0x326316659451447314318824418820c2),(46,p 0x6318)] ?_
  decide +kernel

theorem step4224 : Forces 13 101 7 [1,2,0,5,0,6,0,0,0,0,4,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665965524e62241482c518828c2),(227,p 0x32631665955320e61e39482c518820c2),(227,p 0x32631665955320e61e394824418820c2),(455,p 0x3263166574d120e61a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step4225 : Forces 13 101 7 [1,2,0,5,0,0,6,0,0,0,4,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665964a41c9a241482c518828c2),(227,p 0x32631665954941c89e39482c518820c2),(227,p 0x32631665954941c89e394824418820c2),(455,p 0x3263166574c841c89a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step4226 : Forces 13 101 7 [1,2,0,5,0,0,0,6,0,0,4,0] [] Required := by
  refine priced 10003 [(455,p 0x32631665931282a9a241482c518828c2),(227,p 0x32631665929282689e39482c518820c2),(227,p 0x32631665929282689e394824418820c2),(455,p 0x32631665725282289a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step4227 : Forces 13 101 7 [1,2,0,5,0,0,0,0,6,0,4,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca69a239482c518828c2),(666,p 0x32631664c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step4228 : Forces 13 101 7 [1,2,0,5,0,0,0,0,0,6,4,0] [] Required := by
  refine priced 10004 [(455,p 0x326316318a32caa9a241482c518828c2),(227,p 0x326316318a32aa689e39482c518820c2),(227,p 0x326316318a32aa689e394824418820c2),(455,p 0x326316318a2e9a289a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step10541 : Forces 13 101 8 [1,2,0,5,0,0,0,0,0,0,4,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step10542 : Forces 13 101 8 [1,2,7,5,0,0,0,0,0,0,4,6] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step10543 : Forces 13 101 8 [1,2,0,5,7,0,0,0,0,0,4,6] [] Required := by
  refine priced 9999 [(219,p 0x6596574c8314418834618830c2),(491,p 0x6596534c831439882c518828c2),(328,p 0x65955344731439882c518828c2),(164,p 0xba689e318c),(109,p 0xb52889e318c),(164,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step22550 : Forces 13 101 9 [1,2,0,5,0,7,0,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step22551 : Forces 13 101 9 [1,2,8,5,0,7,0,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22552 : Forces 13 101 9 [1,2,0,5,8,7,0,0,0,0,4,6] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step50675 : Forces 13 101 10 [1,2,0,5,0,7,8,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step50676 : Forces 13 101 10 [1,2,9,5,0,7,8,0,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step50677 : Forces 13 101 10 [1,2,0,5,9,7,8,0,0,0,4,6] [] Required := by
  refine priced 9999 [(533,p 0x19657290712830841442082c518828c2),(134,p 0xcb29928388418420a2c518828c2),(533,p 0x6594c941c420c24418820c2),(133,p 0x6574c941c420c24418820c2)] ?_
  decide +kernel

theorem step166024 : Forces 13 101 12 [1,2,0,5,0,7,8,9,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166025 : Forces 13 101 12 [1,2,11,5,0,7,8,9,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step166026 : Forces 13 101 12 [1,2,0,5,11,7,8,9,0,0,4,6] [] Required := by
  refine priced 10000 [(455,p 0x32c98940b49c4a4c34618828c2),(454,p 0x32c98940949c4a4c34618828c2)] ?_
  decide +kernel

theorem step166027 : Forces 13 101 12 [1,2,0,5,0,7,8,9,11,0,4,6] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c5205a8e294626414834618830c2),(625,p 0x32629229481e394824418820c2),(625,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step166028 : Forces 13 101 12 [1,2,0,5,0,7,8,9,0,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101287 : Forces 13 101 11 [1,2,0,5,0,7,8,9,0,0,4,6] [] Required := by
  refine splitGap ?_ step166024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166025⟩, True.intro⟩, step166026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166027⟩, step166028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50678 : Forces 13 101 10 [1,2,0,5,0,7,8,9,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101287
  decide +kernel

theorem step50679 : Forces 13 101 10 [1,2,0,5,0,7,8,0,9,0,4,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step50680 : Forces 13 101 10 [1,2,0,5,0,7,8,0,0,9,4,6] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e314824418820c2),(555,p 0x8420294a),(556,p 0x4210)] ?_
  decide +kernel

theorem step22553 : Forces 13 101 9 [1,2,0,5,0,7,8,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50676⟩, True.intro⟩, step50677⟩, True.intro⟩, True.intro⟩, step50678⟩, step50679⟩, step50680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50681 : Forces 13 101 10 [1,2,0,5,0,7,0,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50682 : Forces 13 101 10 [1,2,9,5,0,7,0,8,0,0,4,6] [] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step50683 : Forces 13 101 10 [1,2,0,5,9,7,0,8,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step166029 : Forces 13 101 12 [1,2,0,5,0,7,9,8,0,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step166030 : Forces 13 101 12 [1,2,11,5,0,7,9,8,0,0,4,6] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step166031 : Forces 13 101 12 [1,2,0,5,11,7,9,8,0,0,4,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step253396 : Forces 13 101 13 [1,2,0,5,0,7,9,8,11,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253397 : Forces 13 101 13 [1,2,12,5,0,7,9,8,11,0,4,6] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step253398 : Forces 13 101 13 [1,2,0,5,12,7,9,8,11,0,4,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step253399 : Forces 13 101 13 [1,2,0,5,0,7,9,8,11,12,4,6] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step166032 : Forces 13 101 12 [1,2,0,5,0,7,9,8,11,0,4,6] [] Required := by
  refine splitGap ?_ step253396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253397⟩, True.intro⟩, step253398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253400 : Forces 13 101 13 [1,2,0,5,0,7,9,8,0,11,4,6] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step253401 : Forces 13 101 13 [1,2,12,5,0,7,9,8,0,11,4,6] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253402 : Forces 13 101 13 [1,2,0,5,12,7,9,8,0,11,4,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step253403 : Forces 13 101 13 [1,2,0,5,0,7,9,8,12,11,4,6] [] Required := by
  refine priced 9996 [(333,p 0x26414834618830c2),(1000,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step166033 : Forces 13 101 12 [1,2,0,5,0,7,9,8,0,11,4,6] [] Required := by
  refine splitGap ?_ step253400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253401⟩, True.intro⟩, step253402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101288 : Forces 13 101 11 [1,2,0,5,0,7,9,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step166029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166030⟩, True.intro⟩, step166031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166032⟩, step166033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50684 : Forces 13 101 10 [1,2,0,5,0,7,9,8,0,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101288
  decide +kernel

theorem step166034 : Forces 13 101 12 [1,2,0,5,0,7,0,8,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166035 : Forces 13 101 12 [1,2,11,5,0,7,0,8,9,0,4,6] [] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step166036 : Forces 13 101 12 [1,2,0,5,11,7,0,8,9,0,4,6] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520b92730839441c834618828c2),(454,p 0xc98a48c520992730839441c834618828c2)] ?_
  decide +kernel

theorem step253404 : Forces 13 101 13 [1,2,0,5,0,7,11,8,9,0,4,6] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step253405 : Forces 13 101 13 [1,2,12,5,0,7,11,8,9,0,4,6] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step253406 : Forces 13 101 13 [1,2,0,5,12,7,11,8,9,0,4,6] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step253407 : Forces 13 101 13 [1,2,0,5,0,7,11,8,9,12,4,6] [] Required := by
  refine priced 10005 [(50,p 0x2a494844718838c2),(148,p 0x26494844718838c2),(50,p 0x26494834618830c2),(1039,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step166037 : Forces 13 101 12 [1,2,0,5,0,7,11,8,9,0,4,6] [] Required := by
  refine splitGap ?_ step253404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253405⟩, True.intro⟩, step253406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166038 : Forces 13 101 12 [1,2,0,5,0,7,0,8,9,11,4,6] [] Required := by
  refine priced 10002 [(465,p 0x1724e622414834518828c2),(233,p 0x1324e61e394834518828c2),(232,p 0x1324e61a31482c418820c2),(233,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step101289 : Forces 13 101 11 [1,2,0,5,0,7,0,8,9,0,4,6] [] Required := by
  refine splitGap ?_ step166034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166035⟩, True.intro⟩, step166036⟩, True.intro⟩, step166037⟩, True.intro⟩, True.intro⟩, step166038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50685 : Forces 13 101 10 [1,2,0,5,0,7,0,8,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101289
  decide +kernel

theorem step166039 : Forces 13 101 12 [1,2,0,5,0,7,0,8,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166040 : Forces 13 101 12 [1,2,11,5,0,7,0,8,0,9,4,6] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step166041 : Forces 13 101 12 [1,2,0,5,11,7,0,8,0,9,4,6] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step166042 : Forces 13 101 12 [1,2,0,5,0,7,11,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166043 : Forces 13 101 12 [1,2,0,5,0,7,0,8,11,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101290 : Forces 13 101 11 [1,2,0,5,0,7,0,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step166039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166040⟩, True.intro⟩, step166041⟩, True.intro⟩, step166042⟩, True.intro⟩, step166043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50686 : Forces 13 101 10 [1,2,0,5,0,7,0,8,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101290
  decide +kernel

theorem step22554 : Forces 13 101 9 [1,2,0,5,0,7,0,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50682⟩, True.intro⟩, step50683⟩, True.intro⟩, step50684⟩, True.intro⟩, step50685⟩, step50686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22555 : Forces 13 101 9 [1,2,0,5,0,7,0,0,8,0,4,6] [] Required := by
  refine priced 16 [(1,p 0x3262925d324e61e39482c518828c2),(1,p 0x3262925d324e61e39482c418820c2)] ?_
  decide +kernel

theorem step50687 : Forces 13 101 10 [1,2,0,5,0,7,0,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step50688 : Forces 13 101 10 [1,2,9,5,0,7,0,0,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50689 : Forces 13 101 10 [1,2,0,5,9,7,0,0,0,8,4,6] [] Required := by
  refine priced 9 [(1,p 0xcae990730839439c82c518828c2),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step50690 : Forces 13 101 10 [1,2,0,5,0,7,9,0,0,8,4,6] [] Required := by
  refine priced 10002 [(1111,p 0xcaa4a0e21061e394824418820c2),(556,p 0xba6420e21061e314824418820c2),(555,p 0x8420294a),(556,p 0x4210)] ?_
  decide +kernel

theorem step166044 : Forces 13 101 12 [1,2,0,5,0,7,0,9,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step166045 : Forces 13 101 12 [1,2,11,5,0,7,0,9,0,8,4,6] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step166046 : Forces 13 101 12 [1,2,0,5,11,7,0,9,0,8,4,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step166047 : Forces 13 101 12 [1,2,0,5,0,7,11,9,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step166048 : Forces 13 101 12 [1,2,0,5,0,7,0,9,11,8,4,6] [] Required := by
  refine priced 9999 [(333,p 0x1324e622394834618820c2),(334,p 0x1324e62239482c518820c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step101291 : Forces 13 101 11 [1,2,0,5,0,7,0,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step166044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166045⟩, True.intro⟩, step166046⟩, True.intro⟩, step166047⟩, True.intro⟩, step166048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50691 : Forces 13 101 10 [1,2,0,5,0,7,0,9,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101291
  decide +kernel

theorem step50692 : Forces 13 101 10 [1,2,0,5,0,7,0,0,9,8,4,6] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step22556 : Forces 13 101 9 [1,2,0,5,0,7,0,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step50687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50688⟩, True.intro⟩, step50689⟩, True.intro⟩, step50690⟩, step50691⟩, step50692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10544 : Forces 13 101 8 [1,2,0,5,0,7,0,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22551⟩, True.intro⟩, step22552⟩, True.intro⟩, step22553⟩, step22554⟩, step22555⟩, step22556⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
