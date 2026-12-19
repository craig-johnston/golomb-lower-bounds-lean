import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24314 : Forces 13 101 9 [1,2,0,0,6,0,0,0,0,5,7,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step24315 : Forces 13 101 9 [1,2,8,0,6,0,0,0,0,5,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step54510 : Forces 13 101 10 [1,2,0,8,6,0,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step54511 : Forces 13 101 10 [1,2,9,8,6,0,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105518 : Forces 13 101 11 [1,2,0,8,6,9,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105519 : Forces 13 101 11 [1,2,10,8,6,9,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105520 : Forces 13 101 11 [1,2,0,8,6,9,10,0,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step351111 : Forces 13 101 14 [1,2,0,8,6,9,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351112 : Forces 13 101 14 [1,2,13,8,6,9,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351113 : Forces 13 101 14 [1,2,0,8,6,9,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351114 : Forces 13 101 14 [1,2,0,8,6,9,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258632 : Forces 13 101 13 [1,2,0,8,6,9,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351113⟩, True.intro⟩, step351114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171021 : Forces 13 101 12 [1,2,0,8,6,9,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258632
  decide +kernel

theorem step105521 : Forces 13 101 11 [1,2,0,8,6,9,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171021
  decide +kernel

theorem step105522 : Forces 13 101 11 [1,2,0,8,6,9,0,0,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54512 : Forces 13 101 10 [1,2,0,8,6,9,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105520⟩, step105521⟩, step105522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105523 : Forces 13 101 11 [1,2,0,8,6,0,9,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105524 : Forces 13 101 11 [1,2,10,8,6,0,9,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105525 : Forces 13 101 11 [1,2,0,8,6,10,9,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step351115 : Forces 13 101 14 [1,2,0,8,6,0,9,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351116 : Forces 13 101 14 [1,2,13,8,6,0,9,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351117 : Forces 13 101 14 [1,2,0,8,6,13,9,10,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351118 : Forces 13 101 14 [1,2,0,8,6,0,9,10,13,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258633 : Forces 13 101 13 [1,2,0,8,6,0,9,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351116⟩, True.intro⟩, True.intro⟩, step351117⟩, True.intro⟩, True.intro⟩, step351118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171022 : Forces 13 101 12 [1,2,0,8,6,0,9,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258633
  decide +kernel

theorem step105526 : Forces 13 101 11 [1,2,0,8,6,0,9,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171022
  decide +kernel

theorem step105527 : Forces 13 101 11 [1,2,0,8,6,0,9,0,10,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step54513 : Forces 13 101 10 [1,2,0,8,6,0,9,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105524⟩, True.intro⟩, True.intro⟩, step105525⟩, True.intro⟩, step105526⟩, step105527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105528 : Forces 13 101 11 [1,2,0,8,6,0,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105529 : Forces 13 101 11 [1,2,10,8,6,0,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105530 : Forces 13 101 11 [1,2,0,8,6,10,0,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step351119 : Forces 13 101 14 [1,2,0,8,6,0,10,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351120 : Forces 13 101 14 [1,2,13,8,6,0,10,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351121 : Forces 13 101 14 [1,2,0,8,6,13,10,9,0,5,7,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step351122 : Forces 13 101 14 [1,2,0,8,6,0,10,9,13,5,7,4] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step258634 : Forces 13 101 13 [1,2,0,8,6,0,10,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351120⟩, True.intro⟩, True.intro⟩, step351121⟩, True.intro⟩, True.intro⟩, step351122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171023 : Forces 13 101 12 [1,2,0,8,6,0,10,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258634
  decide +kernel

theorem step105531 : Forces 13 101 11 [1,2,0,8,6,0,10,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171023
  decide +kernel

theorem step105532 : Forces 13 101 11 [1,2,0,8,6,0,0,9,10,5,7,4] [] Required := by
  refine priced 9999 [(833,p 0x1544831439882c518828c2),(278,p 0x1344731431882c518828c2),(833,p 0x79a318a)] ?_
  decide +kernel

theorem step54514 : Forces 13 101 10 [1,2,0,8,6,0,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105529⟩, True.intro⟩, True.intro⟩, step105530⟩, step105531⟩, True.intro⟩, step105532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54515 : Forces 13 101 10 [1,2,0,8,6,0,0,0,9,5,7,4] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step24316 : Forces 13 101 9 [1,2,0,8,6,0,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54511⟩, True.intro⟩, True.intro⟩, step54512⟩, step54513⟩, step54514⟩, step54515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54516 : Forces 13 101 10 [1,2,0,0,6,8,0,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step54517 : Forces 13 101 10 [1,2,9,0,6,8,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105533 : Forces 13 101 11 [1,2,0,9,6,8,0,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105534 : Forces 13 101 11 [1,2,10,9,6,8,0,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105535 : Forces 13 101 11 [1,2,0,9,6,8,10,0,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step351123 : Forces 13 101 14 [1,2,0,9,6,8,0,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step351124 : Forces 13 101 14 [1,2,13,9,6,8,0,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351125 : Forces 13 101 14 [1,2,0,9,6,8,13,10,0,5,7,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step351126 : Forces 13 101 14 [1,2,0,9,6,8,0,10,13,5,7,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step258635 : Forces 13 101 13 [1,2,0,9,6,8,0,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351125⟩, True.intro⟩, step351126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171024 : Forces 13 101 12 [1,2,0,9,6,8,0,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258635
  decide +kernel

theorem step105536 : Forces 13 101 11 [1,2,0,9,6,8,0,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171024
  decide +kernel

theorem step105537 : Forces 13 101 11 [1,2,0,9,6,8,0,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54518 : Forces 13 101 10 [1,2,0,9,6,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105535⟩, step105536⟩, step105537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54519 : Forces 13 101 10 [1,2,0,0,6,8,9,0,0,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step105538 : Forces 13 101 11 [1,2,0,0,6,8,0,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105539 : Forces 13 101 11 [1,2,10,0,6,8,0,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105540 : Forces 13 101 11 [1,2,0,10,6,8,0,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351127 : Forces 13 101 14 [1,2,0,0,6,8,10,9,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351128 : Forces 13 101 14 [1,2,13,0,6,8,10,9,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351129 : Forces 13 101 14 [1,2,0,13,6,8,10,9,0,5,7,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step351130 : Forces 13 101 14 [1,2,0,0,6,8,10,9,13,5,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step258636 : Forces 13 101 13 [1,2,0,0,6,8,10,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step351127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351128⟩, step351129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171025 : Forces 13 101 12 [1,2,0,0,6,8,10,9,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258636
  decide +kernel

theorem step105541 : Forces 13 101 11 [1,2,0,0,6,8,10,9,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171025
  decide +kernel

theorem step105542 : Forces 13 101 11 [1,2,0,0,6,8,0,9,10,5,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step54520 : Forces 13 101 10 [1,2,0,0,6,8,0,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105539⟩, step105540⟩, True.intro⟩, True.intro⟩, step105541⟩, True.intro⟩, step105542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54521 : Forces 13 101 10 [1,2,0,0,6,8,0,0,9,5,7,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step24317 : Forces 13 101 9 [1,2,0,0,6,8,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54517⟩, step54518⟩, True.intro⟩, True.intro⟩, step54519⟩, step54520⟩, step54521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54522 : Forces 13 101 10 [1,2,0,0,6,0,8,0,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step54523 : Forces 13 101 10 [1,2,9,0,6,0,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105543 : Forces 13 101 11 [1,2,0,9,6,0,8,0,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step105544 : Forces 13 101 11 [1,2,10,9,6,0,8,0,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105545 : Forces 13 101 11 [1,2,0,9,6,10,8,0,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step351131 : Forces 13 101 14 [1,2,0,9,6,0,8,10,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351132 : Forces 13 101 14 [1,2,13,9,6,0,8,10,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404909 : Forces 13 101 15 [1,2,0,9,6,13,8,10,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404910 : Forces 13 101 15 [1,2,14,9,6,13,8,10,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404911 : Forces 13 101 15 [1,2,0,9,6,13,8,10,14,5,7,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step351133 : Forces 13 101 14 [1,2,0,9,6,13,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step404909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351134 : Forces 13 101 14 [1,2,0,9,6,0,8,10,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258637 : Forces 13 101 13 [1,2,0,9,6,0,8,10,0,5,7,4] [] Required := by
  refine splitGap ?_ step351131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351132⟩, True.intro⟩, True.intro⟩, step351133⟩, True.intro⟩, True.intro⟩, step351134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171026 : Forces 13 101 12 [1,2,0,9,6,0,8,10,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258637
  decide +kernel

theorem step105546 : Forces 13 101 11 [1,2,0,9,6,0,8,10,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171026
  decide +kernel

theorem step105547 : Forces 13 101 11 [1,2,0,9,6,0,8,0,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54524 : Forces 13 101 10 [1,2,0,9,6,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step105543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105544⟩, True.intro⟩, True.intro⟩, step105545⟩, True.intro⟩, step105546⟩, step105547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54525 : Forces 13 101 10 [1,2,0,0,6,9,8,0,0,5,7,4] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step105548 : Forces 13 101 11 [1,2,0,0,6,0,8,9,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105549 : Forces 13 101 11 [1,2,10,0,6,0,8,9,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105550 : Forces 13 101 11 [1,2,0,10,6,0,8,9,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step105551 : Forces 13 101 11 [1,2,0,0,6,10,8,9,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step105552 : Forces 13 101 11 [1,2,0,0,6,0,8,9,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step54526 : Forces 13 101 10 [1,2,0,0,6,0,8,9,0,5,7,4] [] Required := by
  refine splitGap ?_ step105548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105549⟩, step105550⟩, True.intro⟩, step105551⟩, True.intro⟩, True.intro⟩, step105552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54527 : Forces 13 101 10 [1,2,0,0,6,0,8,0,9,5,7,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step24318 : Forces 13 101 9 [1,2,0,0,6,0,8,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step54522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54523⟩, step54524⟩, True.intro⟩, step54525⟩, True.intro⟩, step54526⟩, step54527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54528 : Forces 13 101 10 [1,2,0,0,6,0,0,8,0,5,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54529 : Forces 13 101 10 [1,2,9,0,6,0,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step105553 : Forces 13 101 11 [1,2,0,9,6,0,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step105554 : Forces 13 101 11 [1,2,10,9,6,0,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105555 : Forces 13 101 11 [1,2,0,9,6,10,0,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step351135 : Forces 13 101 14 [1,2,0,9,6,0,10,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step351136 : Forces 13 101 14 [1,2,13,9,6,0,10,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step404912 : Forces 13 101 15 [1,2,0,9,6,13,10,8,0,5,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404913 : Forces 13 101 15 [1,2,14,9,6,13,10,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step404914 : Forces 13 101 15 [1,2,0,9,6,13,10,8,14,5,7,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step351137 : Forces 13 101 14 [1,2,0,9,6,13,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step404912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step351138 : Forces 13 101 14 [1,2,0,9,6,0,10,8,13,5,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step258638 : Forces 13 101 13 [1,2,0,9,6,0,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351136⟩, True.intro⟩, True.intro⟩, step351137⟩, True.intro⟩, True.intro⟩, step351138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171027 : Forces 13 101 12 [1,2,0,9,6,0,10,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258638
  decide +kernel

theorem step105556 : Forces 13 101 11 [1,2,0,9,6,0,10,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171027
  decide +kernel

theorem step105557 : Forces 13 101 11 [1,2,0,9,6,0,0,8,10,5,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step54530 : Forces 13 101 10 [1,2,0,9,6,0,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105554⟩, True.intro⟩, True.intro⟩, step105555⟩, step105556⟩, True.intro⟩, step105557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105558 : Forces 13 101 11 [1,2,0,0,6,9,0,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step105559 : Forces 13 101 11 [1,2,10,0,6,9,0,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105560 : Forces 13 101 11 [1,2,0,10,6,9,0,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step351139 : Forces 13 101 14 [1,2,0,0,6,9,10,8,0,5,7,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step351140 : Forces 13 101 14 [1,2,13,0,6,9,10,8,0,5,7,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step351141 : Forces 13 101 14 [1,2,0,13,6,9,10,8,0,5,7,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step351142 : Forces 13 101 14 [1,2,0,0,6,9,10,8,13,5,7,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step258639 : Forces 13 101 13 [1,2,0,0,6,9,10,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step351139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step351140⟩, step351141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step351142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171028 : Forces 13 101 12 [1,2,0,0,6,9,10,8,0,5,7,4] [] Required := by
  refine advance 9 11 ?_ step258639
  decide +kernel

theorem step105561 : Forces 13 101 11 [1,2,0,0,6,9,10,8,0,5,7,4] [] Required := by
  refine advance 10 12 ?_ step171028
  decide +kernel

theorem step105562 : Forces 13 101 11 [1,2,0,0,6,9,0,8,10,5,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54531 : Forces 13 101 10 [1,2,0,0,6,9,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105559⟩, step105560⟩, True.intro⟩, True.intro⟩, step105561⟩, True.intro⟩, step105562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105563 : Forces 13 101 11 [1,2,0,0,6,0,9,8,0,5,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step105564 : Forces 13 101 11 [1,2,10,0,6,0,9,8,0,5,7,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step105565 : Forces 13 101 11 [1,2,0,10,6,0,9,8,0,5,7,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step105566 : Forces 13 101 11 [1,2,0,0,6,10,9,8,0,5,7,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step105567 : Forces 13 101 11 [1,2,0,0,6,0,9,8,10,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step54532 : Forces 13 101 10 [1,2,0,0,6,0,9,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step105563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105564⟩, step105565⟩, True.intro⟩, step105566⟩, True.intro⟩, True.intro⟩, step105567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54533 : Forces 13 101 10 [1,2,0,0,6,0,0,8,9,5,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24319 : Forces 13 101 9 [1,2,0,0,6,0,0,8,0,5,7,4] [] Required := by
  refine splitGap ?_ step54528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54529⟩, step54530⟩, True.intro⟩, step54531⟩, step54532⟩, True.intro⟩, step54533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24320 : Forces 13 101 9 [1,2,0,0,6,0,0,0,8,5,7,4] [] Required := by
  refine priced 10000 [(1333,p 0xaa678e628d24418820c2),(667,p 0xaa678e628d1c318818c2)] ?_
  decide +kernel

theorem step11004 : Forces 13 101 8 [1,2,0,0,6,0,0,0,0,5,7,4] [] Required := by
  refine splitGap ?_ step24314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24315⟩, step24316⟩, True.intro⟩, step24317⟩, step24318⟩, step24319⟩, step24320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11005 : Forces 13 101 8 [1,2,0,0,0,6,0,0,0,5,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11006 : Forces 13 101 8 [1,2,7,0,0,6,0,0,0,5,0,4] [] Required := by
  refine priced 10005 [(455,p 0xc98b51965528e62278c41862083102),(454,p 0xc98b51555120e61a58841842082102),(455,p 0x3262d45534473986922106),(454,p 0xc96b51544f1ce61a2108),(455,p 0xc96b51344f1ce61a2108)] ?_
  decide +kernel

theorem step24321 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step24322 : Forces 13 101 9 [1,2,8,7,0,6,0,0,0,5,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step54534 : Forces 13 101 10 [1,2,0,7,8,6,0,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step54535 : Forces 13 101 10 [1,2,9,7,8,6,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step54536 : Forces 13 101 10 [1,2,0,7,8,6,9,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54537 : Forces 13 101 10 [1,2,0,7,8,6,0,9,0,5,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step54538 : Forces 13 101 10 [1,2,0,7,8,6,0,0,9,5,0,4] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step54539 : Forces 13 101 10 [1,2,0,7,8,6,0,0,0,5,9,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step24323 : Forces 13 101 9 [1,2,0,7,8,6,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54536⟩, step54537⟩, step54538⟩, True.intro⟩, step54539⟩, True.intro⟩
  decide +kernel

theorem step54540 : Forces 13 101 10 [1,2,0,7,0,6,8,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step54541 : Forces 13 101 10 [1,2,9,7,0,6,8,0,0,5,0,4] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step54542 : Forces 13 101 10 [1,2,0,7,9,6,8,0,0,5,0,4] [] Required := by
  refine priced 10002 [(278,p 0x3262d46592907148308414420834618830c2),(278,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step105568 : Forces 13 101 11 [1,2,0,7,0,6,8,9,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105569 : Forces 13 101 11 [1,2,10,7,0,6,8,9,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step105570 : Forces 13 101 11 [1,2,0,7,10,6,8,9,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step105571 : Forces 13 101 11 [1,2,0,7,0,6,8,9,10,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step105572 : Forces 13 101 11 [1,2,0,7,0,6,8,9,0,5,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step54543 : Forces 13 101 10 [1,2,0,7,0,6,8,9,0,5,0,4] [] Required := by
  refine splitGap ?_ step105568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105569⟩, True.intro⟩, step105570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105571⟩, True.intro⟩, step105572⟩, True.intro⟩
  decide +kernel

theorem step54544 : Forces 13 101 10 [1,2,0,7,0,6,8,0,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54545 : Forces 13 101 10 [1,2,0,7,0,6,8,0,0,5,9,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step24324 : Forces 13 101 9 [1,2,0,7,0,6,8,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54541⟩, True.intro⟩, step54542⟩, True.intro⟩, True.intro⟩, step54543⟩, step54544⟩, True.intro⟩, step54545⟩, True.intro⟩
  decide +kernel

theorem step54546 : Forces 13 101 10 [1,2,0,7,0,6,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54547 : Forces 13 101 10 [1,2,9,7,0,6,0,8,0,5,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step54548 : Forces 13 101 10 [1,2,0,7,9,6,0,8,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step105573 : Forces 13 101 11 [1,2,0,7,0,6,9,8,0,5,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step105574 : Forces 13 101 11 [1,2,10,7,0,6,9,8,0,5,0,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step105575 : Forces 13 101 11 [1,2,0,7,10,6,9,8,0,5,0,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step105576 : Forces 13 101 11 [1,2,0,7,0,6,9,8,10,5,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step105577 : Forces 13 101 11 [1,2,0,7,0,6,9,8,0,5,10,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step54549 : Forces 13 101 10 [1,2,0,7,0,6,9,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step105573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105574⟩, True.intro⟩, step105575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105576⟩, True.intro⟩, step105577⟩, True.intro⟩
  decide +kernel

theorem step54550 : Forces 13 101 10 [1,2,0,7,0,6,0,8,9,5,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step105578 : Forces 13 101 11 [1,2,0,7,0,6,0,8,0,5,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105579 : Forces 13 101 11 [1,2,10,7,0,6,0,8,0,5,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step105580 : Forces 13 101 11 [1,2,0,7,10,6,0,8,0,5,9,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step105581 : Forces 13 101 11 [1,2,0,7,0,6,10,8,0,5,9,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step105582 : Forces 13 101 11 [1,2,0,7,0,6,0,8,10,5,9,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step54551 : Forces 13 101 10 [1,2,0,7,0,6,0,8,0,5,9,4] [] Required := by
  refine splitGap ?_ step105578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105579⟩, True.intro⟩, step105580⟩, True.intro⟩, step105581⟩, True.intro⟩, step105582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24325 : Forces 13 101 9 [1,2,0,7,0,6,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54547⟩, True.intro⟩, step54548⟩, True.intro⟩, step54549⟩, True.intro⟩, step54550⟩, True.intro⟩, step54551⟩, True.intro⟩
  decide +kernel

theorem step24326 : Forces 13 101 9 [1,2,0,7,0,6,0,0,8,5,0,4] [] Required := by
  refine priced 10003 [(278,p 0x64c5a862d265728e626414834618830c2),(278,p 0x64c5a862d255320e61e394824418820c2),(833,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step54552 : Forces 13 101 10 [1,2,0,7,0,6,0,0,0,5,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step54553 : Forces 13 101 10 [1,2,9,7,0,6,0,0,0,5,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step105583 : Forces 13 101 11 [1,2,0,7,9,6,0,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step105584 : Forces 13 101 11 [1,2,10,7,9,6,0,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105585 : Forces 13 101 11 [1,2,0,7,9,6,10,0,0,5,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step171029 : Forces 13 101 12 [1,2,0,7,9,6,0,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step171030 : Forces 13 101 12 [1,2,11,7,9,6,0,10,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171031 : Forces 13 101 12 [1,2,0,7,9,6,11,10,0,5,8,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step171032 : Forces 13 101 12 [1,2,0,7,9,6,0,10,11,5,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step105586 : Forces 13 101 11 [1,2,0,7,9,6,0,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step171029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171031⟩, True.intro⟩, step171032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105587 : Forces 13 101 11 [1,2,0,7,9,6,0,0,10,5,8,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step54554 : Forces 13 101 10 [1,2,0,7,9,6,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step105585⟩, step105586⟩, step105587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105588 : Forces 13 101 11 [1,2,0,7,0,6,9,0,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step105589 : Forces 13 101 11 [1,2,10,7,0,6,9,0,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105590 : Forces 13 101 11 [1,2,0,7,10,6,9,0,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171033 : Forces 13 101 12 [1,2,0,7,0,6,9,10,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171034 : Forces 13 101 12 [1,2,11,7,0,6,9,10,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171035 : Forces 13 101 12 [1,2,0,7,11,6,9,10,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step171036 : Forces 13 101 12 [1,2,0,7,0,6,9,10,11,5,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step105591 : Forces 13 101 11 [1,2,0,7,0,6,9,10,0,5,8,4] [] Required := by
  refine splitGap ?_ step171033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171034⟩, True.intro⟩, step171035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105592 : Forces 13 101 11 [1,2,0,7,0,6,9,0,10,5,8,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step54555 : Forces 13 101 10 [1,2,0,7,0,6,9,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step105588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105589⟩, True.intro⟩, step105590⟩, True.intro⟩, True.intro⟩, step105591⟩, step105592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105593 : Forces 13 101 11 [1,2,0,7,0,6,0,9,0,5,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step105594 : Forces 13 101 11 [1,2,10,7,0,6,0,9,0,5,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step105595 : Forces 13 101 11 [1,2,0,7,10,6,0,9,0,5,8,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step171037 : Forces 13 101 12 [1,2,0,7,0,6,10,9,0,5,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step171038 : Forces 13 101 12 [1,2,11,7,0,6,10,9,0,5,8,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step171039 : Forces 13 101 12 [1,2,0,7,11,6,10,9,0,5,8,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step171040 : Forces 13 101 12 [1,2,0,7,0,6,10,9,11,5,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105596 : Forces 13 101 11 [1,2,0,7,0,6,10,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step171037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171038⟩, True.intro⟩, step171039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step105597 : Forces 13 101 11 [1,2,0,7,0,6,0,9,10,5,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step54556 : Forces 13 101 10 [1,2,0,7,0,6,0,9,0,5,8,4] [] Required := by
  refine splitGap ?_ step105593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step105594⟩, True.intro⟩, step105595⟩, True.intro⟩, step105596⟩, True.intro⟩, step105597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54557 : Forces 13 101 10 [1,2,0,7,0,6,0,0,9,5,8,4] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step24327 : Forces 13 101 9 [1,2,0,7,0,6,0,0,0,5,8,4] [] Required := by
  refine splitGap ?_ step54552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54553⟩, True.intro⟩, step54554⟩, True.intro⟩, step54555⟩, step54556⟩, step54557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11007 : Forces 13 101 8 [1,2,0,7,0,6,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24322⟩, True.intro⟩, step24323⟩, True.intro⟩, step24324⟩, step24325⟩, step24326⟩, True.intro⟩, step24327⟩, True.intro⟩
  decide +kernel

theorem step24328 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,5,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step24329 : Forces 13 101 9 [1,2,8,0,7,6,0,0,0,5,0,4] [] Required := by
  refine priced 10003 [(741,p 0x64c5a8cb2a92730839478c41862083102),(370,p 0x3262d45513c73982108),(370,p 0x192d6a2a89e39cc),(371,p 0xc5ac9a239ce),(741,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step54558 : Forces 13 101 10 [1,2,0,8,7,6,0,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step54559 : Forces 13 101 10 [1,2,9,8,7,6,0,0,0,5,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step54560 : Forces 13 101 10 [1,2,0,8,7,6,9,0,0,5,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step54561 : Forces 13 101 10 [1,2,0,8,7,6,0,9,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step54562 : Forces 13 101 10 [1,2,0,8,7,6,0,0,9,5,0,4] [] Required := by
  refine priced 9998 [(833,p 0x3262d4316932a92730839439c834618830c2),(834,p 0x64b5a889e39cc)] ?_
  decide +kernel

theorem step54563 : Forces 13 101 10 [1,2,0,8,7,6,0,0,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24330 : Forces 13 101 9 [1,2,0,8,7,6,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54560⟩, step54561⟩, step54562⟩, True.intro⟩, step54563⟩, True.intro⟩
  decide +kernel

theorem step54564 : Forces 13 101 10 [1,2,0,0,7,6,8,0,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step54565 : Forces 13 101 10 [1,2,9,0,7,6,8,0,0,5,0,4] [] Required := by
  refine priced 5000 [(330,p 0x3262d4655290712830841478a41852082902),(236,p 0xc98b5154c841c58841842082102),(283,p 0xc98b5154c841c2108),(236,p 0xc98b51544841c2108)] ?_
  decide +kernel

theorem step54566 : Forces 13 101 10 [1,2,0,9,7,6,8,0,0,5,0,4] [] Required := by
  refine priced 9999 [(476,p 0x3262d4659310714830a41442083c718838c2),(953,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step54567 : Forces 13 101 10 [1,2,0,0,7,6,8,9,0,5,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step54568 : Forces 13 101 10 [1,2,0,0,7,6,8,0,9,5,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step54569 : Forces 13 101 10 [1,2,0,0,7,6,8,0,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24331 : Forces 13 101 9 [1,2,0,0,7,6,8,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step54564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54565⟩, step54566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54567⟩, step54568⟩, True.intro⟩, step54569⟩, True.intro⟩
  decide +kernel

theorem step54570 : Forces 13 101 10 [1,2,0,0,7,6,0,8,0,5,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step54571 : Forces 13 101 10 [1,2,9,0,7,6,0,8,0,5,0,4] [] Required := by
  refine priced 5002 [(349,p 0x3262d464c4a0a92730839478c41862083102),(116,p 0x19316a2a4a504473982108),(349,p 0x64c5a852524473982108),(116,p 0xc96b5094a439ce)] ?_
  decide +kernel

theorem step54572 : Forces 13 101 10 [1,2,0,9,7,6,0,8,0,5,0,4] [] Required := by
  refine priced 5000 [(86,p 0x3262d464c4a0b94730939441c834618830c2),(259,p 0x3262d464c4a0a92730839441c834618830c2),(86,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step54573 : Forces 13 101 10 [1,2,0,0,7,6,9,8,0,5,0,4] [] Required := by
  refine priced 10006 [(556,p 0x19316a326250292714931134618830c2),(1111,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step54574 : Forces 13 101 10 [1,2,0,0,7,6,0,8,9,5,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step54575 : Forces 13 101 10 [1,2,0,0,7,6,0,8,0,5,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step24332 : Forces 13 101 9 [1,2,0,0,7,6,0,8,0,5,0,4] [] Required := by
  refine splitGap ?_ step54570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54571⟩, step54572⟩, True.intro⟩, True.intro⟩, step54573⟩, True.intro⟩, step54574⟩, True.intro⟩, step54575⟩, True.intro⟩
  decide +kernel

theorem step24333 : Forces 13 101 9 [1,2,0,0,7,6,0,0,8,5,0,4] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step24334 : Forces 13 101 9 [1,2,0,0,7,6,0,0,0,5,8,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step11008 : Forces 13 101 8 [1,2,0,0,7,6,0,0,0,5,0,4] [] Required := by
  refine splitGap ?_ step24328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24329⟩, step24330⟩, True.intro⟩, True.intro⟩, step24331⟩, step24332⟩, step24333⟩, True.intro⟩, step24334⟩, True.intro⟩
  decide +kernel

end Pure13L101
