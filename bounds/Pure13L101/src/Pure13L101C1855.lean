import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45620 : Forces 13 101 9 [2,1,0,0,0,0,7,0,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45621 : Forces 13 101 9 [2,1,8,0,0,0,7,0,0,6,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157447 : Forces 13 101 11 [2,1,0,8,0,0,7,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157448 : Forces 13 101 11 [2,1,10,8,0,0,7,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335680 : Forces 13 101 13 [2,1,0,8,10,0,7,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335681 : Forces 13 101 13 [2,1,12,8,10,0,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397117 : Forces 13 101 14 [2,1,0,8,10,12,7,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step397118 : Forces 13 101 14 [2,1,13,8,10,12,7,0,0,6,5,4] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step429560 : Forces 13 101 15 [2,1,0,8,10,12,7,13,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429561 : Forces 13 101 15 [2,1,14,8,10,12,7,13,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429562 : Forces 13 101 15 [2,1,0,8,10,12,7,13,14,6,5,4] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step397119 : Forces 13 101 14 [2,1,0,8,10,12,7,13,0,6,5,4] [] Required := by
  refine splitGap ?_ step429560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397120 : Forces 13 101 14 [2,1,0,8,10,12,7,0,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step335682 : Forces 13 101 13 [2,1,0,8,10,12,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step397117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397119⟩, step397120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397121 : Forces 13 101 14 [2,1,0,8,10,0,7,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397122 : Forces 13 101 14 [2,1,13,8,10,0,7,12,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429563 : Forces 13 101 15 [2,1,0,8,10,13,7,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429564 : Forces 13 101 15 [2,1,14,8,10,13,7,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429565 : Forces 13 101 15 [2,1,0,8,10,13,7,12,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step397123 : Forces 13 101 14 [2,1,0,8,10,13,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step429563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397124 : Forces 13 101 14 [2,1,0,8,10,0,7,12,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step335683 : Forces 13 101 13 [2,1,0,8,10,0,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step397121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397122⟩, True.intro⟩, True.intro⟩, step397123⟩, True.intro⟩, True.intro⟩, step397124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335684 : Forces 13 101 13 [2,1,0,8,10,0,7,0,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step240189 : Forces 13 101 12 [2,1,0,8,10,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step335680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335681⟩, True.intro⟩, True.intro⟩, step335682⟩, True.intro⟩, step335683⟩, step335684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157449 : Forces 13 101 11 [2,1,0,8,10,0,7,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240189
  decide +kernel

theorem step335685 : Forces 13 101 13 [2,1,0,8,0,10,7,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step335686 : Forces 13 101 13 [2,1,12,8,0,10,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397125 : Forces 13 101 14 [2,1,0,8,12,10,7,0,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step397126 : Forces 13 101 14 [2,1,13,8,12,10,7,0,0,6,5,4] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step397127 : Forces 13 101 14 [2,1,0,8,12,10,7,13,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step429566 : Forces 13 101 15 [2,1,0,8,12,10,7,0,13,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step429567 : Forces 13 101 15 [2,1,14,8,12,10,7,0,13,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step448947 : Forces 13 101 17 [2,1,0,8,12,10,7,14,13,6,5,4] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448948 : Forces 13 101 17 [2,1,16,8,12,10,7,14,13,6,5,4] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step443413 : Forces 13 101 16 [2,1,0,8,12,10,7,14,13,6,5,4] [] Required := by
  refine splitGap ?_ step448947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429568 : Forces 13 101 15 [2,1,0,8,12,10,7,14,13,6,5,4] [] Required := by
  refine advance 9 12 ?_ step443413
  decide +kernel

theorem step397128 : Forces 13 101 14 [2,1,0,8,12,10,7,0,13,6,5,4] [] Required := by
  refine splitGap ?_ step429566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335687 : Forces 13 101 13 [2,1,0,8,12,10,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step397125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397127⟩, step397128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397129 : Forces 13 101 14 [2,1,0,8,0,10,7,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397130 : Forces 13 101 14 [2,1,13,8,0,10,7,12,0,6,5,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step429569 : Forces 13 101 15 [2,1,0,8,13,10,7,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429570 : Forces 13 101 15 [2,1,14,8,13,10,7,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429571 : Forces 13 101 15 [2,1,0,8,13,10,7,12,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397131 : Forces 13 101 14 [2,1,0,8,13,10,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step429569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397132 : Forces 13 101 14 [2,1,0,8,0,10,7,12,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step335688 : Forces 13 101 13 [2,1,0,8,0,10,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step397129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397130⟩, True.intro⟩, step397131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335689 : Forces 13 101 13 [2,1,0,8,0,10,7,0,12,6,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step240190 : Forces 13 101 12 [2,1,0,8,0,10,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step335685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335686⟩, True.intro⟩, step335687⟩, True.intro⟩, True.intro⟩, step335688⟩, step335689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157450 : Forces 13 101 11 [2,1,0,8,0,10,7,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240190
  decide +kernel

theorem step335690 : Forces 13 101 13 [2,1,0,8,0,0,7,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step335691 : Forces 13 101 13 [2,1,12,8,0,0,7,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397133 : Forces 13 101 14 [2,1,0,8,12,0,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397134 : Forces 13 101 14 [2,1,13,8,12,0,7,10,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step397135 : Forces 13 101 14 [2,1,0,8,12,13,7,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step397136 : Forces 13 101 14 [2,1,0,8,12,0,7,10,13,6,5,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step335692 : Forces 13 101 13 [2,1,0,8,12,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step397133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397134⟩, True.intro⟩, True.intro⟩, step397135⟩, True.intro⟩, True.intro⟩, step397136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397137 : Forces 13 101 14 [2,1,0,8,0,12,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397138 : Forces 13 101 14 [2,1,13,8,0,12,7,10,0,6,5,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step429572 : Forces 13 101 15 [2,1,0,8,13,12,7,10,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429573 : Forces 13 101 15 [2,1,14,8,13,12,7,10,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429574 : Forces 13 101 15 [2,1,0,8,13,12,7,10,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397139 : Forces 13 101 14 [2,1,0,8,13,12,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step429572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397140 : Forces 13 101 14 [2,1,0,8,0,12,7,10,13,6,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step335693 : Forces 13 101 13 [2,1,0,8,0,12,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step397137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397138⟩, True.intro⟩, step397139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335694 : Forces 13 101 13 [2,1,0,8,0,0,7,10,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step240191 : Forces 13 101 12 [2,1,0,8,0,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step335690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335691⟩, True.intro⟩, step335692⟩, step335693⟩, True.intro⟩, True.intro⟩, step335694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157451 : Forces 13 101 11 [2,1,0,8,0,0,7,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240191
  decide +kernel

theorem step157452 : Forces 13 101 11 [2,1,0,8,0,0,7,0,10,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c79e314824418820c2),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step93757 : Forces 13 101 10 [2,1,0,8,0,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step157447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157448⟩, True.intro⟩, step157449⟩, step157450⟩, True.intro⟩, step157451⟩, step157452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45622 : Forces 13 101 9 [2,1,0,8,0,0,7,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93757
  decide +kernel

theorem step157453 : Forces 13 101 11 [2,1,0,0,8,0,7,0,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157454 : Forces 13 101 11 [2,1,10,0,8,0,7,0,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335695 : Forces 13 101 13 [2,1,0,10,8,0,7,0,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step335696 : Forces 13 101 13 [2,1,12,10,8,0,7,0,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step335697 : Forces 13 101 13 [2,1,0,10,8,12,7,0,0,6,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xaa2420e1c318818c2),(3334,p 0x264210)] ?_
  decide +kernel

theorem step397141 : Forces 13 101 14 [2,1,0,10,8,0,7,12,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397142 : Forces 13 101 14 [2,1,13,10,8,0,7,12,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429575 : Forces 13 101 15 [2,1,0,10,8,13,7,12,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429576 : Forces 13 101 15 [2,1,14,10,8,13,7,12,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429577 : Forces 13 101 15 [2,1,0,10,8,13,7,12,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step397143 : Forces 13 101 14 [2,1,0,10,8,13,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step429575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397144 : Forces 13 101 14 [2,1,0,10,8,0,7,12,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step335698 : Forces 13 101 13 [2,1,0,10,8,0,7,12,0,6,5,4] [] Required := by
  refine splitGap ?_ step397141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397142⟩, True.intro⟩, True.intro⟩, step397143⟩, True.intro⟩, True.intro⟩, step397144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335699 : Forces 13 101 13 [2,1,0,10,8,0,7,0,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step240192 : Forces 13 101 12 [2,1,0,10,8,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step335695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335696⟩, True.intro⟩, True.intro⟩, step335697⟩, True.intro⟩, step335698⟩, step335699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157455 : Forces 13 101 11 [2,1,0,10,8,0,7,0,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240192
  decide +kernel

theorem step157456 : Forces 13 101 11 [2,1,0,0,8,10,7,0,0,6,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x32990838b1c318818c2),(2222,p 0x2a890838b1c318818c2),(2223,p 0x84202108)] ?_
  decide +kernel

theorem step335700 : Forces 13 101 13 [2,1,0,0,8,0,7,10,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step335701 : Forces 13 101 13 [2,1,12,0,8,0,7,10,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397145 : Forces 13 101 14 [2,1,0,12,8,0,7,10,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397146 : Forces 13 101 14 [2,1,13,12,8,0,7,10,0,6,5,4] [] Required := by
  refine priced 10000 [(1667,p 0x1725281e318a),(1666,p 0x29291e318a)] ?_
  decide +kernel

theorem step397147 : Forces 13 101 14 [2,1,0,12,8,13,7,10,0,6,5,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step397148 : Forces 13 101 14 [2,1,0,12,8,0,7,10,13,6,5,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step335702 : Forces 13 101 13 [2,1,0,12,8,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step397145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397146⟩, True.intro⟩, True.intro⟩, step397147⟩, True.intro⟩, True.intro⟩, step397148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335703 : Forces 13 101 13 [2,1,0,0,8,12,7,10,0,6,5,4] [] Required := by
  refine priced 10000 [(1667,p 0xb92940b1c318818c2),(1666,p 0x14948b1c318818c2)] ?_
  decide +kernel

theorem step335704 : Forces 13 101 13 [2,1,0,0,8,0,7,10,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step240193 : Forces 13 101 12 [2,1,0,0,8,0,7,10,0,6,5,4] [] Required := by
  refine splitGap ?_ step335700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335701⟩, step335702⟩, True.intro⟩, step335703⟩, True.intro⟩, True.intro⟩, step335704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157457 : Forces 13 101 11 [2,1,0,0,8,0,7,10,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240193
  decide +kernel

theorem step157458 : Forces 13 101 11 [2,1,0,0,8,0,7,0,10,6,5,4] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93758 : Forces 13 101 10 [2,1,0,0,8,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step157453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157454⟩, step157455⟩, True.intro⟩, step157456⟩, True.intro⟩, step157457⟩, step157458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45623 : Forces 13 101 9 [2,1,0,0,8,0,7,0,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93758
  decide +kernel

theorem step45624 : Forces 13 101 9 [2,1,0,0,0,8,7,0,0,6,5,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step45625 : Forces 13 101 9 [2,1,0,0,0,0,7,8,0,6,5,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step45626 : Forces 13 101 9 [2,1,0,0,0,0,7,0,8,6,5,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20085 : Forces 13 101 8 [2,1,0,0,0,0,7,0,0,6,5,4] [] Required := by
  refine splitGap ?_ step45620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45621⟩, step45622⟩, step45623⟩, step45624⟩, True.intro⟩, step45625⟩, step45626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45627 : Forces 13 101 9 [2,1,0,0,0,0,0,7,0,6,5,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step45628 : Forces 13 101 9 [2,1,8,0,0,0,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157459 : Forces 13 101 11 [2,1,0,8,0,0,0,7,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step157460 : Forces 13 101 11 [2,1,10,8,0,0,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step157461 : Forces 13 101 11 [2,1,0,8,10,0,0,7,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step157462 : Forces 13 101 11 [2,1,0,8,0,10,0,7,0,6,5,4] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step335705 : Forces 13 101 13 [2,1,0,8,0,0,10,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step335706 : Forces 13 101 13 [2,1,12,8,0,0,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397149 : Forces 13 101 14 [2,1,0,8,12,0,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397150 : Forces 13 101 14 [2,1,13,8,12,0,10,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x29291e318a)] ?_
  decide +kernel

theorem step429578 : Forces 13 101 15 [2,1,0,8,12,13,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429579 : Forces 13 101 15 [2,1,14,8,12,13,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429580 : Forces 13 101 15 [2,1,0,8,12,13,10,7,14,6,5,4] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step397151 : Forces 13 101 14 [2,1,0,8,12,13,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step429578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397152 : Forces 13 101 14 [2,1,0,8,12,0,10,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step335707 : Forces 13 101 13 [2,1,0,8,12,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397150⟩, True.intro⟩, True.intro⟩, step397151⟩, True.intro⟩, True.intro⟩, step397152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397153 : Forces 13 101 14 [2,1,0,8,0,12,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397154 : Forces 13 101 14 [2,1,13,8,0,12,10,7,0,6,5,4] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step429581 : Forces 13 101 15 [2,1,0,8,13,12,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429582 : Forces 13 101 15 [2,1,14,8,13,12,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429583 : Forces 13 101 15 [2,1,0,8,13,12,10,7,14,6,5,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step397155 : Forces 13 101 14 [2,1,0,8,13,12,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step429581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397156 : Forces 13 101 14 [2,1,0,8,0,12,10,7,13,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step335708 : Forces 13 101 13 [2,1,0,8,0,12,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397154⟩, True.intro⟩, step397155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335709 : Forces 13 101 13 [2,1,0,8,0,0,10,7,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step240194 : Forces 13 101 12 [2,1,0,8,0,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step335705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335706⟩, True.intro⟩, step335707⟩, step335708⟩, True.intro⟩, True.intro⟩, step335709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157463 : Forces 13 101 11 [2,1,0,8,0,0,10,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240194
  decide +kernel

theorem step157464 : Forces 13 101 11 [2,1,0,8,0,0,0,7,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step93759 : Forces 13 101 10 [2,1,0,8,0,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step157459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157460⟩, True.intro⟩, step157461⟩, step157462⟩, step157463⟩, True.intro⟩, step157464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45629 : Forces 13 101 9 [2,1,0,8,0,0,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93759
  decide +kernel

theorem step157465 : Forces 13 101 11 [2,1,0,0,8,0,0,7,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step157466 : Forces 13 101 11 [2,1,10,0,8,0,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335710 : Forces 13 101 13 [2,1,0,10,8,0,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step335711 : Forces 13 101 13 [2,1,12,10,8,0,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397157 : Forces 13 101 14 [2,1,0,10,8,12,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397158 : Forces 13 101 14 [2,1,13,10,8,12,0,7,0,6,5,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step397159 : Forces 13 101 14 [2,1,0,10,8,12,13,7,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step397160 : Forces 13 101 14 [2,1,0,10,8,12,0,7,13,6,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step335712 : Forces 13 101 13 [2,1,0,10,8,12,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397159⟩, True.intro⟩, step397160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397161 : Forces 13 101 14 [2,1,0,10,8,0,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397162 : Forces 13 101 14 [2,1,13,10,8,0,12,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x1525281a318a)] ?_
  decide +kernel

theorem step429584 : Forces 13 101 15 [2,1,0,10,8,13,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429585 : Forces 13 101 15 [2,1,14,10,8,13,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429586 : Forces 13 101 15 [2,1,0,10,8,13,12,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step397163 : Forces 13 101 14 [2,1,0,10,8,13,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step429584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397164 : Forces 13 101 14 [2,1,0,10,8,0,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step335713 : Forces 13 101 13 [2,1,0,10,8,0,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397162⟩, True.intro⟩, True.intro⟩, step397163⟩, True.intro⟩, True.intro⟩, step397164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335714 : Forces 13 101 13 [2,1,0,10,8,0,0,7,12,6,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step240195 : Forces 13 101 12 [2,1,0,10,8,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step335710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335711⟩, True.intro⟩, True.intro⟩, step335712⟩, step335713⟩, True.intro⟩, step335714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157467 : Forces 13 101 11 [2,1,0,10,8,0,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240195
  decide +kernel

theorem step335715 : Forces 13 101 13 [2,1,0,0,8,10,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step335716 : Forces 13 101 13 [2,1,12,0,8,10,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397165 : Forces 13 101 14 [2,1,0,12,8,10,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397166 : Forces 13 101 14 [2,1,13,12,8,10,0,7,0,6,5,4] [] Required := by
  refine priced 8 [(1,p 0x32625044839841ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step397167 : Forces 13 101 14 [2,1,0,12,8,10,13,7,0,6,5,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step397168 : Forces 13 101 14 [2,1,0,12,8,10,0,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step335717 : Forces 13 101 13 [2,1,0,12,8,10,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397167⟩, True.intro⟩, step397168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335718 : Forces 13 101 13 [2,1,0,0,8,10,12,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step335719 : Forces 13 101 13 [2,1,0,0,8,10,0,7,12,6,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step240196 : Forces 13 101 12 [2,1,0,0,8,10,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step335715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335716⟩, step335717⟩, True.intro⟩, True.intro⟩, step335718⟩, True.intro⟩, step335719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157468 : Forces 13 101 11 [2,1,0,0,8,10,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240196
  decide +kernel

theorem step335720 : Forces 13 101 13 [2,1,0,0,8,0,10,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step335721 : Forces 13 101 13 [2,1,12,0,8,0,10,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397169 : Forces 13 101 14 [2,1,0,12,8,0,10,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step397170 : Forces 13 101 14 [2,1,13,12,8,0,10,7,0,6,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step429587 : Forces 13 101 15 [2,1,0,12,8,13,10,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429588 : Forces 13 101 15 [2,1,14,12,8,13,10,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429589 : Forces 13 101 15 [2,1,0,12,8,13,10,7,14,6,5,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step397171 : Forces 13 101 14 [2,1,0,12,8,13,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step429587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397172 : Forces 13 101 14 [2,1,0,12,8,0,10,7,13,6,5,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step335722 : Forces 13 101 13 [2,1,0,12,8,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397170⟩, True.intro⟩, True.intro⟩, step397171⟩, True.intro⟩, True.intro⟩, step397172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335723 : Forces 13 101 13 [2,1,0,0,8,12,10,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step335724 : Forces 13 101 13 [2,1,0,0,8,0,10,7,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step240197 : Forces 13 101 12 [2,1,0,0,8,0,10,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step335720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335721⟩, step335722⟩, True.intro⟩, step335723⟩, True.intro⟩, True.intro⟩, step335724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157469 : Forces 13 101 11 [2,1,0,0,8,0,10,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240197
  decide +kernel

theorem step157470 : Forces 13 101 11 [2,1,0,0,8,0,0,7,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step93760 : Forces 13 101 10 [2,1,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step157465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157466⟩, step157467⟩, True.intro⟩, step157468⟩, step157469⟩, True.intro⟩, step157470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45630 : Forces 13 101 9 [2,1,0,0,8,0,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93760
  decide +kernel

theorem step157471 : Forces 13 101 11 [2,1,0,0,0,8,0,7,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step157472 : Forces 13 101 11 [2,1,10,0,0,8,0,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step335725 : Forces 13 101 13 [2,1,0,10,0,8,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step335726 : Forces 13 101 13 [2,1,12,10,0,8,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397173 : Forces 13 101 14 [2,1,0,10,12,8,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397174 : Forces 13 101 14 [2,1,13,10,12,8,0,7,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step397175 : Forces 13 101 14 [2,1,0,10,12,8,13,7,0,6,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step397176 : Forces 13 101 14 [2,1,0,10,12,8,0,7,13,6,5,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step335727 : Forces 13 101 13 [2,1,0,10,12,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397175⟩, True.intro⟩, step397176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397177 : Forces 13 101 14 [2,1,0,10,0,8,12,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step397178 : Forces 13 101 14 [2,1,13,10,0,8,12,7,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x32625025271e3148),(3,p 0x294a)] ?_
  decide +kernel

theorem step429590 : Forces 13 101 15 [2,1,0,10,13,8,12,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429591 : Forces 13 101 15 [2,1,14,10,13,8,12,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429592 : Forces 13 101 15 [2,1,0,10,13,8,12,7,14,6,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step397179 : Forces 13 101 14 [2,1,0,10,13,8,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step429590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397180 : Forces 13 101 14 [2,1,0,10,0,8,12,7,13,6,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step335728 : Forces 13 101 13 [2,1,0,10,0,8,12,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397178⟩, True.intro⟩, step397179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335729 : Forces 13 101 13 [2,1,0,10,0,8,0,7,12,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step240198 : Forces 13 101 12 [2,1,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step335725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335726⟩, True.intro⟩, step335727⟩, True.intro⟩, step335728⟩, True.intro⟩, step335729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157473 : Forces 13 101 11 [2,1,0,10,0,8,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240198
  decide +kernel

theorem step335730 : Forces 13 101 13 [2,1,0,0,10,8,0,7,0,6,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step335731 : Forces 13 101 13 [2,1,12,0,10,8,0,7,0,6,5,4] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step397181 : Forces 13 101 14 [2,1,0,12,10,8,0,7,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step397182 : Forces 13 101 14 [2,1,13,12,10,8,0,7,0,6,5,4] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step429593 : Forces 13 101 15 [2,1,0,12,10,8,13,7,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429594 : Forces 13 101 15 [2,1,14,12,10,8,13,7,0,6,5,4] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step429595 : Forces 13 101 15 [2,1,0,12,10,8,13,7,14,6,5,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step397183 : Forces 13 101 14 [2,1,0,12,10,8,13,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step429593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397184 : Forces 13 101 14 [2,1,0,12,10,8,0,7,13,6,5,4] [] Required := by
  refine priced 3 [(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step335732 : Forces 13 101 13 [2,1,0,12,10,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step397181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397183⟩, True.intro⟩, step397184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335733 : Forces 13 101 13 [2,1,0,0,10,8,12,7,0,6,5,4] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step335734 : Forces 13 101 13 [2,1,0,0,10,8,0,7,12,6,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step240199 : Forces 13 101 12 [2,1,0,0,10,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step335730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335731⟩, step335732⟩, True.intro⟩, True.intro⟩, step335733⟩, True.intro⟩, step335734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157474 : Forces 13 101 11 [2,1,0,0,10,8,0,7,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step240199
  decide +kernel

theorem step157475 : Forces 13 101 11 [2,1,0,0,0,8,10,7,0,6,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a503491c318818c2),(3334,p 0x162108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step157476 : Forces 13 101 11 [2,1,0,0,0,8,0,7,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93761 : Forces 13 101 10 [2,1,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step157471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157472⟩, step157473⟩, step157474⟩, True.intro⟩, step157475⟩, True.intro⟩, step157476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45631 : Forces 13 101 9 [2,1,0,0,0,8,0,7,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step93761
  decide +kernel

theorem step45632 : Forces 13 101 9 [2,1,0,0,0,0,8,7,0,6,5,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step45633 : Forces 13 101 9 [2,1,0,0,0,0,0,7,8,6,5,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step20086 : Forces 13 101 8 [2,1,0,0,0,0,0,7,0,6,5,4] [] Required := by
  refine splitGap ?_ step45627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45628⟩, step45629⟩, step45630⟩, step45631⟩, step45632⟩, True.intro⟩, step45633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20087 : Forces 13 101 8 [2,1,0,0,0,0,0,0,7,6,5,4] [] Required := by
  refine priced 9999 [(588,p 0x1955144f2c518820c2),(588,p 0x154513cd24418820c2),(589,p 0x1144f34b1c318818c2)] ?_
  decide +kernel

theorem step22 : Forces 13 101 3 [0,1,2,0,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(251,p 0x1965965955344d18830c410b),(171,p 0x196596594d344d18830c410b),(251,p 0x196596554d13cb14830a410b),(164,p 0x196596534d13cb14830a4109),(178,p 0x196595534d13cb1083084109),(98,p 0x1965955345134b1083084109),(7,p 0x1965955345134b1083084107),(171,p 0x196595534513491083084107),(181,p 0x32cb2aa689e6884207),(101,p 0x32cb29a689e6884207),(4,p 0xcb2ca68a278c5287),(177,p 0xcb2ba68a278c5287),(321,p 0x3262d625291e68a5287),(1988,p 0x18c603)] ?_
  decide +kernel

theorem step23 : Forces 13 101 3 [0,1,0,2,0,0,0,0,0,0,0,0] [] Required := by
  refine priced 10004 [(455,p 0x1965965955344829058a310b),(227,p 0x196596554d13c729058a3109),(227,p 0x196596554d13c72904883109),(455,p 0x196595d34513462904883109),(1363,p 0xc96b585),(1364,p 0x18c603)] ?_
  decide +kernel

end Pure13L101
