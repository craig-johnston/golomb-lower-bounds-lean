import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32525 : Forces 13 101 9 [1,3,0,6,0,0,5,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step32526 : Forces 13 101 9 [1,3,8,6,0,0,5,0,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step69520 : Forces 13 101 10 [1,3,0,6,8,0,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step69521 : Forces 13 101 10 [1,3,9,6,8,0,5,0,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step69522 : Forces 13 101 10 [1,3,0,6,8,9,5,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step69523 : Forces 13 101 10 [1,3,0,6,8,0,5,9,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step126664 : Forces 13 101 11 [1,3,0,6,8,0,5,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126665 : Forces 13 101 11 [1,3,10,6,8,0,5,0,9,7,0,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step200907 : Forces 13 101 12 [1,3,0,6,8,10,5,0,9,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200908 : Forces 13 101 12 [1,3,11,6,8,10,5,0,9,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step200909 : Forces 13 101 12 [1,3,0,6,8,10,5,11,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step200910 : Forces 13 101 12 [1,3,0,6,8,10,5,0,9,7,11,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step126666 : Forces 13 101 11 [1,3,0,6,8,10,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step200907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200909⟩, True.intro⟩, True.intro⟩, step200910⟩, True.intro⟩
  decide +kernel

theorem step126667 : Forces 13 101 11 [1,3,0,6,8,0,5,10,9,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step200911 : Forces 13 101 12 [1,3,0,6,8,0,5,0,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step200912 : Forces 13 101 12 [1,3,11,6,8,0,5,0,9,7,10,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200913 : Forces 13 101 12 [1,3,0,6,8,11,5,0,9,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step200914 : Forces 13 101 12 [1,3,0,6,8,0,5,11,9,7,10,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126668 : Forces 13 101 11 [1,3,0,6,8,0,5,0,9,7,10,2] [] Required := by
  refine splitGap ?_ step200911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200912⟩, True.intro⟩, True.intro⟩, step200913⟩, True.intro⟩, step200914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69524 : Forces 13 101 10 [1,3,0,6,8,0,5,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step126664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126665⟩, True.intro⟩, True.intro⟩, step126666⟩, True.intro⟩, step126667⟩, True.intro⟩, True.intro⟩, step126668⟩, True.intro⟩
  decide +kernel

theorem step126669 : Forces 13 101 11 [1,3,0,6,8,0,5,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step126670 : Forces 13 101 11 [1,3,10,6,8,0,5,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step126671 : Forces 13 101 11 [1,3,0,6,8,10,5,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step291118 : Forces 13 101 13 [1,3,0,6,8,0,5,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291119 : Forces 13 101 13 [1,3,12,6,8,0,5,10,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step370218 : Forces 13 101 14 [1,3,0,6,8,12,5,10,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370219 : Forces 13 101 14 [1,3,13,6,8,12,5,10,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step370220 : Forces 13 101 14 [1,3,0,6,8,12,5,10,13,7,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step291120 : Forces 13 101 13 [1,3,0,6,8,12,5,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step370218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291121 : Forces 13 101 13 [1,3,0,6,8,0,5,10,12,7,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step200915 : Forces 13 101 12 [1,3,0,6,8,0,5,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step291118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291119⟩, True.intro⟩, True.intro⟩, step291120⟩, True.intro⟩, True.intro⟩, step291121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126672 : Forces 13 101 11 [1,3,0,6,8,0,5,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step200915
  decide +kernel

theorem step291122 : Forces 13 101 13 [1,3,0,6,8,0,5,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291123 : Forces 13 101 13 [1,3,12,6,8,0,5,0,10,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step291124 : Forces 13 101 13 [1,3,0,6,8,12,5,0,10,7,9,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step291125 : Forces 13 101 13 [1,3,0,6,8,0,5,12,10,7,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step200916 : Forces 13 101 12 [1,3,0,6,8,0,5,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step291122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291123⟩, True.intro⟩, True.intro⟩, step291124⟩, True.intro⟩, step291125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126673 : Forces 13 101 11 [1,3,0,6,8,0,5,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step200916
  decide +kernel

theorem step69525 : Forces 13 101 10 [1,3,0,6,8,0,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step126669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126670⟩, True.intro⟩, True.intro⟩, step126671⟩, True.intro⟩, step126672⟩, step126673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32527 : Forces 13 101 9 [1,3,0,6,8,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69521⟩, True.intro⟩, True.intro⟩, step69522⟩, True.intro⟩, step69523⟩, step69524⟩, True.intro⟩, step69525⟩, True.intro⟩
  decide +kernel

theorem step69526 : Forces 13 101 10 [1,3,0,6,0,8,5,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69527 : Forces 13 101 10 [1,3,9,6,0,8,5,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126674 : Forces 13 101 11 [1,3,0,6,9,8,5,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126675 : Forces 13 101 11 [1,3,10,6,9,8,5,0,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step126676 : Forces 13 101 11 [1,3,0,6,9,8,5,10,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step126677 : Forces 13 101 11 [1,3,0,6,9,8,5,0,10,7,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step126678 : Forces 13 101 11 [1,3,0,6,9,8,5,0,0,7,10,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step69528 : Forces 13 101 10 [1,3,0,6,9,8,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step126674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126676⟩, step126677⟩, True.intro⟩, step126678⟩, True.intro⟩
  decide +kernel

theorem step126679 : Forces 13 101 11 [1,3,0,6,0,8,5,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126680 : Forces 13 101 11 [1,3,10,6,0,8,5,9,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step126681 : Forces 13 101 11 [1,3,0,6,10,8,5,9,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step126682 : Forces 13 101 11 [1,3,0,6,0,8,5,9,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200917 : Forces 13 101 12 [1,3,0,6,0,8,5,9,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step200918 : Forces 13 101 12 [1,3,11,6,0,8,5,9,0,7,10,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200919 : Forces 13 101 12 [1,3,0,6,11,8,5,9,0,7,10,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step200920 : Forces 13 101 12 [1,3,0,6,0,8,5,9,11,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step126683 : Forces 13 101 11 [1,3,0,6,0,8,5,9,0,7,10,2] [] Required := by
  refine splitGap ?_ step200917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200918⟩, True.intro⟩, step200919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69529 : Forces 13 101 10 [1,3,0,6,0,8,5,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step126679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126680⟩, True.intro⟩, step126681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126682⟩, True.intro⟩, step126683⟩, True.intro⟩
  decide +kernel

theorem step69530 : Forces 13 101 10 [1,3,0,6,0,8,5,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126684 : Forces 13 101 11 [1,3,0,6,0,8,5,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126685 : Forces 13 101 11 [1,3,10,6,0,8,5,0,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step126686 : Forces 13 101 11 [1,3,0,6,10,8,5,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step291126 : Forces 13 101 13 [1,3,0,6,0,8,5,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291127 : Forces 13 101 13 [1,3,12,6,0,8,5,10,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step291128 : Forces 13 101 13 [1,3,0,6,12,8,5,10,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step291129 : Forces 13 101 13 [1,3,0,6,0,8,5,10,12,7,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step200921 : Forces 13 101 12 [1,3,0,6,0,8,5,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step291126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291127⟩, True.intro⟩, step291128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126687 : Forces 13 101 11 [1,3,0,6,0,8,5,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step200921
  decide +kernel

theorem step291130 : Forces 13 101 13 [1,3,0,6,0,8,5,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291131 : Forces 13 101 13 [1,3,12,6,0,8,5,0,10,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step291132 : Forces 13 101 13 [1,3,0,6,12,8,5,0,10,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step291133 : Forces 13 101 13 [1,3,0,6,0,8,5,12,10,7,9,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step200922 : Forces 13 101 12 [1,3,0,6,0,8,5,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step291130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291131⟩, True.intro⟩, step291132⟩, True.intro⟩, True.intro⟩, step291133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126688 : Forces 13 101 11 [1,3,0,6,0,8,5,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step200922
  decide +kernel

theorem step69531 : Forces 13 101 10 [1,3,0,6,0,8,5,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step126684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126685⟩, True.intro⟩, step126686⟩, True.intro⟩, True.intro⟩, step126687⟩, step126688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32528 : Forces 13 101 9 [1,3,0,6,0,8,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step69526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69527⟩, True.intro⟩, step69528⟩, True.intro⟩, True.intro⟩, step69529⟩, step69530⟩, True.intro⟩, step69531⟩, True.intro⟩
  decide +kernel

theorem step69532 : Forces 13 101 10 [1,3,0,6,0,0,5,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step69533 : Forces 13 101 10 [1,3,9,6,0,0,5,8,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step126689 : Forces 13 101 11 [1,3,0,6,9,0,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126690 : Forces 13 101 11 [1,3,10,6,9,0,5,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126691 : Forces 13 101 11 [1,3,0,6,9,10,5,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step126692 : Forces 13 101 11 [1,3,0,6,9,0,5,8,10,7,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step200923 : Forces 13 101 12 [1,3,0,6,9,0,5,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step200924 : Forces 13 101 12 [1,3,11,6,9,0,5,8,0,7,10,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step414686 : Forces 13 101 15 [1,3,0,6,9,11,5,8,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414687 : Forces 13 101 15 [1,3,14,6,9,11,5,8,0,7,10,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step414688 : Forces 13 101 15 [1,3,0,6,9,11,5,8,14,7,10,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step370221 : Forces 13 101 14 [1,3,0,6,9,11,5,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step414686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291134 : Forces 13 101 13 [1,3,0,6,9,11,5,8,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step370221
  decide +kernel

theorem step200925 : Forces 13 101 12 [1,3,0,6,9,11,5,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step291134
  decide +kernel

theorem step200926 : Forces 13 101 12 [1,3,0,6,9,0,5,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126693 : Forces 13 101 11 [1,3,0,6,9,0,5,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step200923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200924⟩, True.intro⟩, True.intro⟩, step200925⟩, True.intro⟩, True.intro⟩, step200926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69534 : Forces 13 101 10 [1,3,0,6,9,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step126689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126690⟩, True.intro⟩, True.intro⟩, step126691⟩, True.intro⟩, True.intro⟩, step126692⟩, True.intro⟩, step126693⟩, True.intro⟩
  decide +kernel

theorem step126694 : Forces 13 101 11 [1,3,0,6,0,9,5,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126695 : Forces 13 101 11 [1,3,10,6,0,9,5,8,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step126696 : Forces 13 101 11 [1,3,0,6,10,9,5,8,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step126697 : Forces 13 101 11 [1,3,0,6,0,9,5,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200927 : Forces 13 101 12 [1,3,0,6,0,9,5,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step200928 : Forces 13 101 12 [1,3,11,6,0,9,5,8,0,7,10,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step200929 : Forces 13 101 12 [1,3,0,6,11,9,5,8,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step200930 : Forces 13 101 12 [1,3,0,6,0,9,5,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126698 : Forces 13 101 11 [1,3,0,6,0,9,5,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step200927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200928⟩, True.intro⟩, step200929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69535 : Forces 13 101 10 [1,3,0,6,0,9,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step126694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126695⟩, True.intro⟩, step126696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126697⟩, True.intro⟩, step126698⟩, True.intro⟩
  decide +kernel

theorem step69536 : Forces 13 101 10 [1,3,0,6,0,0,5,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step126699 : Forces 13 101 11 [1,3,0,6,0,0,5,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step126700 : Forces 13 101 11 [1,3,10,6,0,0,5,8,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step126701 : Forces 13 101 11 [1,3,0,6,10,0,5,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step291135 : Forces 13 101 13 [1,3,0,6,0,10,5,8,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291136 : Forces 13 101 13 [1,3,12,6,0,10,5,8,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step291137 : Forces 13 101 13 [1,3,0,6,12,10,5,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step291138 : Forces 13 101 13 [1,3,0,6,0,10,5,8,12,7,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step200931 : Forces 13 101 12 [1,3,0,6,0,10,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step291135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291136⟩, True.intro⟩, step291137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126702 : Forces 13 101 11 [1,3,0,6,0,10,5,8,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step200931
  decide +kernel

theorem step126703 : Forces 13 101 11 [1,3,0,6,0,0,5,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step69537 : Forces 13 101 10 [1,3,0,6,0,0,5,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step126699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126700⟩, True.intro⟩, step126701⟩, step126702⟩, True.intro⟩, True.intro⟩, step126703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32529 : Forces 13 101 9 [1,3,0,6,0,0,5,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step69532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69533⟩, True.intro⟩, step69534⟩, step69535⟩, True.intro⟩, True.intro⟩, step69536⟩, True.intro⟩, step69537⟩, True.intro⟩
  decide +kernel

theorem step69538 : Forces 13 101 10 [1,3,0,6,0,0,5,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step69539 : Forces 13 101 10 [1,3,9,6,0,0,5,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step69540 : Forces 13 101 10 [1,3,0,6,9,0,5,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step69541 : Forces 13 101 10 [1,3,0,6,0,9,5,0,8,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step69542 : Forces 13 101 10 [1,3,0,6,0,0,5,9,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step126704 : Forces 13 101 11 [1,3,0,6,0,0,5,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step126705 : Forces 13 101 11 [1,3,10,6,0,0,5,0,8,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step126706 : Forces 13 101 11 [1,3,0,6,10,0,5,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step126707 : Forces 13 101 11 [1,3,0,6,0,10,5,0,8,7,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step126708 : Forces 13 101 11 [1,3,0,6,0,0,5,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step69543 : Forces 13 101 10 [1,3,0,6,0,0,5,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step126704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126705⟩, True.intro⟩, step126706⟩, step126707⟩, True.intro⟩, step126708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32530 : Forces 13 101 9 [1,3,0,6,0,0,5,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step69538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69539⟩, True.intro⟩, step69540⟩, step69541⟩, True.intro⟩, step69542⟩, True.intro⟩, True.intro⟩, step69543⟩, True.intro⟩
  decide +kernel

theorem step69544 : Forces 13 101 10 [1,3,0,6,0,0,5,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step69545 : Forces 13 101 10 [1,3,9,6,0,0,5,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step69546 : Forces 13 101 10 [1,3,0,6,9,0,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step200932 : Forces 13 101 12 [1,3,0,6,0,9,5,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step200933 : Forces 13 101 12 [1,3,11,6,0,9,5,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step200934 : Forces 13 101 12 [1,3,0,6,11,9,5,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step291139 : Forces 13 101 13 [1,3,0,6,0,9,5,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291140 : Forces 13 101 13 [1,3,12,6,0,9,5,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370222 : Forces 13 101 14 [1,3,0,6,12,9,5,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370223 : Forces 13 101 14 [1,3,13,6,12,9,5,11,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step450913 : Forces 13 101 20 [1,3,0,6,12,9,5,11,13,7,8,2] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450914 : Forces 13 101 20 [1,3,19,6,12,9,5,11,13,7,8,2] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step450610 : Forces 13 101 19 [1,3,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine splitGap ?_ step450913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449646 : Forces 13 101 18 [1,3,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine advance 3 5 ?_ step450610
  decide +kernel

theorem step445994 : Forces 13 101 17 [1,3,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine advance 9 12 ?_ step449646
  decide +kernel

theorem step436611 : Forces 13 101 16 [1,3,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine advance 6 8 ?_ step445994
  decide +kernel

theorem step414689 : Forces 13 101 15 [1,3,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine advance 9 11 ?_ step436611
  decide +kernel

theorem step370224 : Forces 13 101 14 [1,3,0,6,12,9,5,11,13,7,8,2] [] Required := by
  refine advance 5 7 ?_ step414689
  decide +kernel

theorem step291141 : Forces 13 101 13 [1,3,0,6,12,9,5,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step370222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370225 : Forces 13 101 14 [1,3,0,6,0,9,5,11,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step370226 : Forces 13 101 14 [1,3,13,6,0,9,5,11,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370227 : Forces 13 101 14 [1,3,0,6,13,9,5,11,12,7,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step291142 : Forces 13 101 13 [1,3,0,6,0,9,5,11,12,7,8,2] [] Required := by
  refine splitGap ?_ step370225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370226⟩, True.intro⟩, step370227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200935 : Forces 13 101 12 [1,3,0,6,0,9,5,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step291139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291140⟩, True.intro⟩, step291141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291143 : Forces 13 101 13 [1,3,0,6,0,9,5,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step291144 : Forces 13 101 13 [1,3,12,6,0,9,5,0,11,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step291145 : Forces 13 101 13 [1,3,0,6,12,9,5,0,11,7,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step291146 : Forces 13 101 13 [1,3,0,6,0,9,5,12,11,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step200936 : Forces 13 101 12 [1,3,0,6,0,9,5,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step291143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291144⟩, True.intro⟩, step291145⟩, True.intro⟩, True.intro⟩, step291146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126709 : Forces 13 101 11 [1,3,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step200932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200933⟩, True.intro⟩, step200934⟩, True.intro⟩, True.intro⟩, step200935⟩, step200936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69547 : Forces 13 101 10 [1,3,0,6,0,9,5,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126709
  decide +kernel

theorem step200937 : Forces 13 101 12 [1,3,0,6,0,0,5,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step200938 : Forces 13 101 12 [1,3,11,6,0,0,5,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step200939 : Forces 13 101 12 [1,3,0,6,11,0,5,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step291147 : Forces 13 101 13 [1,3,0,6,0,11,5,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step291148 : Forces 13 101 13 [1,3,12,6,0,11,5,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step370228 : Forces 13 101 14 [1,3,0,6,12,11,5,9,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step370229 : Forces 13 101 14 [1,3,13,6,12,11,5,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step370230 : Forces 13 101 14 [1,3,0,6,12,11,5,9,13,7,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step291149 : Forces 13 101 13 [1,3,0,6,12,11,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step370228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step370229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step370230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291150 : Forces 13 101 13 [1,3,0,6,0,11,5,9,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step200940 : Forces 13 101 12 [1,3,0,6,0,11,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step291147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291148⟩, True.intro⟩, step291149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step200941 : Forces 13 101 12 [1,3,0,6,0,0,5,9,11,7,8,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step126710 : Forces 13 101 11 [1,3,0,6,0,0,5,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step200937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200938⟩, True.intro⟩, step200939⟩, step200940⟩, True.intro⟩, True.intro⟩, step200941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69548 : Forces 13 101 10 [1,3,0,6,0,0,5,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126710
  decide +kernel

theorem step200942 : Forces 13 101 12 [1,3,0,6,0,0,5,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step200943 : Forces 13 101 12 [1,3,11,6,0,0,5,0,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step200944 : Forces 13 101 12 [1,3,0,6,11,0,5,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step200945 : Forces 13 101 12 [1,3,0,6,0,11,5,0,9,7,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step200946 : Forces 13 101 12 [1,3,0,6,0,0,5,11,9,7,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step126711 : Forces 13 101 11 [1,3,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step200942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200943⟩, True.intro⟩, step200944⟩, step200945⟩, True.intro⟩, step200946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69549 : Forces 13 101 10 [1,3,0,6,0,0,5,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step126711
  decide +kernel

theorem step32531 : Forces 13 101 9 [1,3,0,6,0,0,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step69544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69545⟩, True.intro⟩, step69546⟩, step69547⟩, True.intro⟩, step69548⟩, step69549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14521 : Forces 13 101 8 [1,3,0,6,0,0,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step32525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32526⟩, True.intro⟩, step32527⟩, step32528⟩, True.intro⟩, step32529⟩, step32530⟩, True.intro⟩, step32531⟩, True.intro⟩
  decide +kernel

end Pure13L101
