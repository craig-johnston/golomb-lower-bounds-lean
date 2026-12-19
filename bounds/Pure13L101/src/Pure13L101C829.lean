import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32135 : Forces 13 101 9 [1,3,0,7,5,0,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5196534c831439882c518828c2),(1,p 0xc98b5194d3447314318824418820c2),(1,p 0x64c5a89a689e318a1c318818c2)] ?_
  decide +kernel

theorem step32136 : Forces 13 101 9 [1,3,8,7,5,0,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step68369 : Forces 13 101 10 [1,3,0,7,5,8,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step68370 : Forces 13 101 10 [1,3,9,7,5,8,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step124793 : Forces 13 101 11 [1,3,0,7,5,8,9,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124794 : Forces 13 101 11 [1,3,10,7,5,8,9,0,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step124795 : Forces 13 101 11 [1,3,0,7,5,8,9,10,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step198728 : Forces 13 101 12 [1,3,0,7,5,8,9,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198729 : Forces 13 101 12 [1,3,11,7,5,8,9,0,10,6,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step198730 : Forces 13 101 12 [1,3,0,7,5,8,9,11,10,6,0,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step198731 : Forces 13 101 12 [1,3,0,7,5,8,9,0,10,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step124796 : Forces 13 101 11 [1,3,0,7,5,8,9,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step198728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198730⟩, True.intro⟩, True.intro⟩, step198731⟩, True.intro⟩
  decide +kernel

theorem step124797 : Forces 13 101 11 [1,3,0,7,5,8,9,0,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68371 : Forces 13 101 10 [1,3,0,7,5,8,9,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124795⟩, step124796⟩, True.intro⟩, step124797⟩, True.intro⟩
  decide +kernel

theorem step68372 : Forces 13 101 10 [1,3,0,7,5,8,0,9,0,6,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step124798 : Forces 13 101 11 [1,3,0,7,5,8,0,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step124799 : Forces 13 101 11 [1,3,10,7,5,8,0,0,9,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step198732 : Forces 13 101 12 [1,3,0,7,5,8,10,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198733 : Forces 13 101 12 [1,3,11,7,5,8,10,0,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step198734 : Forces 13 101 12 [1,3,0,7,5,8,10,11,9,6,0,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step198735 : Forces 13 101 12 [1,3,0,7,5,8,10,0,9,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step124800 : Forces 13 101 11 [1,3,0,7,5,8,10,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step198732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198734⟩, True.intro⟩, True.intro⟩, step198735⟩, True.intro⟩
  decide +kernel

theorem step124801 : Forces 13 101 11 [1,3,0,7,5,8,0,10,9,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124802 : Forces 13 101 11 [1,3,0,7,5,8,0,0,9,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68373 : Forces 13 101 10 [1,3,0,7,5,8,0,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step124798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124800⟩, step124801⟩, True.intro⟩, True.intro⟩, step124802⟩, True.intro⟩
  decide +kernel

theorem step124803 : Forces 13 101 11 [1,3,0,7,5,8,0,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step124804 : Forces 13 101 11 [1,3,10,7,5,8,0,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step124805 : Forces 13 101 11 [1,3,0,7,5,8,10,0,0,6,9,2] [] Required := by
  refine priced 10000 [(1111,p 0x1954841c420c2c518828c2),(3333,p 0x264210),(1112,p 0x4210)] ?_
  decide +kernel

theorem step124806 : Forces 13 101 11 [1,3,0,7,5,8,0,10,0,6,9,2] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a90730839441c834618830c2),(1667,p 0x94a439ce)] ?_
  decide +kernel

theorem step124807 : Forces 13 101 11 [1,3,0,7,5,8,0,0,10,6,9,2] [] Required := by
  refine priced 10001 [(556,p 0x32990730739439c82c518828c2),(555,p 0x2a88e730739439c82c518828c2),(3333,p 0x2239ce)] ?_
  decide +kernel

theorem step68374 : Forces 13 101 10 [1,3,0,7,5,8,0,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step124803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124805⟩, step124806⟩, step124807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32137 : Forces 13 101 9 [1,3,0,7,5,8,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68371⟩, step68372⟩, step68373⟩, True.intro⟩, step68374⟩, True.intro⟩
  decide +kernel

theorem step68375 : Forces 13 101 10 [1,3,0,7,5,0,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step68376 : Forces 13 101 10 [1,3,9,7,5,0,8,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step124808 : Forces 13 101 11 [1,3,0,7,5,9,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step124809 : Forces 13 101 11 [1,3,10,7,5,9,8,0,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step124810 : Forces 13 101 11 [1,3,0,7,5,9,8,10,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step198736 : Forces 13 101 12 [1,3,0,7,5,9,8,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198737 : Forces 13 101 12 [1,3,11,7,5,9,8,0,10,6,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step198738 : Forces 13 101 12 [1,3,0,7,5,9,8,11,10,6,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step198739 : Forces 13 101 12 [1,3,0,7,5,9,8,0,10,6,11,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step124811 : Forces 13 101 11 [1,3,0,7,5,9,8,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step198736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198738⟩, True.intro⟩, True.intro⟩, step198739⟩, True.intro⟩
  decide +kernel

theorem step124812 : Forces 13 101 11 [1,3,0,7,5,9,8,0,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68377 : Forces 13 101 10 [1,3,0,7,5,9,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step124808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124810⟩, step124811⟩, True.intro⟩, step124812⟩, True.intro⟩
  decide +kernel

theorem step124813 : Forces 13 101 11 [1,3,0,7,5,0,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124814 : Forces 13 101 11 [1,3,10,7,5,0,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step124815 : Forces 13 101 11 [1,3,0,7,5,10,8,9,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124816 : Forces 13 101 11 [1,3,0,7,5,0,8,9,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124817 : Forces 13 101 11 [1,3,0,7,5,0,8,9,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68378 : Forces 13 101 10 [1,3,0,7,5,0,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step124813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124814⟩, True.intro⟩, True.intro⟩, step124815⟩, True.intro⟩, True.intro⟩, step124816⟩, True.intro⟩, step124817⟩, True.intro⟩
  decide +kernel

theorem step124818 : Forces 13 101 11 [1,3,0,7,5,0,8,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124819 : Forces 13 101 11 [1,3,10,7,5,0,8,0,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step124820 : Forces 13 101 11 [1,3,0,7,5,10,8,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step124821 : Forces 13 101 11 [1,3,0,7,5,0,8,10,9,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124822 : Forces 13 101 11 [1,3,0,7,5,0,8,0,9,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68379 : Forces 13 101 10 [1,3,0,7,5,0,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step124818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124819⟩, True.intro⟩, True.intro⟩, step124820⟩, True.intro⟩, step124821⟩, True.intro⟩, True.intro⟩, step124822⟩, True.intro⟩
  decide +kernel

theorem step124823 : Forces 13 101 11 [1,3,0,7,5,0,8,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124824 : Forces 13 101 11 [1,3,10,7,5,0,8,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step124825 : Forces 13 101 11 [1,3,0,7,5,10,8,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step368307 : Forces 13 101 14 [1,3,0,7,5,0,8,10,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368308 : Forces 13 101 14 [1,3,13,7,5,0,8,10,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368309 : Forces 13 101 14 [1,3,0,7,5,13,8,10,0,6,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step413811 : Forces 13 101 15 [1,3,0,7,5,0,8,10,13,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413812 : Forces 13 101 15 [1,3,14,7,5,0,8,10,13,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413813 : Forces 13 101 15 [1,3,0,7,5,14,8,10,13,6,9,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step368310 : Forces 13 101 14 [1,3,0,7,5,0,8,10,13,6,9,2] [] Required := by
  refine splitGap ?_ step413811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413812⟩, True.intro⟩, True.intro⟩, step413813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288645 : Forces 13 101 13 [1,3,0,7,5,0,8,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step368307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368308⟩, True.intro⟩, True.intro⟩, step368309⟩, True.intro⟩, True.intro⟩, step368310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198740 : Forces 13 101 12 [1,3,0,7,5,0,8,10,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step288645
  decide +kernel

theorem step124826 : Forces 13 101 11 [1,3,0,7,5,0,8,10,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step198740
  decide +kernel

theorem step368311 : Forces 13 101 14 [1,3,0,7,5,0,8,0,10,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368312 : Forces 13 101 14 [1,3,13,7,5,0,8,0,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368313 : Forces 13 101 14 [1,3,0,7,5,13,8,0,10,6,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step413814 : Forces 13 101 15 [1,3,0,7,5,0,8,13,10,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413815 : Forces 13 101 15 [1,3,14,7,5,0,8,13,10,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413816 : Forces 13 101 15 [1,3,0,7,5,14,8,13,10,6,9,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step368314 : Forces 13 101 14 [1,3,0,7,5,0,8,13,10,6,9,2] [] Required := by
  refine splitGap ?_ step413814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413815⟩, True.intro⟩, True.intro⟩, step413816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288646 : Forces 13 101 13 [1,3,0,7,5,0,8,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step368311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368312⟩, True.intro⟩, True.intro⟩, step368313⟩, True.intro⟩, step368314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198741 : Forces 13 101 12 [1,3,0,7,5,0,8,0,10,6,9,2] [] Required := by
  refine advance 3 5 ?_ step288646
  decide +kernel

theorem step124827 : Forces 13 101 11 [1,3,0,7,5,0,8,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step198741
  decide +kernel

theorem step68380 : Forces 13 101 10 [1,3,0,7,5,0,8,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step124823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124824⟩, True.intro⟩, True.intro⟩, step124825⟩, True.intro⟩, step124826⟩, step124827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32138 : Forces 13 101 9 [1,3,0,7,5,0,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step68375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68376⟩, True.intro⟩, True.intro⟩, step68377⟩, True.intro⟩, step68378⟩, step68379⟩, True.intro⟩, step68380⟩, True.intro⟩
  decide +kernel

theorem step68381 : Forces 13 101 10 [1,3,0,7,5,0,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step68382 : Forces 13 101 10 [1,3,9,7,5,0,0,8,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step124828 : Forces 13 101 11 [1,3,0,7,5,9,0,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step124829 : Forces 13 101 11 [1,3,10,7,5,9,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step124830 : Forces 13 101 11 [1,3,0,7,5,9,10,8,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124831 : Forces 13 101 11 [1,3,0,7,5,9,0,8,10,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124832 : Forces 13 101 11 [1,3,0,7,5,9,0,8,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68383 : Forces 13 101 10 [1,3,0,7,5,9,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124830⟩, True.intro⟩, step124831⟩, True.intro⟩, step124832⟩, True.intro⟩
  decide +kernel

theorem step124833 : Forces 13 101 11 [1,3,0,7,5,0,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124834 : Forces 13 101 11 [1,3,10,7,5,0,9,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step124835 : Forces 13 101 11 [1,3,0,7,5,10,9,8,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c98940a49c4a4c34518828c2),(527,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step124836 : Forces 13 101 11 [1,3,0,7,5,0,9,8,10,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124837 : Forces 13 101 11 [1,3,0,7,5,0,9,8,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68384 : Forces 13 101 10 [1,3,0,7,5,0,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step124833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124834⟩, True.intro⟩, True.intro⟩, step124835⟩, True.intro⟩, True.intro⟩, step124836⟩, True.intro⟩, step124837⟩, True.intro⟩
  decide +kernel

theorem step68385 : Forces 13 101 10 [1,3,0,7,5,0,0,8,9,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step124838 : Forces 13 101 11 [1,3,0,7,5,0,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step124839 : Forces 13 101 11 [1,3,10,7,5,0,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step124840 : Forces 13 101 11 [1,3,0,7,5,10,0,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step368315 : Forces 13 101 14 [1,3,0,7,5,0,10,8,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368316 : Forces 13 101 14 [1,3,13,7,5,0,10,8,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step368317 : Forces 13 101 14 [1,3,0,7,5,13,10,8,0,6,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step368318 : Forces 13 101 14 [1,3,0,7,5,0,10,8,13,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step288647 : Forces 13 101 13 [1,3,0,7,5,0,10,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step368315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368316⟩, True.intro⟩, True.intro⟩, step368317⟩, True.intro⟩, True.intro⟩, step368318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198742 : Forces 13 101 12 [1,3,0,7,5,0,10,8,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step288647
  decide +kernel

theorem step124841 : Forces 13 101 11 [1,3,0,7,5,0,10,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step198742
  decide +kernel

theorem step124842 : Forces 13 101 11 [1,3,0,7,5,0,0,8,10,6,9,2] [] Required := by
  refine priced 9 [(1,p 0x1544831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step68386 : Forces 13 101 10 [1,3,0,7,5,0,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step124838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124839⟩, True.intro⟩, True.intro⟩, step124840⟩, step124841⟩, True.intro⟩, step124842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32139 : Forces 13 101 9 [1,3,0,7,5,0,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step68381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68382⟩, True.intro⟩, True.intro⟩, step68383⟩, step68384⟩, True.intro⟩, step68385⟩, True.intro⟩, step68386⟩, True.intro⟩
  decide +kernel

theorem step68387 : Forces 13 101 10 [1,3,0,7,5,0,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step68388 : Forces 13 101 10 [1,3,9,7,5,0,0,0,8,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step68389 : Forces 13 101 10 [1,3,0,7,5,9,0,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step124843 : Forces 13 101 11 [1,3,0,7,5,0,9,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124844 : Forces 13 101 11 [1,3,10,7,5,0,9,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step198743 : Forces 13 101 12 [1,3,0,7,5,10,9,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step198744 : Forces 13 101 12 [1,3,11,7,5,10,9,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step198745 : Forces 13 101 12 [1,3,0,7,5,10,9,11,8,6,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step198746 : Forces 13 101 12 [1,3,0,7,5,10,9,0,8,6,11,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step124845 : Forces 13 101 11 [1,3,0,7,5,10,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step198743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step198745⟩, True.intro⟩, True.intro⟩, step198746⟩, True.intro⟩
  decide +kernel

theorem step124846 : Forces 13 101 11 [1,3,0,7,5,0,9,10,8,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124847 : Forces 13 101 11 [1,3,0,7,5,0,9,0,8,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step68390 : Forces 13 101 10 [1,3,0,7,5,0,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step124843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124844⟩, True.intro⟩, True.intro⟩, step124845⟩, True.intro⟩, step124846⟩, True.intro⟩, True.intro⟩, step124847⟩, True.intro⟩
  decide +kernel

theorem step68391 : Forces 13 101 10 [1,3,0,7,5,0,0,9,8,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step68392 : Forces 13 101 10 [1,3,0,7,5,0,0,0,8,6,9,2] [] Required := by
  refine priced 10001 [(794,p 0x65544731439882c518828c2),(317,p 0x5533c731439882c518828c2),(1270,p 0x2279a318a)] ?_
  decide +kernel

theorem step32140 : Forces 13 101 9 [1,3,0,7,5,0,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step68387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68388⟩, True.intro⟩, True.intro⟩, step68389⟩, step68390⟩, step68391⟩, True.intro⟩, True.intro⟩, step68392⟩, True.intro⟩
  decide +kernel

theorem step68393 : Forces 13 101 10 [1,3,0,7,5,0,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step68394 : Forces 13 101 10 [1,3,9,7,5,0,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step68395 : Forces 13 101 10 [1,3,0,7,5,9,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step198747 : Forces 13 101 12 [1,3,0,7,5,0,9,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198748 : Forces 13 101 12 [1,3,11,7,5,0,9,0,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step198749 : Forces 13 101 12 [1,3,0,7,5,11,9,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step368319 : Forces 13 101 14 [1,3,0,7,5,0,9,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368320 : Forces 13 101 14 [1,3,13,7,5,0,9,11,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436281 : Forces 13 101 16 [1,3,0,7,5,13,9,11,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436282 : Forces 13 101 16 [1,3,15,7,5,13,9,11,0,6,8,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step449627 : Forces 13 101 18 [1,3,0,7,5,13,9,11,15,6,8,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449628 : Forces 13 101 18 [1,3,17,7,5,13,9,11,15,6,8,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step445888 : Forces 13 101 17 [1,3,0,7,5,13,9,11,15,6,8,2] [] Required := by
  refine splitGap ?_ step449627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436283 : Forces 13 101 16 [1,3,0,7,5,13,9,11,15,6,8,2] [] Required := by
  refine advance 9 12 ?_ step445888
  decide +kernel

theorem step413817 : Forces 13 101 15 [1,3,0,7,5,13,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step436281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368321 : Forces 13 101 14 [1,3,0,7,5,13,9,11,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413817
  decide +kernel

theorem step436284 : Forces 13 101 16 [1,3,0,7,5,0,9,11,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step436285 : Forces 13 101 16 [1,3,15,7,5,0,9,11,13,6,8,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step436286 : Forces 13 101 16 [1,3,0,7,5,15,9,11,13,6,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step413818 : Forces 13 101 15 [1,3,0,7,5,0,9,11,13,6,8,2] [] Required := by
  refine splitGap ?_ step436284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436285⟩, True.intro⟩, True.intro⟩, step436286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368322 : Forces 13 101 14 [1,3,0,7,5,0,9,11,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413818
  decide +kernel

theorem step288648 : Forces 13 101 13 [1,3,0,7,5,0,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step368319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368320⟩, True.intro⟩, True.intro⟩, step368321⟩, True.intro⟩, True.intro⟩, step368322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198750 : Forces 13 101 12 [1,3,0,7,5,0,9,11,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step288648
  decide +kernel

theorem step368323 : Forces 13 101 14 [1,3,0,7,5,0,9,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step368324 : Forces 13 101 14 [1,3,13,7,5,0,9,0,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step368325 : Forces 13 101 14 [1,3,0,7,5,13,9,0,11,6,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step436287 : Forces 13 101 16 [1,3,0,7,5,0,9,13,11,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step436288 : Forces 13 101 16 [1,3,15,7,5,0,9,13,11,6,8,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step436289 : Forces 13 101 16 [1,3,0,7,5,15,9,13,11,6,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step413819 : Forces 13 101 15 [1,3,0,7,5,0,9,13,11,6,8,2] [] Required := by
  refine splitGap ?_ step436287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436288⟩, True.intro⟩, True.intro⟩, step436289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368326 : Forces 13 101 14 [1,3,0,7,5,0,9,13,11,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413819
  decide +kernel

theorem step288649 : Forces 13 101 13 [1,3,0,7,5,0,9,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step368323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368324⟩, True.intro⟩, True.intro⟩, step368325⟩, True.intro⟩, step368326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198751 : Forces 13 101 12 [1,3,0,7,5,0,9,0,11,6,8,2] [] Required := by
  refine advance 3 5 ?_ step288649
  decide +kernel

theorem step124848 : Forces 13 101 11 [1,3,0,7,5,0,9,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step198747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198748⟩, True.intro⟩, True.intro⟩, step198749⟩, True.intro⟩, step198750⟩, step198751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68396 : Forces 13 101 10 [1,3,0,7,5,0,9,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step124848
  decide +kernel

theorem step198752 : Forces 13 101 12 [1,3,0,7,5,0,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step198753 : Forces 13 101 12 [1,3,11,7,5,0,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step198754 : Forces 13 101 12 [1,3,0,7,5,11,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step368327 : Forces 13 101 14 [1,3,0,7,5,0,11,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step368328 : Forces 13 101 14 [1,3,13,7,5,0,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436290 : Forces 13 101 16 [1,3,0,7,5,13,11,9,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436291 : Forces 13 101 16 [1,3,15,7,5,13,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step436292 : Forces 13 101 16 [1,3,0,7,5,13,11,9,15,6,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step413820 : Forces 13 101 15 [1,3,0,7,5,13,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step436290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step368329 : Forces 13 101 14 [1,3,0,7,5,13,11,9,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step413820
  decide +kernel

theorem step368330 : Forces 13 101 14 [1,3,0,7,5,0,11,9,13,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step288650 : Forces 13 101 13 [1,3,0,7,5,0,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step368327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368328⟩, True.intro⟩, True.intro⟩, step368329⟩, True.intro⟩, True.intro⟩, step368330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198755 : Forces 13 101 12 [1,3,0,7,5,0,11,9,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step288650
  decide +kernel

theorem step198756 : Forces 13 101 12 [1,3,0,7,5,0,0,9,11,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step124849 : Forces 13 101 11 [1,3,0,7,5,0,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step198752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198753⟩, True.intro⟩, True.intro⟩, step198754⟩, step198755⟩, True.intro⟩, step198756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68397 : Forces 13 101 10 [1,3,0,7,5,0,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step124849
  decide +kernel

theorem step68398 : Forces 13 101 10 [1,3,0,7,5,0,0,0,9,6,8,2] [] Required := by
  refine priced 10001 [(794,p 0x65544731439882c518828c2),(317,p 0x5533c731439882c518828c2),(1270,p 0x2279a318a)] ?_
  decide +kernel

theorem step32141 : Forces 13 101 9 [1,3,0,7,5,0,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step68393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68394⟩, True.intro⟩, True.intro⟩, step68395⟩, step68396⟩, step68397⟩, step68398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14429 : Forces 13 101 8 [1,3,0,7,5,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32136⟩, True.intro⟩, True.intro⟩, step32137⟩, step32138⟩, step32139⟩, step32140⟩, True.intro⟩, step32141⟩, True.intro⟩
  decide +kernel

end Pure13L101
