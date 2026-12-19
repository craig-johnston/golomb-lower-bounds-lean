import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29113 : Forces 13 101 9 [1,4,0,7,0,0,6,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step29114 : Forces 13 101 9 [1,4,8,7,0,0,6,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step61901 : Forces 13 101 10 [1,4,0,7,8,0,6,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61902 : Forces 13 101 10 [1,4,9,7,8,0,6,0,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step61903 : Forces 13 101 10 [1,4,0,7,8,9,6,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61904 : Forces 13 101 10 [1,4,0,7,8,0,6,9,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step61905 : Forces 13 101 10 [1,4,0,7,8,0,6,0,9,2,0,3] [] Required := by
  refine priced 9999 [(317,p 0x3262d4316932520e4c831439882c518828c2),(477,p 0x3262d431692e520e44731439882c518828c2),(317,p 0x3262d431692e4a0e44731439882c518828c2),(476,p 0x3262d421081e318a)] ?_
  decide +kernel

theorem step114635 : Forces 13 101 11 [1,4,0,7,8,0,6,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114636 : Forces 13 101 11 [1,4,10,7,8,0,6,0,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114637 : Forces 13 101 11 [1,4,0,7,8,10,6,0,0,2,9,3] [] Required := by
  refine priced 10001 [(1667,p 0xaa2420e24318818c2),(3333,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step359034 : Forces 13 101 14 [1,4,0,7,8,0,6,10,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359035 : Forces 13 101 14 [1,4,13,7,8,0,6,10,0,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e4483143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step449433 : Forces 13 101 18 [1,4,0,7,8,13,6,10,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449434 : Forces 13 101 18 [1,4,17,7,8,13,6,10,0,2,9,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step449435 : Forces 13 101 18 [1,4,0,7,8,13,6,10,17,2,9,3] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step445242 : Forces 13 101 17 [1,4,0,7,8,13,6,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step449433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434282 : Forces 13 101 16 [1,4,0,7,8,13,6,10,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step445242
  decide +kernel

theorem step409044 : Forces 13 101 15 [1,4,0,7,8,13,6,10,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step434282
  decide +kernel

theorem step359036 : Forces 13 101 14 [1,4,0,7,8,13,6,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409044
  decide +kernel

theorem step359037 : Forces 13 101 14 [1,4,0,7,8,0,6,10,13,2,9,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step270494 : Forces 13 101 13 [1,4,0,7,8,0,6,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step359034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359035⟩, True.intro⟩, True.intro⟩, step359036⟩, True.intro⟩, True.intro⟩, step359037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182732 : Forces 13 101 12 [1,4,0,7,8,0,6,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270494
  decide +kernel

theorem step114638 : Forces 13 101 11 [1,4,0,7,8,0,6,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182732
  decide +kernel

theorem step114639 : Forces 13 101 11 [1,4,0,7,8,0,6,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61906 : Forces 13 101 10 [1,4,0,7,8,0,6,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114636⟩, True.intro⟩, True.intro⟩, step114637⟩, True.intro⟩, step114638⟩, step114639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29115 : Forces 13 101 9 [1,4,0,7,8,0,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61902⟩, True.intro⟩, True.intro⟩, step61903⟩, True.intro⟩, step61904⟩, step61905⟩, True.intro⟩, step61906⟩, True.intro⟩
  decide +kernel

theorem step61907 : Forces 13 101 10 [1,4,0,7,0,8,6,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step61908 : Forces 13 101 10 [1,4,9,7,0,8,6,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step114640 : Forces 13 101 11 [1,4,0,7,9,8,6,0,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step114641 : Forces 13 101 11 [1,4,10,7,9,8,6,0,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step114642 : Forces 13 101 11 [1,4,0,7,9,8,6,10,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step114643 : Forces 13 101 11 [1,4,0,7,9,8,6,0,10,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step182733 : Forces 13 101 12 [1,4,0,7,9,8,6,0,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step182734 : Forces 13 101 12 [1,4,11,7,9,8,6,0,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182735 : Forces 13 101 12 [1,4,0,7,9,8,6,11,0,2,10,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step182736 : Forces 13 101 12 [1,4,0,7,9,8,6,0,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114644 : Forces 13 101 11 [1,4,0,7,9,8,6,0,0,2,10,3] [] Required := by
  refine splitGap ?_ step182733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182735⟩, step182736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61909 : Forces 13 101 10 [1,4,0,7,9,8,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step114640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114642⟩, step114643⟩, True.intro⟩, step114644⟩, True.intro⟩
  decide +kernel

theorem step114645 : Forces 13 101 11 [1,4,0,7,0,8,6,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114646 : Forces 13 101 11 [1,4,10,7,0,8,6,9,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step182737 : Forces 13 101 12 [1,4,0,7,10,8,6,9,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182738 : Forces 13 101 12 [1,4,11,7,10,8,6,9,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step182739 : Forces 13 101 12 [1,4,0,7,10,8,6,9,11,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step182740 : Forces 13 101 12 [1,4,0,7,10,8,6,9,0,2,11,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step114647 : Forces 13 101 11 [1,4,0,7,10,8,6,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step182737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182739⟩, True.intro⟩, step182740⟩, True.intro⟩
  decide +kernel

theorem step114648 : Forces 13 101 11 [1,4,0,7,0,8,6,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114649 : Forces 13 101 11 [1,4,0,7,0,8,6,9,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61910 : Forces 13 101 10 [1,4,0,7,0,8,6,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114646⟩, True.intro⟩, step114647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114648⟩, True.intro⟩, step114649⟩, True.intro⟩
  decide +kernel

theorem step61911 : Forces 13 101 10 [1,4,0,7,0,8,6,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step61912 : Forces 13 101 10 [1,4,0,7,0,8,6,0,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step29116 : Forces 13 101 9 [1,4,0,7,0,8,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61908⟩, True.intro⟩, step61909⟩, True.intro⟩, True.intro⟩, step61910⟩, step61911⟩, True.intro⟩, step61912⟩, True.intro⟩
  decide +kernel

theorem step61913 : Forces 13 101 10 [1,4,0,7,0,0,6,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step61914 : Forces 13 101 10 [1,4,9,7,0,0,6,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step114650 : Forces 13 101 11 [1,4,0,7,9,0,6,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114651 : Forces 13 101 11 [1,4,10,7,9,0,6,8,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114652 : Forces 13 101 11 [1,4,0,7,9,10,6,8,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step114653 : Forces 13 101 11 [1,4,0,7,9,0,6,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step182741 : Forces 13 101 12 [1,4,0,7,9,0,6,8,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step182742 : Forces 13 101 12 [1,4,11,7,9,0,6,8,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450541 : Forces 13 101 19 [1,4,0,7,9,11,6,8,0,2,10,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450542 : Forces 13 101 19 [1,4,18,7,9,11,6,8,0,2,10,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step450543 : Forces 13 101 19 [1,4,0,7,9,11,6,8,18,2,10,3] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step449436 : Forces 13 101 18 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step450541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445243 : Forces 13 101 17 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine advance 5 7 ?_ step449436
  decide +kernel

theorem step434283 : Forces 13 101 16 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine advance 3 5 ?_ step445243
  decide +kernel

theorem step409045 : Forces 13 101 15 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434283
  decide +kernel

theorem step359038 : Forces 13 101 14 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step409045
  decide +kernel

theorem step270495 : Forces 13 101 13 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359038
  decide +kernel

theorem step182743 : Forces 13 101 12 [1,4,0,7,9,11,6,8,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270495
  decide +kernel

theorem step182744 : Forces 13 101 12 [1,4,0,7,9,0,6,8,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114654 : Forces 13 101 11 [1,4,0,7,9,0,6,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step182741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182742⟩, True.intro⟩, True.intro⟩, step182743⟩, True.intro⟩, True.intro⟩, step182744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61915 : Forces 13 101 10 [1,4,0,7,9,0,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114651⟩, True.intro⟩, True.intro⟩, step114652⟩, True.intro⟩, True.intro⟩, step114653⟩, True.intro⟩, step114654⟩, True.intro⟩
  decide +kernel

theorem step114655 : Forces 13 101 11 [1,4,0,7,0,9,6,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114656 : Forces 13 101 11 [1,4,10,7,0,9,6,8,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step182745 : Forces 13 101 12 [1,4,0,7,10,9,6,8,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182746 : Forces 13 101 12 [1,4,11,7,10,9,6,8,0,2,0,3] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step182747 : Forces 13 101 12 [1,4,0,7,10,9,6,8,11,2,0,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step182748 : Forces 13 101 12 [1,4,0,7,10,9,6,8,0,2,11,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step114657 : Forces 13 101 11 [1,4,0,7,10,9,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step182745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182747⟩, True.intro⟩, step182748⟩, True.intro⟩
  decide +kernel

theorem step114658 : Forces 13 101 11 [1,4,0,7,0,9,6,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114659 : Forces 13 101 11 [1,4,0,7,0,9,6,8,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61916 : Forces 13 101 10 [1,4,0,7,0,9,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114656⟩, True.intro⟩, step114657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114658⟩, True.intro⟩, step114659⟩, True.intro⟩
  decide +kernel

theorem step61917 : Forces 13 101 10 [1,4,0,7,0,0,6,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step61918 : Forces 13 101 10 [1,4,0,7,0,0,6,8,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step29117 : Forces 13 101 9 [1,4,0,7,0,0,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61914⟩, True.intro⟩, step61915⟩, step61916⟩, True.intro⟩, True.intro⟩, step61917⟩, True.intro⟩, step61918⟩, True.intro⟩
  decide +kernel

theorem step29118 : Forces 13 101 9 [1,4,0,7,0,0,6,0,8,2,0,3] [] Required := by
  refine priced 10000 [(244,p 0x64c5a862d264a41c89e39482c418820c2),(976,p 0x64c5a862d254a41c89e39482c418820c2),(243,p 0x64c5a862d254841c79e314824418820c2),(244,p 0x192d6a1a294a)] ?_
  decide +kernel

theorem step61919 : Forces 13 101 10 [1,4,0,7,0,0,6,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61920 : Forces 13 101 10 [1,4,9,7,0,0,6,0,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270496 : Forces 13 101 13 [1,4,0,7,9,0,6,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270497 : Forces 13 101 13 [1,4,12,7,9,0,6,0,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step409046 : Forces 13 101 15 [1,4,0,7,9,12,6,0,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step409047 : Forces 13 101 15 [1,4,14,7,9,12,6,0,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step434284 : Forces 13 101 16 [1,4,0,7,9,12,6,14,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434285 : Forces 13 101 16 [1,4,15,7,9,12,6,14,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step434286 : Forces 13 101 16 [1,4,0,7,9,12,6,14,15,2,8,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step409048 : Forces 13 101 15 [1,4,0,7,9,12,6,14,0,2,8,3] [] Required := by
  refine splitGap ?_ step434284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409049 : Forces 13 101 15 [1,4,0,7,9,12,6,0,14,2,8,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step359039 : Forces 13 101 14 [1,4,0,7,9,12,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step409046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409048⟩, step409049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270498 : Forces 13 101 13 [1,4,0,7,9,12,6,0,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359039
  decide +kernel

theorem step409050 : Forces 13 101 15 [1,4,0,7,9,0,6,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409051 : Forces 13 101 15 [1,4,14,7,9,0,6,12,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step434287 : Forces 13 101 16 [1,4,0,7,9,14,6,12,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434288 : Forces 13 101 16 [1,4,15,7,9,14,6,12,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step434289 : Forces 13 101 16 [1,4,0,7,9,14,6,12,15,2,8,3] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step409052 : Forces 13 101 15 [1,4,0,7,9,14,6,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step434287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409053 : Forces 13 101 15 [1,4,0,7,9,0,6,12,14,2,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step359040 : Forces 13 101 14 [1,4,0,7,9,0,6,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step409050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409051⟩, True.intro⟩, True.intro⟩, step409052⟩, True.intro⟩, True.intro⟩, step409053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270499 : Forces 13 101 13 [1,4,0,7,9,0,6,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359040
  decide +kernel

theorem step270500 : Forces 13 101 13 [1,4,0,7,9,0,6,0,12,2,8,3] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x2a420e3c7314318824418820c2),(1904,p 0x8420318c)] ?_
  decide +kernel

theorem step182749 : Forces 13 101 12 [1,4,0,7,9,0,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270497⟩, True.intro⟩, True.intro⟩, step270498⟩, True.intro⟩, step270499⟩, step270500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114660 : Forces 13 101 11 [1,4,0,7,9,0,6,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182749
  decide +kernel

theorem step61921 : Forces 13 101 10 [1,4,0,7,9,0,6,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114660
  decide +kernel

theorem step270501 : Forces 13 101 13 [1,4,0,7,0,9,6,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step270502 : Forces 13 101 13 [1,4,12,7,0,9,6,0,0,2,8,3] [] Required := by
  refine priced 3 [(1,p 0x55121071a2948)] ?_
  decide +kernel

theorem step409054 : Forces 13 101 15 [1,4,0,7,12,9,6,0,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step409055 : Forces 13 101 15 [1,4,14,7,12,9,6,0,0,2,8,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step445244 : Forces 13 101 17 [1,4,0,7,12,9,6,14,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445245 : Forces 13 101 17 [1,4,16,7,12,9,6,14,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step445246 : Forces 13 101 17 [1,4,0,7,12,9,6,14,16,2,8,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step434290 : Forces 13 101 16 [1,4,0,7,12,9,6,14,0,2,8,3] [] Required := by
  refine splitGap ?_ step445244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409056 : Forces 13 101 15 [1,4,0,7,12,9,6,14,0,2,8,3] [] Required := by
  refine advance 5 7 ?_ step434290
  decide +kernel

theorem step409057 : Forces 13 101 15 [1,4,0,7,12,9,6,0,14,2,8,3] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step359041 : Forces 13 101 14 [1,4,0,7,12,9,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step409054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409056⟩, step409057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270503 : Forces 13 101 13 [1,4,0,7,12,9,6,0,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359041
  decide +kernel

theorem step409058 : Forces 13 101 15 [1,4,0,7,0,9,6,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409059 : Forces 13 101 15 [1,4,14,7,0,9,6,12,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step445247 : Forces 13 101 17 [1,4,0,7,14,9,6,12,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445248 : Forces 13 101 17 [1,4,16,7,14,9,6,12,0,2,8,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step445249 : Forces 13 101 17 [1,4,0,7,14,9,6,12,16,2,8,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step434291 : Forces 13 101 16 [1,4,0,7,14,9,6,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step445247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409060 : Forces 13 101 15 [1,4,0,7,14,9,6,12,0,2,8,3] [] Required := by
  refine advance 5 7 ?_ step434291
  decide +kernel

theorem step409061 : Forces 13 101 15 [1,4,0,7,0,9,6,12,14,2,8,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step359042 : Forces 13 101 14 [1,4,0,7,0,9,6,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step409058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409059⟩, True.intro⟩, step409060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270504 : Forces 13 101 13 [1,4,0,7,0,9,6,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359042
  decide +kernel

theorem step270505 : Forces 13 101 13 [1,4,0,7,0,9,6,0,12,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step182750 : Forces 13 101 12 [1,4,0,7,0,9,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270502⟩, True.intro⟩, step270503⟩, True.intro⟩, True.intro⟩, step270504⟩, step270505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114661 : Forces 13 101 11 [1,4,0,7,0,9,6,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182750
  decide +kernel

theorem step61922 : Forces 13 101 10 [1,4,0,7,0,9,6,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114661
  decide +kernel

theorem step270506 : Forces 13 101 13 [1,4,0,7,0,0,6,9,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270507 : Forces 13 101 13 [1,4,12,7,0,0,6,9,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step409062 : Forces 13 101 15 [1,4,0,7,12,0,6,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409063 : Forces 13 101 15 [1,4,14,7,12,0,6,9,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step445250 : Forces 13 101 17 [1,4,0,7,12,14,6,9,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445251 : Forces 13 101 17 [1,4,16,7,12,14,6,9,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step445252 : Forces 13 101 17 [1,4,0,7,12,14,6,9,16,2,8,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step434292 : Forces 13 101 16 [1,4,0,7,12,14,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step445250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409064 : Forces 13 101 15 [1,4,0,7,12,14,6,9,0,2,8,3] [] Required := by
  refine advance 6 8 ?_ step434292
  decide +kernel

theorem step409065 : Forces 13 101 15 [1,4,0,7,12,0,6,9,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step359043 : Forces 13 101 14 [1,4,0,7,12,0,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step409062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409063⟩, True.intro⟩, True.intro⟩, step409064⟩, True.intro⟩, True.intro⟩, step409065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270508 : Forces 13 101 13 [1,4,0,7,12,0,6,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359043
  decide +kernel

theorem step409066 : Forces 13 101 15 [1,4,0,7,0,12,6,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409067 : Forces 13 101 15 [1,4,14,7,0,12,6,9,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step445253 : Forces 13 101 17 [1,4,0,7,14,12,6,9,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445254 : Forces 13 101 17 [1,4,16,7,14,12,6,9,0,2,8,3] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step445255 : Forces 13 101 17 [1,4,0,7,14,12,6,9,16,2,8,3] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step434293 : Forces 13 101 16 [1,4,0,7,14,12,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step445253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409068 : Forces 13 101 15 [1,4,0,7,14,12,6,9,0,2,8,3] [] Required := by
  refine advance 6 8 ?_ step434293
  decide +kernel

theorem step409069 : Forces 13 101 15 [1,4,0,7,0,12,6,9,14,2,8,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step359044 : Forces 13 101 14 [1,4,0,7,0,12,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step409066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409067⟩, True.intro⟩, step409068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270509 : Forces 13 101 13 [1,4,0,7,0,12,6,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359044
  decide +kernel

theorem step270510 : Forces 13 101 13 [1,4,0,7,0,0,6,9,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step182751 : Forces 13 101 12 [1,4,0,7,0,0,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step270506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270507⟩, True.intro⟩, step270508⟩, step270509⟩, True.intro⟩, True.intro⟩, step270510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114662 : Forces 13 101 11 [1,4,0,7,0,0,6,9,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182751
  decide +kernel

theorem step61923 : Forces 13 101 10 [1,4,0,7,0,0,6,9,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114662
  decide +kernel

theorem step61924 : Forces 13 101 10 [1,4,0,7,0,0,6,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29119 : Forces 13 101 9 [1,4,0,7,0,0,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step61919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61920⟩, True.intro⟩, step61921⟩, step61922⟩, True.intro⟩, step61923⟩, step61924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13363 : Forces 13 101 8 [1,4,0,7,0,0,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29114⟩, True.intro⟩, step29115⟩, step29116⟩, True.intro⟩, step29117⟩, step29118⟩, True.intro⟩, step29119⟩, True.intro⟩
  decide +kernel

theorem step29120 : Forces 13 101 9 [1,4,0,0,7,0,6,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step29121 : Forces 13 101 9 [1,4,8,0,7,0,6,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step61925 : Forces 13 101 10 [1,4,0,8,7,0,6,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step61926 : Forces 13 101 10 [1,4,9,8,7,0,6,0,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step61927 : Forces 13 101 10 [1,4,0,8,7,9,6,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61928 : Forces 13 101 10 [1,4,0,8,7,0,6,9,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step61929 : Forces 13 101 10 [1,4,0,8,7,0,6,0,9,2,0,3] [] Required := by
  refine priced 9999 [(317,p 0x3262d4316932520e4c831439882c518828c2),(477,p 0x3262d431692e520e44731439882c518828c2),(317,p 0x3262d431692e4a0e44731439882c518828c2),(476,p 0x3262d421081e318a)] ?_
  decide +kernel

theorem step114663 : Forces 13 101 11 [1,4,0,8,7,0,6,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step114664 : Forces 13 101 11 [1,4,10,8,7,0,6,0,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114665 : Forces 13 101 11 [1,4,0,8,7,10,6,0,0,2,9,3] [] Required := by
  refine priced 10001 [(1667,p 0xaa2420e24318818c2),(3333,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step359045 : Forces 13 101 14 [1,4,0,8,7,0,6,10,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step359046 : Forces 13 101 14 [1,4,13,8,7,0,6,10,0,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e4483143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step449437 : Forces 13 101 18 [1,4,0,8,7,13,6,10,0,2,9,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449438 : Forces 13 101 18 [1,4,17,8,7,13,6,10,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step449439 : Forces 13 101 18 [1,4,0,8,7,13,6,10,17,2,9,3] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step445256 : Forces 13 101 17 [1,4,0,8,7,13,6,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step449437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434294 : Forces 13 101 16 [1,4,0,8,7,13,6,10,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step445256
  decide +kernel

theorem step409070 : Forces 13 101 15 [1,4,0,8,7,13,6,10,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step434294
  decide +kernel

theorem step359047 : Forces 13 101 14 [1,4,0,8,7,13,6,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409070
  decide +kernel

theorem step359048 : Forces 13 101 14 [1,4,0,8,7,0,6,10,13,2,9,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step270511 : Forces 13 101 13 [1,4,0,8,7,0,6,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step359045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359046⟩, True.intro⟩, True.intro⟩, step359047⟩, True.intro⟩, True.intro⟩, step359048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182752 : Forces 13 101 12 [1,4,0,8,7,0,6,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270511
  decide +kernel

theorem step114666 : Forces 13 101 11 [1,4,0,8,7,0,6,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182752
  decide +kernel

theorem step114667 : Forces 13 101 11 [1,4,0,8,7,0,6,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61930 : Forces 13 101 10 [1,4,0,8,7,0,6,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114664⟩, True.intro⟩, True.intro⟩, step114665⟩, True.intro⟩, step114666⟩, step114667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29122 : Forces 13 101 9 [1,4,0,8,7,0,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61926⟩, True.intro⟩, True.intro⟩, step61927⟩, True.intro⟩, step61928⟩, step61929⟩, True.intro⟩, step61930⟩, True.intro⟩
  decide +kernel

theorem step29123 : Forces 13 101 9 [1,4,0,0,7,8,6,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step61931 : Forces 13 101 10 [1,4,0,0,7,0,6,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step61932 : Forces 13 101 10 [1,4,9,0,7,0,6,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step114668 : Forces 13 101 11 [1,4,0,9,7,0,6,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114669 : Forces 13 101 11 [1,4,10,9,7,0,6,8,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114670 : Forces 13 101 11 [1,4,0,9,7,10,6,8,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step114671 : Forces 13 101 11 [1,4,0,9,7,0,6,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step182753 : Forces 13 101 12 [1,4,0,9,7,0,6,8,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step182754 : Forces 13 101 12 [1,4,11,9,7,0,6,8,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450898 : Forces 13 101 20 [1,4,0,9,7,11,6,8,0,2,10,3] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450899 : Forces 13 101 20 [1,4,19,9,7,11,6,8,0,2,10,3] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step450900 : Forces 13 101 20 [1,4,0,9,7,11,6,8,19,2,10,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step450544 : Forces 13 101 19 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step450898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449440 : Forces 13 101 18 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 4 6 ?_ step450544
  decide +kernel

theorem step445257 : Forces 13 101 17 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 5 7 ?_ step449440
  decide +kernel

theorem step434295 : Forces 13 101 16 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 3 5 ?_ step445257
  decide +kernel

theorem step409071 : Forces 13 101 15 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434295
  decide +kernel

theorem step359049 : Forces 13 101 14 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step409071
  decide +kernel

theorem step270512 : Forces 13 101 13 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359049
  decide +kernel

theorem step182755 : Forces 13 101 12 [1,4,0,9,7,11,6,8,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270512
  decide +kernel

theorem step182756 : Forces 13 101 12 [1,4,0,9,7,0,6,8,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114672 : Forces 13 101 11 [1,4,0,9,7,0,6,8,0,2,10,3] [] Required := by
  refine splitGap ?_ step182753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182754⟩, True.intro⟩, True.intro⟩, step182755⟩, True.intro⟩, True.intro⟩, step182756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61933 : Forces 13 101 10 [1,4,0,9,7,0,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114669⟩, True.intro⟩, True.intro⟩, step114670⟩, True.intro⟩, True.intro⟩, step114671⟩, True.intro⟩, step114672⟩, True.intro⟩
  decide +kernel

theorem step61934 : Forces 13 101 10 [1,4,0,0,7,9,6,8,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61935 : Forces 13 101 10 [1,4,0,0,7,0,6,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step61936 : Forces 13 101 10 [1,4,0,0,7,0,6,8,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step29124 : Forces 13 101 9 [1,4,0,0,7,0,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61932⟩, step61933⟩, True.intro⟩, step61934⟩, True.intro⟩, True.intro⟩, step61935⟩, True.intro⟩, step61936⟩, True.intro⟩
  decide +kernel

theorem step29125 : Forces 13 101 9 [1,4,0,0,7,0,6,0,8,2,0,3] [] Required := by
  refine priced 10004 [(60,p 0x64c5a862d264b41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f2c518828c2),(539,p 0x64c5a862d254a41c890628f2c518828c2),(179,p 0x64c5a862d254841c78e628d24318818c2),(539,p 0x64c5a862d254841c78e628b24318818c2),(180,p 0x64c5a862d254841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step61937 : Forces 13 101 10 [1,4,0,0,7,0,6,0,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step61938 : Forces 13 101 10 [1,4,9,0,7,0,6,0,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270513 : Forces 13 101 13 [1,4,0,9,7,0,6,0,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step270514 : Forces 13 101 13 [1,4,12,9,7,0,6,0,0,2,8,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step270515 : Forces 13 101 13 [1,4,0,9,7,12,6,0,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step409072 : Forces 13 101 15 [1,4,0,9,7,0,6,12,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409073 : Forces 13 101 15 [1,4,14,9,7,0,6,12,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step434296 : Forces 13 101 16 [1,4,0,9,7,14,6,12,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434297 : Forces 13 101 16 [1,4,15,9,7,14,6,12,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step434298 : Forces 13 101 16 [1,4,0,9,7,14,6,12,15,2,8,3] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step409074 : Forces 13 101 15 [1,4,0,9,7,14,6,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step434296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409075 : Forces 13 101 15 [1,4,0,9,7,0,6,12,14,2,8,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step359050 : Forces 13 101 14 [1,4,0,9,7,0,6,12,0,2,8,3] [] Required := by
  refine splitGap ?_ step409072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409073⟩, True.intro⟩, True.intro⟩, step409074⟩, True.intro⟩, True.intro⟩, step409075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270516 : Forces 13 101 13 [1,4,0,9,7,0,6,12,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359050
  decide +kernel

theorem step270517 : Forces 13 101 13 [1,4,0,9,7,0,6,0,12,2,8,3] [] Required := by
  refine priced 10002 [(476,p 0x32520e44731439882c518828c2),(953,p 0x2a420e3c7314318824418820c2),(1904,p 0x8420318c)] ?_
  decide +kernel

theorem step182757 : Forces 13 101 12 [1,4,0,9,7,0,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step270513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270514⟩, True.intro⟩, True.intro⟩, step270515⟩, True.intro⟩, step270516⟩, step270517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114673 : Forces 13 101 11 [1,4,0,9,7,0,6,0,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182757
  decide +kernel

theorem step61939 : Forces 13 101 10 [1,4,0,9,7,0,6,0,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114673
  decide +kernel

theorem step61940 : Forces 13 101 10 [1,4,0,0,7,9,6,0,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x1544841c58e18c4)] ?_
  decide +kernel

theorem step270518 : Forces 13 101 13 [1,4,0,0,7,0,6,9,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step270519 : Forces 13 101 13 [1,4,12,0,7,0,6,9,0,2,8,3] [] Required := by
  refine priced 10000 [(3333,p 0x52523c63142908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step409076 : Forces 13 101 15 [1,4,0,12,7,0,6,9,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409077 : Forces 13 101 15 [1,4,14,12,7,0,6,9,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step445258 : Forces 13 101 17 [1,4,0,12,7,14,6,9,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445259 : Forces 13 101 17 [1,4,16,12,7,14,6,9,0,2,8,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step445260 : Forces 13 101 17 [1,4,0,12,7,14,6,9,16,2,8,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step434299 : Forces 13 101 16 [1,4,0,12,7,14,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step445258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409078 : Forces 13 101 15 [1,4,0,12,7,14,6,9,0,2,8,3] [] Required := by
  refine advance 6 8 ?_ step434299
  decide +kernel

theorem step409079 : Forces 13 101 15 [1,4,0,12,7,0,6,9,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step359051 : Forces 13 101 14 [1,4,0,12,7,0,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step409076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409077⟩, True.intro⟩, True.intro⟩, step409078⟩, True.intro⟩, True.intro⟩, step409079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270520 : Forces 13 101 13 [1,4,0,12,7,0,6,9,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359051
  decide +kernel

theorem step270521 : Forces 13 101 13 [1,4,0,0,7,12,6,9,0,2,8,3] [] Required := by
  refine priced 10001 [(667,p 0x19292812938b1c318818c2),(2666,p 0x14948b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step270522 : Forces 13 101 13 [1,4,0,0,7,0,6,9,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step182758 : Forces 13 101 12 [1,4,0,0,7,0,6,9,0,2,8,3] [] Required := by
  refine splitGap ?_ step270518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270519⟩, step270520⟩, True.intro⟩, step270521⟩, True.intro⟩, True.intro⟩, step270522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114674 : Forces 13 101 11 [1,4,0,0,7,0,6,9,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182758
  decide +kernel

theorem step61941 : Forces 13 101 10 [1,4,0,0,7,0,6,9,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114674
  decide +kernel

theorem step61942 : Forces 13 101 10 [1,4,0,0,7,0,6,0,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29126 : Forces 13 101 9 [1,4,0,0,7,0,6,0,0,2,8,3] [] Required := by
  refine splitGap ?_ step61937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61938⟩, step61939⟩, True.intro⟩, step61940⟩, True.intro⟩, step61941⟩, step61942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13364 : Forces 13 101 8 [1,4,0,0,7,0,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29121⟩, step29122⟩, True.intro⟩, step29123⟩, True.intro⟩, step29124⟩, step29125⟩, True.intro⟩, step29126⟩, True.intro⟩
  decide +kernel

end Pure13L101
