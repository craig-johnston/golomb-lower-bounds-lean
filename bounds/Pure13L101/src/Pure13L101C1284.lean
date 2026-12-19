import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37894 : Forces 13 101 9 [1,4,0,0,0,0,3,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step79687 : Forces 13 101 10 [1,4,8,0,0,0,3,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step79688 : Forces 13 101 10 [1,4,8,9,0,0,3,7,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step217583 : Forces 13 101 12 [1,4,8,0,9,0,3,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step217584 : Forces 13 101 12 [1,4,8,11,9,0,3,7,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217585 : Forces 13 101 12 [1,4,8,0,9,11,3,7,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step217586 : Forces 13 101 12 [1,4,8,0,9,0,3,7,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step217587 : Forces 13 101 12 [1,4,8,0,9,0,3,7,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step140165 : Forces 13 101 11 [1,4,8,0,9,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step217583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217584⟩, True.intro⟩, step217585⟩, True.intro⟩, True.intro⟩, step217586⟩, True.intro⟩, step217587⟩, True.intro⟩
  decide +kernel

theorem step79689 : Forces 13 101 10 [1,4,8,0,9,0,3,7,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step140165
  decide +kernel

theorem step79690 : Forces 13 101 10 [1,4,8,0,0,9,3,7,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step79691 : Forces 13 101 10 [1,4,8,0,0,0,3,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step79692 : Forces 13 101 10 [1,4,8,0,0,0,3,7,0,6,9,2] [] Required := by
  refine priced 9998 [(833,p 0xc96940a49c8a258a41852082902),(2500,p 0x94a47962108)] ?_
  decide +kernel

theorem step37895 : Forces 13 101 9 [1,4,8,0,0,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step79687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79688⟩, step79689⟩, step79690⟩, True.intro⟩, True.intro⟩, step79691⟩, True.intro⟩, step79692⟩, True.intro⟩
  decide +kernel

theorem step79693 : Forces 13 101 10 [1,4,0,8,0,0,3,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79694 : Forces 13 101 10 [1,4,9,8,0,0,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(161,p 0x3262d464a4a0524e4d11ca40a51852882942),(323,p 0x3262d464a4a0524e44f14a40a51852882942),(806,p 0x64c5a8a94940949c89e2948),(968,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step217588 : Forces 13 101 12 [1,4,0,8,9,0,3,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217589 : Forces 13 101 12 [1,4,11,8,9,0,3,7,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217590 : Forces 13 101 12 [1,4,0,8,9,11,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step217591 : Forces 13 101 12 [1,4,0,8,9,0,3,7,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step217592 : Forces 13 101 12 [1,4,0,8,9,0,3,7,0,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140166 : Forces 13 101 11 [1,4,0,8,9,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step217588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217589⟩, True.intro⟩, True.intro⟩, step217590⟩, True.intro⟩, True.intro⟩, step217591⟩, True.intro⟩, step217592⟩, True.intro⟩
  decide +kernel

theorem step79695 : Forces 13 101 10 [1,4,0,8,9,0,3,7,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step140166
  decide +kernel

theorem step217593 : Forces 13 101 12 [1,4,0,8,0,9,3,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step217594 : Forces 13 101 12 [1,4,11,8,0,9,3,7,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step217595 : Forces 13 101 12 [1,4,0,8,11,9,3,7,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step217596 : Forces 13 101 12 [1,4,0,8,0,9,3,7,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step217597 : Forces 13 101 12 [1,4,0,8,0,9,3,7,0,6,11,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step140167 : Forces 13 101 11 [1,4,0,8,0,9,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step217593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217594⟩, True.intro⟩, step217595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217596⟩, True.intro⟩, step217597⟩, True.intro⟩
  decide +kernel

theorem step79696 : Forces 13 101 10 [1,4,0,8,0,9,3,7,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step140167
  decide +kernel

theorem step79697 : Forces 13 101 10 [1,4,0,8,0,0,3,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step310553 : Forces 13 101 13 [1,4,0,8,0,0,3,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step310554 : Forces 13 101 13 [1,4,12,8,0,0,3,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382053 : Forces 13 101 14 [1,4,0,8,12,0,3,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382054 : Forces 13 101 14 [1,4,13,8,12,0,3,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421002 : Forces 13 101 15 [1,4,0,8,12,13,3,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step451016 : Forces 13 101 22 [1,4,14,8,12,13,3,7,0,6,9,2] [21] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step451017 : Forces 13 101 22 [1,4,14,8,12,13,3,7,21,6,9,2] [] Required := by
  refine collision 1 5 8 12 38 ?_
  decide +kernel

theorem step451001 : Forces 13 101 21 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step451016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step451017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450947 : Forces 13 101 20 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine advance 3 5 ?_ step451001
  decide +kernel

theorem step450719 : Forces 13 101 19 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine advance 0 3 ?_ step450947
  decide +kernel

theorem step450037 : Forces 13 101 18 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine advance 1 3 ?_ step450719
  decide +kernel

theorem step447335 : Forces 13 101 17 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine advance 9 12 ?_ step450037
  decide +kernel

theorem step439654 : Forces 13 101 16 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step447335
  decide +kernel

theorem step421003 : Forces 13 101 15 [1,4,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine advance 9 11 ?_ step439654
  decide +kernel

theorem step421004 : Forces 13 101 15 [1,4,0,8,12,13,3,7,14,6,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step382055 : Forces 13 101 14 [1,4,0,8,12,13,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step421002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382056 : Forces 13 101 14 [1,4,0,8,12,0,3,7,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step310555 : Forces 13 101 13 [1,4,0,8,12,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step382053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382054⟩, True.intro⟩, True.intro⟩, step382055⟩, True.intro⟩, True.intro⟩, step382056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310556 : Forces 13 101 13 [1,4,0,8,0,12,3,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310557 : Forces 13 101 13 [1,4,0,8,0,0,3,7,12,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step217598 : Forces 13 101 12 [1,4,0,8,0,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step310553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310554⟩, True.intro⟩, step310555⟩, step310556⟩, True.intro⟩, True.intro⟩, step310557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140168 : Forces 13 101 11 [1,4,0,8,0,0,3,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step217598
  decide +kernel

theorem step79698 : Forces 13 101 10 [1,4,0,8,0,0,3,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step140168
  decide +kernel

theorem step37896 : Forces 13 101 9 [1,4,0,8,0,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step79693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79694⟩, True.intro⟩, step79695⟩, step79696⟩, True.intro⟩, True.intro⟩, step79697⟩, True.intro⟩, step79698⟩, True.intro⟩
  decide +kernel

theorem step79699 : Forces 13 101 10 [1,4,0,0,8,0,3,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217599 : Forces 13 101 12 [1,4,9,0,8,0,3,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step217600 : Forces 13 101 12 [1,4,9,11,8,0,3,7,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217601 : Forces 13 101 12 [1,4,9,0,8,11,3,7,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217602 : Forces 13 101 12 [1,4,9,0,8,0,3,7,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step217603 : Forces 13 101 12 [1,4,9,0,8,0,3,7,0,6,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step140169 : Forces 13 101 11 [1,4,9,0,8,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step217599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217600⟩, True.intro⟩, step217601⟩, True.intro⟩, True.intro⟩, step217602⟩, True.intro⟩, step217603⟩, True.intro⟩
  decide +kernel

theorem step79700 : Forces 13 101 10 [1,4,9,0,8,0,3,7,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step140169
  decide +kernel

theorem step217604 : Forces 13 101 12 [1,4,0,9,8,0,3,7,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217605 : Forces 13 101 12 [1,4,11,9,8,0,3,7,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step217606 : Forces 13 101 12 [1,4,0,9,8,11,3,7,0,6,0,2] [] Required := by
  refine priced 10000 [(889,p 0x64c5a8c96940a49c4a4c2c518828c2),(222,p 0x3262d454a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step217607 : Forces 13 101 12 [1,4,0,9,8,0,3,7,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step217608 : Forces 13 101 12 [1,4,0,9,8,0,3,7,0,6,11,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step140170 : Forces 13 101 11 [1,4,0,9,8,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step217604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217605⟩, True.intro⟩, True.intro⟩, step217606⟩, True.intro⟩, True.intro⟩, step217607⟩, True.intro⟩, step217608⟩, True.intro⟩
  decide +kernel

theorem step79701 : Forces 13 101 10 [1,4,0,9,8,0,3,7,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step140170
  decide +kernel

theorem step79702 : Forces 13 101 10 [1,4,0,0,8,9,3,7,0,6,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step79703 : Forces 13 101 10 [1,4,0,0,8,0,3,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step310558 : Forces 13 101 13 [1,4,0,0,8,0,3,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310559 : Forces 13 101 13 [1,4,12,0,8,0,3,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382057 : Forces 13 101 14 [1,4,0,12,8,0,3,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382058 : Forces 13 101 14 [1,4,13,12,8,0,3,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421005 : Forces 13 101 15 [1,4,0,12,8,13,3,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421006 : Forces 13 101 15 [1,4,14,12,8,13,3,7,0,6,9,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step421007 : Forces 13 101 15 [1,4,0,12,8,13,3,7,14,6,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step382059 : Forces 13 101 14 [1,4,0,12,8,13,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step421005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382060 : Forces 13 101 14 [1,4,0,12,8,0,3,7,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step310560 : Forces 13 101 13 [1,4,0,12,8,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step382057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382058⟩, True.intro⟩, True.intro⟩, step382059⟩, True.intro⟩, True.intro⟩, step382060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310561 : Forces 13 101 13 [1,4,0,0,8,12,3,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310562 : Forces 13 101 13 [1,4,0,0,8,0,3,7,12,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step217609 : Forces 13 101 12 [1,4,0,0,8,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step310558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310559⟩, step310560⟩, True.intro⟩, step310561⟩, True.intro⟩, True.intro⟩, step310562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140171 : Forces 13 101 11 [1,4,0,0,8,0,3,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step217609
  decide +kernel

theorem step79704 : Forces 13 101 10 [1,4,0,0,8,0,3,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step140171
  decide +kernel

theorem step37897 : Forces 13 101 9 [1,4,0,0,8,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step79699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79700⟩, step79701⟩, True.intro⟩, step79702⟩, True.intro⟩, True.intro⟩, step79703⟩, True.intro⟩, step79704⟩, True.intro⟩
  decide +kernel

theorem step79705 : Forces 13 101 10 [1,4,0,0,0,8,3,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step79706 : Forces 13 101 10 [1,4,9,0,0,8,3,7,0,6,0,2] [] Required := by
  refine priced 10008 [(74,p 0x3262d464c4a0624e31262a89041882084102),(220,p 0x3262d454a4a0524e25262258841842082102),(956,p 0x19316a2a4a5025271e58841842082102),(147,p 0xc98b51525281e58841842082102),(956,p 0x3262d45494a07922106)] ?_
  decide +kernel

theorem step310563 : Forces 13 101 13 [1,4,0,9,0,8,3,7,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step310564 : Forces 13 101 13 [1,4,12,9,0,8,3,7,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a525025271e3148)] ?_
  decide +kernel

theorem step310565 : Forces 13 101 13 [1,4,0,9,12,8,3,7,0,6,0,2] [] Required := by
  refine priced 42 [(2,p 0x19316a326250312718930a4944a4844818840c2),(1,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step310566 : Forces 13 101 13 [1,4,0,9,0,8,3,7,12,6,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step310567 : Forces 13 101 13 [1,4,0,9,0,8,3,7,0,6,12,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step217610 : Forces 13 101 12 [1,4,0,9,0,8,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step310563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310564⟩, True.intro⟩, step310565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310566⟩, True.intro⟩, step310567⟩, True.intro⟩
  decide +kernel

theorem step140172 : Forces 13 101 11 [1,4,0,9,0,8,3,7,0,6,0,2] [] Required := by
  refine advance 5 7 ?_ step217610
  decide +kernel

theorem step79707 : Forces 13 101 10 [1,4,0,9,0,8,3,7,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step140172
  decide +kernel

theorem step79708 : Forces 13 101 10 [1,4,0,0,9,8,3,7,0,6,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step79709 : Forces 13 101 10 [1,4,0,0,0,8,3,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step79710 : Forces 13 101 10 [1,4,0,0,0,8,3,7,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37898 : Forces 13 101 9 [1,4,0,0,0,8,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step79705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79706⟩, step79707⟩, step79708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79709⟩, True.intro⟩, step79710⟩, True.intro⟩
  decide +kernel

theorem step37899 : Forces 13 101 9 [1,4,0,0,0,0,3,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step37900 : Forces 13 101 9 [1,4,0,0,0,0,3,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16959 : Forces 13 101 8 [1,4,0,0,0,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step37894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37895⟩, step37896⟩, step37897⟩, step37898⟩, True.intro⟩, True.intro⟩, step37899⟩, True.intro⟩, step37900⟩, True.intro⟩
  decide +kernel

theorem step37901 : Forces 13 101 9 [1,4,0,0,0,0,3,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step37902 : Forces 13 101 9 [1,4,8,0,0,0,3,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step37903 : Forces 13 101 9 [1,4,0,8,0,0,3,0,7,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79711 : Forces 13 101 10 [1,4,0,0,8,0,3,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79712 : Forces 13 101 10 [1,4,9,0,8,0,3,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step79713 : Forces 13 101 10 [1,4,0,9,8,0,3,0,7,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step140173 : Forces 13 101 11 [1,4,0,0,8,9,3,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step217611 : Forces 13 101 12 [1,4,10,0,8,9,3,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step217612 : Forces 13 101 12 [1,4,10,11,8,9,3,0,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step217613 : Forces 13 101 12 [1,4,10,0,8,9,3,11,7,6,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step217614 : Forces 13 101 12 [1,4,10,0,8,9,3,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step140174 : Forces 13 101 11 [1,4,10,0,8,9,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step217611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217613⟩, True.intro⟩, True.intro⟩, step217614⟩, True.intro⟩
  decide +kernel

theorem step140175 : Forces 13 101 11 [1,4,0,10,8,9,3,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step140176 : Forces 13 101 11 [1,4,0,0,8,9,3,10,7,6,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step140177 : Forces 13 101 11 [1,4,0,0,8,9,3,0,7,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79714 : Forces 13 101 10 [1,4,0,0,8,9,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step140173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140174⟩, step140175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140176⟩, True.intro⟩, True.intro⟩, step140177⟩, True.intro⟩
  decide +kernel

theorem step79715 : Forces 13 101 10 [1,4,0,0,8,0,3,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140178 : Forces 13 101 11 [1,4,0,0,8,0,3,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140179 : Forces 13 101 11 [1,4,10,0,8,0,3,0,7,6,9,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step310568 : Forces 13 101 13 [1,4,0,10,8,0,3,0,7,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310569 : Forces 13 101 13 [1,4,12,10,8,0,3,0,7,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310570 : Forces 13 101 13 [1,4,0,10,8,12,3,0,7,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310571 : Forces 13 101 13 [1,4,0,10,8,0,3,12,7,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217615 : Forces 13 101 12 [1,4,0,10,8,0,3,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step310568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310569⟩, True.intro⟩, True.intro⟩, step310570⟩, True.intro⟩, step310571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140180 : Forces 13 101 11 [1,4,0,10,8,0,3,0,7,6,9,2] [] Required := by
  refine advance 10 12 ?_ step217615
  decide +kernel

theorem step140181 : Forces 13 101 11 [1,4,0,0,8,10,3,0,7,6,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step140182 : Forces 13 101 11 [1,4,0,0,8,0,3,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step79716 : Forces 13 101 10 [1,4,0,0,8,0,3,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step140178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140179⟩, step140180⟩, True.intro⟩, step140181⟩, True.intro⟩, step140182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37904 : Forces 13 101 9 [1,4,0,0,8,0,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step79711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79712⟩, step79713⟩, True.intro⟩, step79714⟩, True.intro⟩, step79715⟩, True.intro⟩, True.intro⟩, step79716⟩, True.intro⟩
  decide +kernel

theorem step79717 : Forces 13 101 10 [1,4,0,0,0,8,3,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step79718 : Forces 13 101 10 [1,4,9,0,0,8,3,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step79719 : Forces 13 101 10 [1,4,0,9,0,8,3,0,7,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140183 : Forces 13 101 11 [1,4,0,0,9,8,3,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step310572 : Forces 13 101 13 [1,4,10,0,9,8,3,0,7,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step310573 : Forces 13 101 13 [1,4,10,12,9,8,3,0,7,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948388418420a),(1,p 0xc5ac4210)] ?_
  decide +kernel

theorem step310574 : Forces 13 101 13 [1,4,10,0,9,8,3,12,7,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step310575 : Forces 13 101 13 [1,4,10,0,9,8,3,0,7,6,12,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step217616 : Forces 13 101 12 [1,4,10,0,9,8,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step310572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step310573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310574⟩, True.intro⟩, True.intro⟩, step310575⟩, True.intro⟩
  decide +kernel

theorem step140184 : Forces 13 101 11 [1,4,10,0,9,8,3,0,7,6,0,2] [] Required := by
  refine advance 5 7 ?_ step217616
  decide +kernel

theorem step140185 : Forces 13 101 11 [1,4,0,10,9,8,3,0,7,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step140186 : Forces 13 101 11 [1,4,0,0,9,8,3,10,7,6,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step140187 : Forces 13 101 11 [1,4,0,0,9,8,3,0,7,6,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step79720 : Forces 13 101 10 [1,4,0,0,9,8,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step140183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140184⟩, step140185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140186⟩, True.intro⟩, True.intro⟩, step140187⟩, True.intro⟩
  decide +kernel

theorem step79721 : Forces 13 101 10 [1,4,0,0,0,8,3,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step79722 : Forces 13 101 10 [1,4,0,0,0,8,3,0,7,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37905 : Forces 13 101 9 [1,4,0,0,0,8,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step79717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79718⟩, step79719⟩, step79720⟩, True.intro⟩, True.intro⟩, step79721⟩, True.intro⟩, True.intro⟩, step79722⟩, True.intro⟩
  decide +kernel

theorem step37906 : Forces 13 101 9 [1,4,0,0,0,0,3,8,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step79723 : Forces 13 101 10 [1,4,0,0,0,0,3,0,7,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step79724 : Forces 13 101 10 [1,4,9,0,0,0,3,0,7,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step217617 : Forces 13 101 12 [1,4,0,9,0,0,3,0,7,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217618 : Forces 13 101 12 [1,4,11,9,0,0,3,0,7,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step310576 : Forces 13 101 13 [1,4,0,9,11,0,3,0,7,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310577 : Forces 13 101 13 [1,4,12,9,11,0,3,0,7,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step310578 : Forces 13 101 13 [1,4,0,9,11,12,3,0,7,6,8,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step310579 : Forces 13 101 13 [1,4,0,9,11,0,3,12,7,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step217619 : Forces 13 101 12 [1,4,0,9,11,0,3,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step310576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310577⟩, True.intro⟩, True.intro⟩, step310578⟩, True.intro⟩, step310579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217620 : Forces 13 101 12 [1,4,0,9,0,11,3,0,7,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step217621 : Forces 13 101 12 [1,4,0,9,0,0,3,11,7,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step140188 : Forces 13 101 11 [1,4,0,9,0,0,3,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step217617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217618⟩, True.intro⟩, step217619⟩, step217620⟩, True.intro⟩, step217621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79725 : Forces 13 101 10 [1,4,0,9,0,0,3,0,7,6,8,2] [] Required := by
  refine advance 10 12 ?_ step140188
  decide +kernel

theorem step79726 : Forces 13 101 10 [1,4,0,0,9,0,3,0,7,6,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step79727 : Forces 13 101 10 [1,4,0,0,0,9,3,0,7,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x264a0e3cb24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step79728 : Forces 13 101 10 [1,4,0,0,0,0,3,9,7,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step37907 : Forces 13 101 9 [1,4,0,0,0,0,3,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step79723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79724⟩, step79725⟩, step79726⟩, step79727⟩, True.intro⟩, step79728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16960 : Forces 13 101 8 [1,4,0,0,0,0,3,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step37901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37902⟩, step37903⟩, step37904⟩, step37905⟩, True.intro⟩, step37906⟩, True.intro⟩, True.intro⟩, step37907⟩, True.intro⟩
  decide +kernel

end Pure13L101
