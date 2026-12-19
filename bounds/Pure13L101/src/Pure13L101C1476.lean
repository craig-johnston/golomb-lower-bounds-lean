import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40761 : Forces 13 101 9 [1,4,0,0,6,0,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84645 : Forces 13 101 10 [1,4,8,0,6,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step84646 : Forces 13 101 10 [1,4,8,9,6,0,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step145755 : Forces 13 101 11 [1,4,8,0,6,9,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step145756 : Forces 13 101 11 [1,4,8,10,6,9,7,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step224578 : Forces 13 101 12 [1,4,8,0,6,9,7,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224579 : Forces 13 101 12 [1,4,8,11,6,9,7,10,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step224580 : Forces 13 101 12 [1,4,8,0,6,9,7,10,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step224581 : Forces 13 101 12 [1,4,8,0,6,9,7,10,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step145757 : Forces 13 101 11 [1,4,8,0,6,9,7,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224580⟩, True.intro⟩, step224581⟩, True.intro⟩
  decide +kernel

theorem step145758 : Forces 13 101 11 [1,4,8,0,6,9,7,0,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step145759 : Forces 13 101 11 [1,4,8,0,6,9,7,0,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84647 : Forces 13 101 10 [1,4,8,0,6,9,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145757⟩, step145758⟩, True.intro⟩, step145759⟩, True.intro⟩
  decide +kernel

theorem step145760 : Forces 13 101 11 [1,4,8,0,6,0,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step145761 : Forces 13 101 11 [1,4,8,10,6,0,7,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step145762 : Forces 13 101 11 [1,4,8,0,6,10,7,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step145763 : Forces 13 101 11 [1,4,8,0,6,0,7,9,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step145764 : Forces 13 101 11 [1,4,8,0,6,0,7,9,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84648 : Forces 13 101 10 [1,4,8,0,6,0,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145761⟩, True.intro⟩, step145762⟩, True.intro⟩, True.intro⟩, step145763⟩, True.intro⟩, step145764⟩, True.intro⟩
  decide +kernel

theorem step84649 : Forces 13 101 10 [1,4,8,0,6,0,7,0,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step84650 : Forces 13 101 10 [1,4,8,0,6,0,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step40762 : Forces 13 101 9 [1,4,8,0,6,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84646⟩, True.intro⟩, step84647⟩, True.intro⟩, step84648⟩, step84649⟩, True.intro⟩, step84650⟩, True.intro⟩
  decide +kernel

theorem step84651 : Forces 13 101 10 [1,4,0,8,6,0,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step84652 : Forces 13 101 10 [1,4,9,8,6,0,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step145765 : Forces 13 101 11 [1,4,0,8,6,9,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145766 : Forces 13 101 11 [1,4,10,8,6,9,7,0,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step224582 : Forces 13 101 12 [1,4,0,8,6,9,7,10,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224583 : Forces 13 101 12 [1,4,11,8,6,9,7,10,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224584 : Forces 13 101 12 [1,4,0,8,6,9,7,10,11,3,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step224585 : Forces 13 101 12 [1,4,0,8,6,9,7,10,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step145767 : Forces 13 101 11 [1,4,0,8,6,9,7,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step224582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224584⟩, True.intro⟩, step224585⟩, True.intro⟩
  decide +kernel

theorem step145768 : Forces 13 101 11 [1,4,0,8,6,9,7,0,10,3,0,2] [] Required := by
  refine priced 10002 [(139,p 0x64c5a862d254a41c420c2c518828c2),(1111,p 0x64c5a862d254a41c420c2c418820c2),(139,p 0x64c5a862d254941c420c2c418820c2),(417,p 0x64c5a84210)] ?_
  decide +kernel

theorem step145769 : Forces 13 101 11 [1,4,0,8,6,9,7,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84653 : Forces 13 101 10 [1,4,0,8,6,9,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145767⟩, step145768⟩, True.intro⟩, step145769⟩, True.intro⟩
  decide +kernel

theorem step145770 : Forces 13 101 11 [1,4,0,8,6,0,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step145771 : Forces 13 101 11 [1,4,10,8,6,0,7,9,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step145772 : Forces 13 101 11 [1,4,0,8,6,10,7,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step145773 : Forces 13 101 11 [1,4,0,8,6,0,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step224586 : Forces 13 101 12 [1,4,0,8,6,0,7,9,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224587 : Forces 13 101 12 [1,4,11,8,6,0,7,9,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450963 : Forces 13 101 20 [1,4,0,8,6,11,7,9,0,3,10,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450964 : Forces 13 101 20 [1,4,19,8,6,11,7,9,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step450965 : Forces 13 101 20 [1,4,0,8,6,11,7,9,19,3,10,2] [] Required := by
  refine collision 3 7 8 11 32 ?_
  decide +kernel

theorem step450777 : Forces 13 101 19 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step450963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450206 : Forces 13 101 18 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step450777
  decide +kernel

theorem step448064 : Forces 13 101 17 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step450206
  decide +kernel

theorem step440938 : Forces 13 101 16 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step448064
  decide +kernel

theorem step423744 : Forces 13 101 15 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step440938
  decide +kernel

theorem step387033 : Forces 13 101 14 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step423744
  decide +kernel

theorem step318025 : Forces 13 101 13 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387033
  decide +kernel

theorem step224588 : Forces 13 101 12 [1,4,0,8,6,11,7,9,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318025
  decide +kernel

theorem step224589 : Forces 13 101 12 [1,4,0,8,6,0,7,9,11,3,10,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145774 : Forces 13 101 11 [1,4,0,8,6,0,7,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step224586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224587⟩, True.intro⟩, True.intro⟩, step224588⟩, True.intro⟩, True.intro⟩, step224589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84654 : Forces 13 101 10 [1,4,0,8,6,0,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145771⟩, True.intro⟩, True.intro⟩, step145772⟩, True.intro⟩, True.intro⟩, step145773⟩, True.intro⟩, step145774⟩, True.intro⟩
  decide +kernel

theorem step145775 : Forces 13 101 11 [1,4,0,8,6,0,7,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step145776 : Forces 13 101 11 [1,4,10,8,6,0,7,0,9,3,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step145777 : Forces 13 101 11 [1,4,0,8,6,10,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(139,p 0x64c5a862d254a41c420c2c518828c2),(1111,p 0x64c5a862d254a41c420c2c418820c2),(139,p 0x64c5a862d254941c420c2c418820c2),(417,p 0x64c5a84210)] ?_
  decide +kernel

theorem step145778 : Forces 13 101 11 [1,4,0,8,6,0,7,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step145779 : Forces 13 101 11 [1,4,0,8,6,0,7,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84655 : Forces 13 101 10 [1,4,0,8,6,0,7,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145776⟩, True.intro⟩, True.intro⟩, step145777⟩, True.intro⟩, step145778⟩, True.intro⟩, True.intro⟩, step145779⟩, True.intro⟩
  decide +kernel

theorem step84656 : Forces 13 101 10 [1,4,0,8,6,0,7,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step40763 : Forces 13 101 9 [1,4,0,8,6,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84652⟩, True.intro⟩, True.intro⟩, step84653⟩, True.intro⟩, step84654⟩, step84655⟩, True.intro⟩, step84656⟩, True.intro⟩
  decide +kernel

theorem step84657 : Forces 13 101 10 [1,4,0,0,6,8,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step84658 : Forces 13 101 10 [1,4,9,0,6,8,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step84659 : Forces 13 101 10 [1,4,0,9,6,8,7,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step145780 : Forces 13 101 11 [1,4,0,0,6,8,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step145781 : Forces 13 101 11 [1,4,10,0,6,8,7,9,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step145782 : Forces 13 101 11 [1,4,0,10,6,8,7,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step145783 : Forces 13 101 11 [1,4,0,0,6,8,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145784 : Forces 13 101 11 [1,4,0,0,6,8,7,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84660 : Forces 13 101 10 [1,4,0,0,6,8,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145781⟩, step145782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145783⟩, True.intro⟩, step145784⟩, True.intro⟩
  decide +kernel

theorem step145785 : Forces 13 101 11 [1,4,0,0,6,8,7,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145786 : Forces 13 101 11 [1,4,10,0,6,8,7,0,9,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step224590 : Forces 13 101 12 [1,4,0,10,6,8,7,0,9,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step224591 : Forces 13 101 12 [1,4,11,10,6,8,7,0,9,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224592 : Forces 13 101 12 [1,4,0,10,6,8,7,11,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step224593 : Forces 13 101 12 [1,4,0,10,6,8,7,0,9,3,11,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step145787 : Forces 13 101 11 [1,4,0,10,6,8,7,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step224590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224592⟩, True.intro⟩, True.intro⟩, step224593⟩, True.intro⟩
  decide +kernel

theorem step145788 : Forces 13 101 11 [1,4,0,0,6,8,7,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145789 : Forces 13 101 11 [1,4,0,0,6,8,7,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84661 : Forces 13 101 10 [1,4,0,0,6,8,7,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145786⟩, step145787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145788⟩, True.intro⟩, True.intro⟩, step145789⟩, True.intro⟩
  decide +kernel

theorem step84662 : Forces 13 101 10 [1,4,0,0,6,8,7,0,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40764 : Forces 13 101 9 [1,4,0,0,6,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84658⟩, step84659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84660⟩, step84661⟩, True.intro⟩, step84662⟩, True.intro⟩
  decide +kernel

theorem step84663 : Forces 13 101 10 [1,4,0,0,6,0,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step145790 : Forces 13 101 11 [1,4,9,0,6,0,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step145791 : Forces 13 101 11 [1,4,9,10,6,0,7,8,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step224594 : Forces 13 101 12 [1,4,9,0,6,10,7,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224595 : Forces 13 101 12 [1,4,9,11,6,10,7,8,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step224596 : Forces 13 101 12 [1,4,9,0,6,10,7,8,11,3,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step224597 : Forces 13 101 12 [1,4,9,0,6,10,7,8,0,3,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step145792 : Forces 13 101 11 [1,4,9,0,6,10,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224596⟩, True.intro⟩, step224597⟩, True.intro⟩
  decide +kernel

theorem step145793 : Forces 13 101 11 [1,4,9,0,6,0,7,8,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step145794 : Forces 13 101 11 [1,4,9,0,6,0,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84664 : Forces 13 101 10 [1,4,9,0,6,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145791⟩, True.intro⟩, step145792⟩, True.intro⟩, True.intro⟩, step145793⟩, True.intro⟩, step145794⟩, True.intro⟩
  decide +kernel

theorem step84665 : Forces 13 101 10 [1,4,0,9,6,0,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step84666 : Forces 13 101 10 [1,4,0,0,6,9,7,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step84667 : Forces 13 101 10 [1,4,0,0,6,0,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step145795 : Forces 13 101 11 [1,4,0,0,6,0,7,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step145796 : Forces 13 101 11 [1,4,10,0,6,0,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387034 : Forces 13 101 14 [1,4,0,10,6,0,7,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387035 : Forces 13 101 14 [1,4,13,10,6,0,7,8,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step450207 : Forces 13 101 18 [1,4,0,10,6,13,7,8,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450778 : Forces 13 101 19 [1,4,17,10,6,13,7,8,0,3,9,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450779 : Forces 13 101 19 [1,4,17,10,6,13,7,8,18,3,9,2] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step450208 : Forces 13 101 18 [1,4,17,10,6,13,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step450778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450209 : Forces 13 101 18 [1,4,0,10,6,13,7,8,17,3,9,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step448065 : Forces 13 101 17 [1,4,0,10,6,13,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step450207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440939 : Forces 13 101 16 [1,4,0,10,6,13,7,8,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step448065
  decide +kernel

theorem step423745 : Forces 13 101 15 [1,4,0,10,6,13,7,8,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step440939
  decide +kernel

theorem step387036 : Forces 13 101 14 [1,4,0,10,6,13,7,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423745
  decide +kernel

theorem step387037 : Forces 13 101 14 [1,4,0,10,6,0,7,8,13,3,9,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step318026 : Forces 13 101 13 [1,4,0,10,6,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step387034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387035⟩, True.intro⟩, True.intro⟩, step387036⟩, True.intro⟩, True.intro⟩, step387037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224598 : Forces 13 101 12 [1,4,0,10,6,0,7,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318026
  decide +kernel

theorem step145797 : Forces 13 101 11 [1,4,0,10,6,0,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224598
  decide +kernel

theorem step145798 : Forces 13 101 11 [1,4,0,0,6,10,7,8,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x29291618c6)] ?_
  decide +kernel

theorem step145799 : Forces 13 101 11 [1,4,0,0,6,0,7,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step84668 : Forces 13 101 10 [1,4,0,0,6,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step145795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145796⟩, step145797⟩, True.intro⟩, step145798⟩, True.intro⟩, True.intro⟩, step145799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40765 : Forces 13 101 9 [1,4,0,0,6,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84664⟩, step84665⟩, True.intro⟩, step84666⟩, True.intro⟩, True.intro⟩, step84667⟩, True.intro⟩, step84668⟩, True.intro⟩
  decide +kernel

theorem step84669 : Forces 13 101 10 [1,4,0,0,6,0,7,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step145800 : Forces 13 101 11 [1,4,9,0,6,0,7,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step145801 : Forces 13 101 11 [1,4,9,10,6,0,7,0,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step318027 : Forces 13 101 13 [1,4,9,0,6,10,7,0,8,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step318028 : Forces 13 101 13 [1,4,9,12,6,10,7,0,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step318029 : Forces 13 101 13 [1,4,9,0,6,10,7,12,8,3,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step318030 : Forces 13 101 13 [1,4,9,0,6,10,7,0,8,3,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step224599 : Forces 13 101 12 [1,4,9,0,6,10,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step318027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318029⟩, True.intro⟩, True.intro⟩, step318030⟩, True.intro⟩
  decide +kernel

theorem step145802 : Forces 13 101 11 [1,4,9,0,6,10,7,0,8,3,0,2] [] Required := by
  refine advance 8 10 ?_ step224599
  decide +kernel

theorem step145803 : Forces 13 101 11 [1,4,9,0,6,0,7,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step145804 : Forces 13 101 11 [1,4,9,0,6,0,7,0,8,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step84670 : Forces 13 101 10 [1,4,9,0,6,0,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step145800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145801⟩, True.intro⟩, step145802⟩, True.intro⟩, step145803⟩, True.intro⟩, True.intro⟩, step145804⟩, True.intro⟩
  decide +kernel

theorem step84671 : Forces 13 101 10 [1,4,0,9,6,0,7,0,8,3,0,2] [] Required := by
  refine priced 10002 [(196,p 0x3262d4316932520e44831439882c518828c2),(196,p 0x3262d431692e520e44731439882c518828c2),(588,p 0x3262d431692a520e44731439882c418820c2),(589,p 0x3262d431692a420e3c7314318824318818c2)] ?_
  decide +kernel

theorem step145805 : Forces 13 101 11 [1,4,0,0,6,9,7,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145806 : Forces 13 101 11 [1,4,10,0,6,9,7,0,8,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145807 : Forces 13 101 11 [1,4,0,10,6,9,7,0,8,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step145808 : Forces 13 101 11 [1,4,0,0,6,9,7,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145809 : Forces 13 101 11 [1,4,0,0,6,9,7,0,8,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84672 : Forces 13 101 10 [1,4,0,0,6,9,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step145805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145806⟩, step145807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145808⟩, True.intro⟩, True.intro⟩, step145809⟩, True.intro⟩
  decide +kernel

theorem step84673 : Forces 13 101 10 [1,4,0,0,6,0,7,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step84674 : Forces 13 101 10 [1,4,0,0,6,0,7,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40766 : Forces 13 101 9 [1,4,0,0,6,0,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84670⟩, step84671⟩, True.intro⟩, step84672⟩, True.intro⟩, step84673⟩, True.intro⟩, True.intro⟩, step84674⟩, True.intro⟩
  decide +kernel

theorem step84675 : Forces 13 101 10 [1,4,0,0,6,0,7,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84676 : Forces 13 101 10 [1,4,9,0,6,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318031 : Forces 13 101 13 [1,4,0,9,6,0,7,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318032 : Forces 13 101 13 [1,4,12,9,6,0,7,0,0,3,8,2] [] Required := by
  refine priced 9 [(1,p 0xca64a0e4473143188),(1,p 0x1544841c398c),(1,p 0x1344841c318c)] ?_
  decide +kernel

theorem step423746 : Forces 13 101 15 [1,4,0,9,6,12,7,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423747 : Forces 13 101 15 [1,4,14,9,6,12,7,0,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step448066 : Forces 13 101 17 [1,4,0,9,6,12,7,14,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448067 : Forces 13 101 17 [1,4,16,9,6,12,7,14,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step448068 : Forces 13 101 17 [1,4,0,9,6,12,7,14,16,3,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step440940 : Forces 13 101 16 [1,4,0,9,6,12,7,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step448066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423748 : Forces 13 101 15 [1,4,0,9,6,12,7,14,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440940
  decide +kernel

theorem step423749 : Forces 13 101 15 [1,4,0,9,6,12,7,0,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step387038 : Forces 13 101 14 [1,4,0,9,6,12,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423748⟩, step423749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318033 : Forces 13 101 13 [1,4,0,9,6,12,7,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387038
  decide +kernel

theorem step423750 : Forces 13 101 15 [1,4,0,9,6,0,7,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423751 : Forces 13 101 15 [1,4,14,9,6,0,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step448069 : Forces 13 101 17 [1,4,0,9,6,14,7,12,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448070 : Forces 13 101 17 [1,4,16,9,6,14,7,12,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step448071 : Forces 13 101 17 [1,4,0,9,6,14,7,12,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440941 : Forces 13 101 16 [1,4,0,9,6,14,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step448069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423752 : Forces 13 101 15 [1,4,0,9,6,14,7,12,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440941
  decide +kernel

theorem step448072 : Forces 13 101 17 [1,4,0,9,6,0,7,12,14,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448073 : Forces 13 101 17 [1,4,16,9,6,0,7,12,14,3,8,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step448074 : Forces 13 101 17 [1,4,0,9,6,16,7,12,14,3,8,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step440942 : Forces 13 101 16 [1,4,0,9,6,0,7,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step448072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448073⟩, True.intro⟩, True.intro⟩, step448074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423753 : Forces 13 101 15 [1,4,0,9,6,0,7,12,14,3,8,2] [] Required := by
  refine advance 3 5 ?_ step440942
  decide +kernel

theorem step387039 : Forces 13 101 14 [1,4,0,9,6,0,7,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423751⟩, True.intro⟩, True.intro⟩, step423752⟩, True.intro⟩, True.intro⟩, step423753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318034 : Forces 13 101 13 [1,4,0,9,6,0,7,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387039
  decide +kernel

theorem step318035 : Forces 13 101 13 [1,4,0,9,6,0,7,0,12,3,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step224600 : Forces 13 101 12 [1,4,0,9,6,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318032⟩, True.intro⟩, True.intro⟩, step318033⟩, True.intro⟩, step318034⟩, step318035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145810 : Forces 13 101 11 [1,4,0,9,6,0,7,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224600
  decide +kernel

theorem step84677 : Forces 13 101 10 [1,4,0,9,6,0,7,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145810
  decide +kernel

theorem step84678 : Forces 13 101 10 [1,4,0,0,6,9,7,0,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step318036 : Forces 13 101 13 [1,4,0,0,6,0,7,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step318037 : Forces 13 101 13 [1,4,12,0,6,0,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step423754 : Forces 13 101 15 [1,4,0,12,6,0,7,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423755 : Forces 13 101 15 [1,4,14,12,6,0,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440943 : Forces 13 101 16 [1,4,0,12,6,14,7,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440944 : Forces 13 101 16 [1,4,15,12,6,14,7,9,0,3,8,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step440945 : Forces 13 101 16 [1,4,0,12,6,14,7,9,15,3,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step423756 : Forces 13 101 15 [1,4,0,12,6,14,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step440943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423757 : Forces 13 101 15 [1,4,0,12,6,0,7,9,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step387040 : Forces 13 101 14 [1,4,0,12,6,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423755⟩, True.intro⟩, True.intro⟩, step423756⟩, True.intro⟩, True.intro⟩, step423757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318038 : Forces 13 101 13 [1,4,0,12,6,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387040
  decide +kernel

theorem step423758 : Forces 13 101 15 [1,4,0,0,6,12,7,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423759 : Forces 13 101 15 [1,4,14,0,6,12,7,9,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step440946 : Forces 13 101 16 [1,4,0,14,6,12,7,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440947 : Forces 13 101 16 [1,4,15,14,6,12,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step440948 : Forces 13 101 16 [1,4,0,14,6,12,7,9,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step423760 : Forces 13 101 15 [1,4,0,14,6,12,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step440946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423761 : Forces 13 101 15 [1,4,0,0,6,12,7,9,14,3,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step387041 : Forces 13 101 14 [1,4,0,0,6,12,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423759⟩, step423760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318039 : Forces 13 101 13 [1,4,0,0,6,12,7,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387041
  decide +kernel

theorem step318040 : Forces 13 101 13 [1,4,0,0,6,0,7,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step224601 : Forces 13 101 12 [1,4,0,0,6,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318037⟩, step318038⟩, True.intro⟩, step318039⟩, True.intro⟩, True.intro⟩, step318040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145811 : Forces 13 101 11 [1,4,0,0,6,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224601
  decide +kernel

theorem step84679 : Forces 13 101 10 [1,4,0,0,6,0,7,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step145811
  decide +kernel

theorem step84680 : Forces 13 101 10 [1,4,0,0,6,0,7,0,9,3,8,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step40767 : Forces 13 101 9 [1,4,0,0,6,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step84675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84676⟩, step84677⟩, True.intro⟩, step84678⟩, True.intro⟩, step84679⟩, step84680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18382 : Forces 13 101 8 [1,4,0,0,6,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40762⟩, step40763⟩, True.intro⟩, step40764⟩, True.intro⟩, step40765⟩, step40766⟩, True.intro⟩, step40767⟩, True.intro⟩
  decide +kernel

end Pure13L101
