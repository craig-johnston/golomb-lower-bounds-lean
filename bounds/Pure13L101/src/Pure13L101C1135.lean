import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35643 : Forces 13 101 9 [1,4,0,0,3,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75753 : Forces 13 101 10 [1,4,8,0,3,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75754 : Forces 13 101 10 [1,4,8,9,3,0,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75755 : Forces 13 101 10 [1,4,8,0,3,9,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step135702 : Forces 13 101 11 [1,4,8,0,3,0,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135703 : Forces 13 101 11 [1,4,8,10,3,0,7,9,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135704 : Forces 13 101 11 [1,4,8,0,3,10,7,9,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135705 : Forces 13 101 11 [1,4,8,0,3,0,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step135706 : Forces 13 101 11 [1,4,8,0,3,0,7,9,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75756 : Forces 13 101 10 [1,4,8,0,3,0,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step135702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135703⟩, True.intro⟩, step135704⟩, True.intro⟩, True.intro⟩, step135705⟩, True.intro⟩, step135706⟩, True.intro⟩
  decide +kernel

theorem step135707 : Forces 13 101 11 [1,4,8,0,3,0,7,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135708 : Forces 13 101 11 [1,4,8,10,3,0,7,0,9,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135709 : Forces 13 101 11 [1,4,8,0,3,10,7,0,9,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135710 : Forces 13 101 11 [1,4,8,0,3,0,7,10,9,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135711 : Forces 13 101 11 [1,4,8,0,3,0,7,0,9,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75757 : Forces 13 101 10 [1,4,8,0,3,0,7,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step135707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135708⟩, True.intro⟩, step135709⟩, True.intro⟩, step135710⟩, True.intro⟩, True.intro⟩, step135711⟩, True.intro⟩
  decide +kernel

theorem step75758 : Forces 13 101 10 [1,4,8,0,3,0,7,0,0,6,9,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step35644 : Forces 13 101 9 [1,4,8,0,3,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step75753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75754⟩, True.intro⟩, step75755⟩, True.intro⟩, step75756⟩, step75757⟩, True.intro⟩, step75758⟩, True.intro⟩
  decide +kernel

theorem step75759 : Forces 13 101 10 [1,4,0,8,3,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75760 : Forces 13 101 10 [1,4,9,8,3,0,7,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step75761 : Forces 13 101 10 [1,4,0,8,3,9,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(77,p 0x3262d46592907128308414420834518828c2),(461,p 0x3262d46552907108308414420834518828c2),(539,p 0xc98b51954941c420c2c418820c2),(846,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step75762 : Forces 13 101 10 [1,4,0,8,3,0,7,9,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75763 : Forces 13 101 10 [1,4,0,8,3,0,7,0,9,6,0,2] [] Required := by
  refine priced 10000 [(556,p 0x3262d4316932520e44831439882c518828c2),(555,p 0x3262d431692a520e44831439882c518828c2),(1111,p 0xc5ac318c)] ?_
  decide +kernel

theorem step75764 : Forces 13 101 10 [1,4,0,8,3,0,7,0,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step35645 : Forces 13 101 9 [1,4,0,8,3,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step75759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75760⟩, True.intro⟩, True.intro⟩, step75761⟩, True.intro⟩, step75762⟩, step75763⟩, True.intro⟩, step75764⟩, True.intro⟩
  decide +kernel

theorem step35646 : Forces 13 101 9 [1,4,0,0,3,8,7,0,0,6,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step75765 : Forces 13 101 10 [1,4,0,0,3,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step135712 : Forces 13 101 11 [1,4,9,0,3,0,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135713 : Forces 13 101 11 [1,4,9,10,3,0,7,8,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135714 : Forces 13 101 11 [1,4,9,0,3,10,7,8,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step135715 : Forces 13 101 11 [1,4,9,0,3,0,7,8,10,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step212405 : Forces 13 101 12 [1,4,9,0,3,0,7,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step212406 : Forces 13 101 12 [1,4,9,11,3,0,7,8,0,6,10,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212407 : Forces 13 101 12 [1,4,9,0,3,11,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step212408 : Forces 13 101 12 [1,4,9,0,3,0,7,8,11,6,10,2] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step135716 : Forces 13 101 11 [1,4,9,0,3,0,7,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step212405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212406⟩, True.intro⟩, step212407⟩, True.intro⟩, True.intro⟩, step212408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75766 : Forces 13 101 10 [1,4,9,0,3,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step135712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135713⟩, True.intro⟩, step135714⟩, True.intro⟩, True.intro⟩, step135715⟩, True.intro⟩, step135716⟩, True.intro⟩
  decide +kernel

theorem step75767 : Forces 13 101 10 [1,4,0,9,3,0,7,8,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75768 : Forces 13 101 10 [1,4,0,0,3,9,7,8,0,6,0,2] [] Required := by
  refine priced 10005 [(161,p 0x3262d464c4a0624e29261492913c618830c2),(162,p 0x3262d464c4a0524e292612929134618830c2),(1774,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step75769 : Forces 13 101 10 [1,4,0,0,3,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step75770 : Forces 13 101 10 [1,4,0,0,3,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step35647 : Forces 13 101 9 [1,4,0,0,3,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step75765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75766⟩, step75767⟩, True.intro⟩, step75768⟩, True.intro⟩, True.intro⟩, step75769⟩, True.intro⟩, step75770⟩, True.intro⟩
  decide +kernel

theorem step75771 : Forces 13 101 10 [1,4,0,0,3,0,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75772 : Forces 13 101 10 [1,4,9,0,3,0,7,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step135717 : Forces 13 101 11 [1,4,0,9,3,0,7,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135718 : Forces 13 101 11 [1,4,10,9,3,0,7,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step135719 : Forces 13 101 11 [1,4,0,9,3,10,7,0,8,6,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b499310714830a4144a083c718838c2),(714,p 0xc98b50c5a4a948388418420a2c518828c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step135720 : Forces 13 101 11 [1,4,0,9,3,0,7,10,8,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135721 : Forces 13 101 11 [1,4,0,9,3,0,7,0,8,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step75773 : Forces 13 101 10 [1,4,0,9,3,0,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step135717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135718⟩, True.intro⟩, True.intro⟩, step135719⟩, True.intro⟩, step135720⟩, True.intro⟩, True.intro⟩, step135721⟩, True.intro⟩
  decide +kernel

theorem step135722 : Forces 13 101 11 [1,4,0,0,3,9,7,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step135723 : Forces 13 101 11 [1,4,10,0,3,9,7,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step135724 : Forces 13 101 11 [1,4,0,10,3,9,7,0,8,6,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b499310714830a4144a083c718838c2),(714,p 0xc98b50c5a4a948388418420a2c518828c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step135725 : Forces 13 101 11 [1,4,0,0,3,9,7,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step135726 : Forces 13 101 11 [1,4,0,0,3,9,7,0,8,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step75774 : Forces 13 101 10 [1,4,0,0,3,9,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step135722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135723⟩, step135724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135725⟩, True.intro⟩, True.intro⟩, step135726⟩, True.intro⟩
  decide +kernel

theorem step75775 : Forces 13 101 10 [1,4,0,0,3,0,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step135727 : Forces 13 101 11 [1,4,0,0,3,0,7,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135728 : Forces 13 101 11 [1,4,10,0,3,0,7,0,8,6,9,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step305054 : Forces 13 101 13 [1,4,0,10,3,0,7,0,8,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305055 : Forces 13 101 13 [1,4,12,10,3,0,7,0,8,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305056 : Forces 13 101 13 [1,4,0,10,3,12,7,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305057 : Forces 13 101 13 [1,4,0,10,3,0,7,12,8,6,9,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step212409 : Forces 13 101 12 [1,4,0,10,3,0,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step305054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305055⟩, True.intro⟩, True.intro⟩, step305056⟩, True.intro⟩, step305057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135729 : Forces 13 101 11 [1,4,0,10,3,0,7,0,8,6,9,2] [] Required := by
  refine advance 10 12 ?_ step212409
  decide +kernel

theorem step135730 : Forces 13 101 11 [1,4,0,0,3,10,7,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step135731 : Forces 13 101 11 [1,4,0,0,3,0,7,10,8,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step75776 : Forces 13 101 10 [1,4,0,0,3,0,7,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step135727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135728⟩, step135729⟩, True.intro⟩, step135730⟩, True.intro⟩, step135731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35648 : Forces 13 101 9 [1,4,0,0,3,0,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step75771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75772⟩, step75773⟩, True.intro⟩, step75774⟩, True.intro⟩, step75775⟩, True.intro⟩, True.intro⟩, step75776⟩, True.intro⟩
  decide +kernel

theorem step75777 : Forces 13 101 10 [1,4,0,0,3,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75778 : Forces 13 101 10 [1,4,9,0,3,0,7,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step212410 : Forces 13 101 12 [1,4,0,9,3,0,7,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212411 : Forces 13 101 12 [1,4,11,9,3,0,7,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step212412 : Forces 13 101 12 [1,4,0,9,3,11,7,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step378055 : Forces 13 101 14 [1,4,0,9,3,0,7,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378056 : Forces 13 101 14 [1,4,13,9,3,0,7,11,0,6,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step378057 : Forces 13 101 14 [1,4,0,9,3,13,7,11,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step438722 : Forces 13 101 16 [1,4,0,9,3,0,7,11,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438723 : Forces 13 101 16 [1,4,15,9,3,0,7,11,13,6,8,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step438724 : Forces 13 101 16 [1,4,0,9,3,15,7,11,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step418835 : Forces 13 101 15 [1,4,0,9,3,0,7,11,13,6,8,2] [] Required := by
  refine splitGap ?_ step438722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438723⟩, True.intro⟩, True.intro⟩, step438724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378058 : Forces 13 101 14 [1,4,0,9,3,0,7,11,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step418835
  decide +kernel

theorem step305058 : Forces 13 101 13 [1,4,0,9,3,0,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step378055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378056⟩, True.intro⟩, True.intro⟩, step378057⟩, True.intro⟩, True.intro⟩, step378058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212413 : Forces 13 101 12 [1,4,0,9,3,0,7,11,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step305058
  decide +kernel

theorem step378059 : Forces 13 101 14 [1,4,0,9,3,0,7,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378060 : Forces 13 101 14 [1,4,13,9,3,0,7,0,11,6,8,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step378061 : Forces 13 101 14 [1,4,0,9,3,13,7,0,11,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step438725 : Forces 13 101 16 [1,4,0,9,3,0,7,13,11,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438726 : Forces 13 101 16 [1,4,15,9,3,0,7,13,11,6,8,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step438727 : Forces 13 101 16 [1,4,0,9,3,15,7,13,11,6,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step418836 : Forces 13 101 15 [1,4,0,9,3,0,7,13,11,6,8,2] [] Required := by
  refine splitGap ?_ step438725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438726⟩, True.intro⟩, True.intro⟩, step438727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378062 : Forces 13 101 14 [1,4,0,9,3,0,7,13,11,6,8,2] [] Required := by
  refine advance 9 11 ?_ step418836
  decide +kernel

theorem step305059 : Forces 13 101 13 [1,4,0,9,3,0,7,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step378059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378060⟩, True.intro⟩, True.intro⟩, step378061⟩, True.intro⟩, step378062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212414 : Forces 13 101 12 [1,4,0,9,3,0,7,0,11,6,8,2] [] Required := by
  refine advance 3 5 ?_ step305059
  decide +kernel

theorem step135732 : Forces 13 101 11 [1,4,0,9,3,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step212410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212411⟩, True.intro⟩, True.intro⟩, step212412⟩, True.intro⟩, step212413⟩, step212414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75779 : Forces 13 101 10 [1,4,0,9,3,0,7,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step135732
  decide +kernel

theorem step75780 : Forces 13 101 10 [1,4,0,0,3,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step75781 : Forces 13 101 10 [1,4,0,0,3,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step212415 : Forces 13 101 12 [1,4,0,0,3,0,7,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212416 : Forces 13 101 12 [1,4,11,0,3,0,7,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step212417 : Forces 13 101 12 [1,4,0,11,3,0,7,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step212418 : Forces 13 101 12 [1,4,0,0,3,11,7,0,9,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step212419 : Forces 13 101 12 [1,4,0,0,3,0,7,11,9,6,8,2] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135733 : Forces 13 101 11 [1,4,0,0,3,0,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step212415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212416⟩, step212417⟩, True.intro⟩, step212418⟩, True.intro⟩, step212419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75782 : Forces 13 101 10 [1,4,0,0,3,0,7,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step135733
  decide +kernel

theorem step35649 : Forces 13 101 9 [1,4,0,0,3,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step75777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75778⟩, step75779⟩, True.intro⟩, step75780⟩, True.intro⟩, step75781⟩, step75782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15876 : Forces 13 101 8 [1,4,0,0,3,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step35643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35644⟩, step35645⟩, True.intro⟩, step35646⟩, True.intro⟩, step35647⟩, step35648⟩, True.intro⟩, step35649⟩, True.intro⟩
  decide +kernel

theorem step35650 : Forces 13 101 9 [1,4,0,0,3,0,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step75783 : Forces 13 101 10 [1,4,8,0,3,0,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step75784 : Forces 13 101 10 [1,4,8,9,3,0,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75785 : Forces 13 101 10 [1,4,8,0,3,9,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step135734 : Forces 13 101 11 [1,4,8,0,3,0,9,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135735 : Forces 13 101 11 [1,4,8,10,3,0,9,7,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135736 : Forces 13 101 11 [1,4,8,0,3,10,9,7,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step135737 : Forces 13 101 11 [1,4,8,0,3,0,9,7,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step135738 : Forces 13 101 11 [1,4,8,0,3,0,9,7,0,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75786 : Forces 13 101 10 [1,4,8,0,3,0,9,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step135734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135735⟩, True.intro⟩, step135736⟩, True.intro⟩, True.intro⟩, step135737⟩, True.intro⟩, step135738⟩, True.intro⟩
  decide +kernel

theorem step75787 : Forces 13 101 10 [1,4,8,0,3,0,0,7,9,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75788 : Forces 13 101 10 [1,4,8,0,3,0,0,7,0,6,9,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step35651 : Forces 13 101 9 [1,4,8,0,3,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step75783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75784⟩, True.intro⟩, step75785⟩, step75786⟩, True.intro⟩, step75787⟩, True.intro⟩, step75788⟩, True.intro⟩
  decide +kernel

theorem step35652 : Forces 13 101 9 [1,4,0,8,3,0,0,7,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step75789 : Forces 13 101 10 [1,4,0,0,3,8,0,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step135739 : Forces 13 101 11 [1,4,9,0,3,8,0,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step135740 : Forces 13 101 11 [1,4,9,10,3,8,0,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135741 : Forces 13 101 11 [1,4,9,0,3,8,10,7,0,6,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step135742 : Forces 13 101 11 [1,4,9,0,3,8,0,7,10,6,0,2] [] Required := by
  refine priced 10000 [(455,p 0x19316a18b48c5a0a92730939468c41862083102),(454,p 0x19316a18b48c5a0a92730839468c41852082902),(1364,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step135743 : Forces 13 101 11 [1,4,9,0,3,8,0,7,0,6,10,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step75790 : Forces 13 101 10 [1,4,9,0,3,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step135739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135740⟩, True.intro⟩, True.intro⟩, step135741⟩, True.intro⟩, step135742⟩, True.intro⟩, step135743⟩, True.intro⟩
  decide +kernel

theorem step75791 : Forces 13 101 10 [1,4,0,9,3,8,0,7,0,6,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step75792 : Forces 13 101 10 [1,4,0,0,3,8,9,7,0,6,0,2] [] Required := by
  refine priced 10005 [(161,p 0x3262d464c4a0624e29261492913c618830c2),(162,p 0x3262d464c4a0524e292612929134618830c2),(1774,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step135744 : Forces 13 101 11 [1,4,0,0,3,8,0,7,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step135745 : Forces 13 101 11 [1,4,10,0,3,8,0,7,9,6,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step135746 : Forces 13 101 11 [1,4,0,10,3,8,0,7,9,6,0,2] [] Required := by
  refine priced 9997 [(714,p 0x19316a18b48c5a0a94730939439c834618830c2),(357,p 0x64c5a85ad244739839ca1c318818c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step135747 : Forces 13 101 11 [1,4,0,0,3,8,10,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step135748 : Forces 13 101 11 [1,4,0,0,3,8,0,7,9,6,10,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step75793 : Forces 13 101 10 [1,4,0,0,3,8,0,7,9,6,0,2] [] Required := by
  refine splitGap ?_ step135744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135745⟩, step135746⟩, True.intro⟩, True.intro⟩, step135747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135748⟩, True.intro⟩
  decide +kernel

theorem step75794 : Forces 13 101 10 [1,4,0,0,3,8,0,7,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step35653 : Forces 13 101 9 [1,4,0,0,3,8,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step75789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75790⟩, step75791⟩, True.intro⟩, True.intro⟩, step75792⟩, True.intro⟩, step75793⟩, True.intro⟩, step75794⟩, True.intro⟩
  decide +kernel

theorem step75795 : Forces 13 101 10 [1,4,0,0,3,0,8,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step135749 : Forces 13 101 11 [1,4,9,0,3,0,8,7,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135750 : Forces 13 101 11 [1,4,9,10,3,0,8,7,0,6,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135751 : Forces 13 101 11 [1,4,9,0,3,10,8,7,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step135752 : Forces 13 101 11 [1,4,9,0,3,0,8,7,10,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step212420 : Forces 13 101 12 [1,4,9,0,3,0,8,7,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step212421 : Forces 13 101 12 [1,4,9,11,3,0,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212422 : Forces 13 101 12 [1,4,9,0,3,11,8,7,0,6,10,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step212423 : Forces 13 101 12 [1,4,9,0,3,0,8,7,11,6,10,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step135753 : Forces 13 101 11 [1,4,9,0,3,0,8,7,0,6,10,2] [] Required := by
  refine splitGap ?_ step212420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212421⟩, True.intro⟩, step212422⟩, True.intro⟩, True.intro⟩, step212423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75796 : Forces 13 101 10 [1,4,9,0,3,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step135749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135750⟩, True.intro⟩, step135751⟩, True.intro⟩, True.intro⟩, step135752⟩, True.intro⟩, step135753⟩, True.intro⟩
  decide +kernel

theorem step75797 : Forces 13 101 10 [1,4,0,9,3,0,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75798 : Forces 13 101 10 [1,4,0,0,3,9,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0624e292614929144718838c2),(1177,p 0x64c5a8a92940d1c318818c2),(588,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step75799 : Forces 13 101 10 [1,4,0,0,3,0,8,7,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step75800 : Forces 13 101 10 [1,4,0,0,3,0,8,7,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step35654 : Forces 13 101 9 [1,4,0,0,3,0,8,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step75795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75796⟩, step75797⟩, True.intro⟩, step75798⟩, True.intro⟩, True.intro⟩, step75799⟩, True.intro⟩, step75800⟩, True.intro⟩
  decide +kernel

theorem step35655 : Forces 13 101 9 [1,4,0,0,3,0,0,7,8,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step75801 : Forces 13 101 10 [1,4,0,0,3,0,0,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step75802 : Forces 13 101 10 [1,4,9,0,3,0,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step212424 : Forces 13 101 12 [1,4,0,9,3,0,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212425 : Forces 13 101 12 [1,4,11,9,3,0,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step212426 : Forces 13 101 12 [1,4,0,9,3,11,0,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step378063 : Forces 13 101 14 [1,4,0,9,3,0,11,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378064 : Forces 13 101 14 [1,4,13,9,3,0,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step378065 : Forces 13 101 14 [1,4,0,9,3,13,11,7,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step378066 : Forces 13 101 14 [1,4,0,9,3,0,11,7,13,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step305060 : Forces 13 101 13 [1,4,0,9,3,0,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step378063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378064⟩, True.intro⟩, True.intro⟩, step378065⟩, True.intro⟩, True.intro⟩, step378066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212427 : Forces 13 101 12 [1,4,0,9,3,0,11,7,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step305060
  decide +kernel

theorem step212428 : Forces 13 101 12 [1,4,0,9,3,0,0,7,11,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x1544831431882c518828c2),(1,p 0x79a318a)] ?_
  decide +kernel

theorem step135754 : Forces 13 101 11 [1,4,0,9,3,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step212424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212425⟩, True.intro⟩, True.intro⟩, step212426⟩, step212427⟩, True.intro⟩, step212428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75803 : Forces 13 101 10 [1,4,0,9,3,0,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step135754
  decide +kernel

theorem step212429 : Forces 13 101 12 [1,4,0,0,3,9,0,7,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212430 : Forces 13 101 12 [1,4,11,0,3,9,0,7,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step212431 : Forces 13 101 12 [1,4,0,11,3,9,0,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step378067 : Forces 13 101 14 [1,4,0,0,3,9,11,7,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step378068 : Forces 13 101 14 [1,4,13,0,3,9,11,7,0,6,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step378069 : Forces 13 101 14 [1,4,0,13,3,9,11,7,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step378070 : Forces 13 101 14 [1,4,0,0,3,9,11,7,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step305061 : Forces 13 101 13 [1,4,0,0,3,9,11,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step378067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378068⟩, step378069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212432 : Forces 13 101 12 [1,4,0,0,3,9,11,7,0,6,8,2] [] Required := by
  refine advance 4 6 ?_ step305061
  decide +kernel

theorem step378071 : Forces 13 101 14 [1,4,0,0,3,9,0,7,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378072 : Forces 13 101 14 [1,4,13,0,3,9,0,7,11,6,8,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step378073 : Forces 13 101 14 [1,4,0,13,3,9,0,7,11,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step378074 : Forces 13 101 14 [1,4,0,0,3,9,13,7,11,6,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step305062 : Forces 13 101 13 [1,4,0,0,3,9,0,7,11,6,8,2] [] Required := by
  refine splitGap ?_ step378071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378072⟩, step378073⟩, True.intro⟩, True.intro⟩, step378074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212433 : Forces 13 101 12 [1,4,0,0,3,9,0,7,11,6,8,2] [] Required := by
  refine advance 4 6 ?_ step305062
  decide +kernel

theorem step135755 : Forces 13 101 11 [1,4,0,0,3,9,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step212429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212430⟩, step212431⟩, True.intro⟩, True.intro⟩, step212432⟩, True.intro⟩, step212433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75804 : Forces 13 101 10 [1,4,0,0,3,9,0,7,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step135755
  decide +kernel

theorem step75805 : Forces 13 101 10 [1,4,0,0,3,0,9,7,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step75806 : Forces 13 101 10 [1,4,0,0,3,0,0,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step35656 : Forces 13 101 9 [1,4,0,0,3,0,0,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step75801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75802⟩, step75803⟩, True.intro⟩, step75804⟩, step75805⟩, True.intro⟩, step75806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15877 : Forces 13 101 8 [1,4,0,0,3,0,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step35650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35651⟩, step35652⟩, True.intro⟩, step35653⟩, step35654⟩, True.intro⟩, step35655⟩, True.intro⟩, step35656⟩, True.intro⟩
  decide +kernel

theorem step35657 : Forces 13 101 9 [1,4,0,0,3,0,0,0,7,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step35658 : Forces 13 101 9 [1,4,8,0,3,0,0,0,7,6,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step35659 : Forces 13 101 9 [1,4,0,8,3,0,0,0,7,6,0,2] [] Required := by
  refine priced 10000 [(864,p 0x64c5a862d265544831439882c518828c2),(247,p 0x64c5a862d25533c731439882c518828c2),(124,p 0x192d6a2279a318a),(617,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step75807 : Forces 13 101 10 [1,4,0,0,3,8,0,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step75808 : Forces 13 101 10 [1,4,9,0,3,8,0,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step75809 : Forces 13 101 10 [1,4,0,9,3,8,0,0,7,6,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316932a92730939439c834618830c2),(454,p 0x3262d431692a990730739439c834518828c2),(1818,p 0x316b2239ce)] ?_
  decide +kernel

theorem step135756 : Forces 13 101 11 [1,4,0,0,3,8,9,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step135757 : Forces 13 101 11 [1,4,10,0,3,8,9,0,7,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b499290714830a41478e41862083102),(3,p 0xc98b5094202908)] ?_
  decide +kernel

theorem step135758 : Forces 13 101 11 [1,4,0,10,3,8,9,0,7,6,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step135759 : Forces 13 101 11 [1,4,0,0,3,8,9,10,7,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step135760 : Forces 13 101 11 [1,4,0,0,3,8,9,0,7,6,10,2] [] Required := by
  refine priced 10000 [(2000,p 0x990838d1c318818c2),(1333,p 0x12840b1c318818c2),(667,p 0x94202908)] ?_
  decide +kernel

theorem step75810 : Forces 13 101 10 [1,4,0,0,3,8,9,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step135756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135757⟩, step135758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135759⟩, True.intro⟩, True.intro⟩, step135760⟩, True.intro⟩
  decide +kernel

theorem step75811 : Forces 13 101 10 [1,4,0,0,3,8,0,9,7,6,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step75812 : Forces 13 101 10 [1,4,0,0,3,8,0,0,7,6,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step35660 : Forces 13 101 9 [1,4,0,0,3,8,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step75807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75808⟩, step75809⟩, True.intro⟩, True.intro⟩, step75810⟩, step75811⟩, True.intro⟩, True.intro⟩, step75812⟩, True.intro⟩
  decide +kernel

theorem step75813 : Forces 13 101 10 [1,4,0,0,3,0,8,0,7,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75814 : Forces 13 101 10 [1,4,9,0,3,0,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step135761 : Forces 13 101 11 [1,4,0,9,3,0,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135762 : Forces 13 101 11 [1,4,10,9,3,0,8,0,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135763 : Forces 13 101 11 [1,4,0,9,3,10,8,0,7,6,0,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step135764 : Forces 13 101 11 [1,4,0,9,3,0,8,10,7,6,0,2] [] Required := by
  refine priced 10002 [(75,p 0xc98b50c5a462d04c8314398834518828c2),(373,p 0xc98b50c5a462d04c831439882c518828c2),(74,p 0xc98b50c5a462d044831439882c518828c2),(299,p 0xc98b50c5a462d044831431882c518828c2),(75,p 0x64c5a862d244831431882c518818c2),(149,p 0x3262d43c731431881c318818c2),(373,p 0x19316a1e398a1c318818c2),(149,p 0x19316a1e318a1c318818c2),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step135765 : Forces 13 101 11 [1,4,0,9,3,0,8,0,7,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step75815 : Forces 13 101 10 [1,4,0,9,3,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step135761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135762⟩, True.intro⟩, True.intro⟩, step135763⟩, True.intro⟩, step135764⟩, True.intro⟩, True.intro⟩, step135765⟩, True.intro⟩
  decide +kernel

theorem step135766 : Forces 13 101 11 [1,4,0,0,3,9,8,0,7,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step212434 : Forces 13 101 12 [1,4,10,0,3,9,8,0,7,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step212435 : Forces 13 101 12 [1,4,10,11,3,9,8,0,7,6,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212436 : Forces 13 101 12 [1,4,10,0,3,9,8,11,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step212437 : Forces 13 101 12 [1,4,10,0,3,9,8,0,7,6,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step135767 : Forces 13 101 11 [1,4,10,0,3,9,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step212434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212436⟩, True.intro⟩, True.intro⟩, step212437⟩, True.intro⟩
  decide +kernel

theorem step135768 : Forces 13 101 11 [1,4,0,10,3,9,8,0,7,6,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step135769 : Forces 13 101 11 [1,4,0,0,3,9,8,10,7,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step135770 : Forces 13 101 11 [1,4,0,0,3,9,8,0,7,6,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step75816 : Forces 13 101 10 [1,4,0,0,3,9,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step135766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135767⟩, step135768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135769⟩, True.intro⟩, True.intro⟩, step135770⟩, True.intro⟩
  decide +kernel

theorem step75817 : Forces 13 101 10 [1,4,0,0,3,0,8,9,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step135771 : Forces 13 101 11 [1,4,0,0,3,0,8,0,7,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135772 : Forces 13 101 11 [1,4,10,0,3,0,8,0,7,6,9,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step135773 : Forces 13 101 11 [1,4,0,10,3,0,8,0,7,6,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step135774 : Forces 13 101 11 [1,4,0,0,3,10,8,0,7,6,9,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step135775 : Forces 13 101 11 [1,4,0,0,3,0,8,10,7,6,9,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step75818 : Forces 13 101 10 [1,4,0,0,3,0,8,0,7,6,9,2] [] Required := by
  refine splitGap ?_ step135771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135772⟩, step135773⟩, True.intro⟩, step135774⟩, True.intro⟩, step135775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35661 : Forces 13 101 9 [1,4,0,0,3,0,8,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step75813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75814⟩, step75815⟩, True.intro⟩, step75816⟩, True.intro⟩, step75817⟩, True.intro⟩, True.intro⟩, step75818⟩, True.intro⟩
  decide +kernel

theorem step35662 : Forces 13 101 9 [1,4,0,0,3,0,0,8,7,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step75819 : Forces 13 101 10 [1,4,0,0,3,0,0,0,7,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step75820 : Forces 13 101 10 [1,4,9,0,3,0,0,0,7,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step75821 : Forces 13 101 10 [1,4,0,9,3,0,0,0,7,6,8,2] [] Required := by
  refine priced 9999 [(444,p 0x65544831439882c518828c2),(667,p 0x5d344731439882c518828c2),(889,p 0x2279a318a)] ?_
  decide +kernel

theorem step75822 : Forces 13 101 10 [1,4,0,0,3,9,0,0,7,6,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] ?_
  decide +kernel

theorem step212438 : Forces 13 101 12 [1,4,0,0,3,0,9,0,7,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212439 : Forces 13 101 12 [1,4,11,0,3,0,9,0,7,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step212440 : Forces 13 101 12 [1,4,0,11,3,0,9,0,7,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step212441 : Forces 13 101 12 [1,4,0,0,3,11,9,0,7,6,8,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step212442 : Forces 13 101 12 [1,4,0,0,3,0,9,11,7,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135776 : Forces 13 101 11 [1,4,0,0,3,0,9,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step212438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212439⟩, step212440⟩, True.intro⟩, step212441⟩, True.intro⟩, step212442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75823 : Forces 13 101 10 [1,4,0,0,3,0,9,0,7,6,8,2] [] Required := by
  refine advance 10 12 ?_ step135776
  decide +kernel

theorem step75824 : Forces 13 101 10 [1,4,0,0,3,0,0,9,7,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step35663 : Forces 13 101 9 [1,4,0,0,3,0,0,0,7,6,8,2] [] Required := by
  refine splitGap ?_ step75819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75820⟩, step75821⟩, True.intro⟩, step75822⟩, step75823⟩, step75824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15878 : Forces 13 101 8 [1,4,0,0,3,0,0,0,7,6,0,2] [] Required := by
  refine splitGap ?_ step35657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35658⟩, step35659⟩, True.intro⟩, step35660⟩, step35661⟩, step35662⟩, True.intro⟩, True.intro⟩, step35663⟩, True.intro⟩
  decide +kernel

end Pure13L101
