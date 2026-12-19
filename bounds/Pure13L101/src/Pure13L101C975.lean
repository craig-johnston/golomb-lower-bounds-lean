import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33522 : Forces 13 101 9 [1,3,0,0,7,0,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72120 : Forces 13 101 10 [1,3,8,0,7,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step72121 : Forces 13 101 10 [1,3,8,9,7,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step130733 : Forces 13 101 11 [1,3,8,0,7,9,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130734 : Forces 13 101 11 [1,3,8,10,7,9,6,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step130735 : Forces 13 101 11 [1,3,8,0,7,9,6,10,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130736 : Forces 13 101 11 [1,3,8,0,7,9,6,0,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130737 : Forces 13 101 11 [1,3,8,0,7,9,6,0,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72122 : Forces 13 101 10 [1,3,8,0,7,9,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130735⟩, step130736⟩, True.intro⟩, step130737⟩, True.intro⟩
  decide +kernel

theorem step130738 : Forces 13 101 11 [1,3,8,0,7,0,6,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130739 : Forces 13 101 11 [1,3,8,10,7,0,6,9,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step373884 : Forces 13 101 14 [1,3,8,0,7,10,6,9,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373885 : Forces 13 101 14 [1,3,8,13,7,10,6,9,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step416464 : Forces 13 101 15 [1,3,8,0,7,10,6,9,13,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step416465 : Forces 13 101 15 [1,3,8,14,7,10,6,9,13,5,0,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step416466 : Forces 13 101 15 [1,3,8,0,7,10,6,9,13,5,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step373886 : Forces 13 101 14 [1,3,8,0,7,10,6,9,13,5,0,2] [] Required := by
  refine splitGap ?_ step416464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416466⟩, True.intro⟩
  decide +kernel

theorem step373887 : Forces 13 101 14 [1,3,8,0,7,10,6,9,0,5,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step296625 : Forces 13 101 13 [1,3,8,0,7,10,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step373884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373886⟩, True.intro⟩, step373887⟩, True.intro⟩
  decide +kernel

theorem step205662 : Forces 13 101 12 [1,3,8,0,7,10,6,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296625
  decide +kernel

theorem step130740 : Forces 13 101 11 [1,3,8,0,7,10,6,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205662
  decide +kernel

theorem step130741 : Forces 13 101 11 [1,3,8,0,7,0,6,9,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130742 : Forces 13 101 11 [1,3,8,0,7,0,6,9,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72123 : Forces 13 101 10 [1,3,8,0,7,0,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130739⟩, True.intro⟩, step130740⟩, True.intro⟩, True.intro⟩, step130741⟩, True.intro⟩, step130742⟩, True.intro⟩
  decide +kernel

theorem step130743 : Forces 13 101 11 [1,3,8,0,7,0,6,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step130744 : Forces 13 101 11 [1,3,8,10,7,0,6,0,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step373888 : Forces 13 101 14 [1,3,8,0,7,10,6,0,9,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373889 : Forces 13 101 14 [1,3,8,13,7,10,6,0,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step437389 : Forces 13 101 16 [1,3,8,0,7,10,6,13,9,5,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step437390 : Forces 13 101 16 [1,3,8,15,7,10,6,13,9,5,0,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step437391 : Forces 13 101 16 [1,3,8,0,7,10,6,13,9,5,15,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step416467 : Forces 13 101 15 [1,3,8,0,7,10,6,13,9,5,0,2] [] Required := by
  refine splitGap ?_ step437389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437391⟩, True.intro⟩
  decide +kernel

theorem step373890 : Forces 13 101 14 [1,3,8,0,7,10,6,13,9,5,0,2] [] Required := by
  refine advance 8 10 ?_ step416467
  decide +kernel

theorem step373891 : Forces 13 101 14 [1,3,8,0,7,10,6,0,9,5,13,2] [] Required := by
  refine priced 8 [(1,p 0x44841c58841842082102),(3,p 0x44841c2108)] ?_
  decide +kernel

theorem step296626 : Forces 13 101 13 [1,3,8,0,7,10,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step373888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373890⟩, True.intro⟩, True.intro⟩, step373891⟩, True.intro⟩
  decide +kernel

theorem step205663 : Forces 13 101 12 [1,3,8,0,7,10,6,0,9,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296626
  decide +kernel

theorem step130745 : Forces 13 101 11 [1,3,8,0,7,10,6,0,9,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205663
  decide +kernel

theorem step130746 : Forces 13 101 11 [1,3,8,0,7,0,6,10,9,5,0,2] [] Required := by
  refine priced 20 [(2,p 0xc98b50c5a462d04c831468a41852082902),(1,p 0x3262d43c73142908)] ?_
  decide +kernel

theorem step130747 : Forces 13 101 11 [1,3,8,0,7,0,6,0,9,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72124 : Forces 13 101 10 [1,3,8,0,7,0,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130744⟩, True.intro⟩, step130745⟩, True.intro⟩, step130746⟩, True.intro⟩, True.intro⟩, step130747⟩, True.intro⟩
  decide +kernel

theorem step72125 : Forces 13 101 10 [1,3,8,0,7,0,6,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33523 : Forces 13 101 9 [1,3,8,0,7,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72121⟩, True.intro⟩, step72122⟩, True.intro⟩, step72123⟩, step72124⟩, True.intro⟩, step72125⟩, True.intro⟩
  decide +kernel

theorem step72126 : Forces 13 101 10 [1,3,0,8,7,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step72127 : Forces 13 101 10 [1,3,9,8,7,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step72128 : Forces 13 101 10 [1,3,0,8,7,9,6,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step72129 : Forces 13 101 10 [1,3,0,8,7,0,6,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step130748 : Forces 13 101 11 [1,3,0,8,7,0,6,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130749 : Forces 13 101 11 [1,3,10,8,7,0,6,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205664 : Forces 13 101 12 [1,3,0,8,7,10,6,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205665 : Forces 13 101 12 [1,3,11,8,7,10,6,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205666 : Forces 13 101 12 [1,3,0,8,7,10,6,11,9,5,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step205667 : Forces 13 101 12 [1,3,0,8,7,10,6,0,9,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130750 : Forces 13 101 11 [1,3,0,8,7,10,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205666⟩, True.intro⟩, True.intro⟩, step205667⟩, True.intro⟩
  decide +kernel

theorem step130751 : Forces 13 101 11 [1,3,0,8,7,0,6,10,9,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step130752 : Forces 13 101 11 [1,3,0,8,7,0,6,0,9,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72130 : Forces 13 101 10 [1,3,0,8,7,0,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130749⟩, True.intro⟩, True.intro⟩, step130750⟩, True.intro⟩, step130751⟩, True.intro⟩, True.intro⟩, step130752⟩, True.intro⟩
  decide +kernel

theorem step130753 : Forces 13 101 11 [1,3,0,8,7,0,6,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130754 : Forces 13 101 11 [1,3,10,8,7,0,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130755 : Forces 13 101 11 [1,3,0,8,7,10,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130756 : Forces 13 101 11 [1,3,0,8,7,0,6,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step130757 : Forces 13 101 11 [1,3,0,8,7,0,6,0,10,5,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step72131 : Forces 13 101 10 [1,3,0,8,7,0,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130754⟩, True.intro⟩, True.intro⟩, step130755⟩, True.intro⟩, step130756⟩, step130757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33524 : Forces 13 101 9 [1,3,0,8,7,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72127⟩, True.intro⟩, True.intro⟩, step72128⟩, True.intro⟩, step72129⟩, step72130⟩, True.intro⟩, step72131⟩, True.intro⟩
  decide +kernel

theorem step72132 : Forces 13 101 10 [1,3,0,0,7,8,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step130758 : Forces 13 101 11 [1,3,9,0,7,8,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130759 : Forces 13 101 11 [1,3,9,10,7,8,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step130760 : Forces 13 101 11 [1,3,9,0,7,8,6,10,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x19316a326250312714930a49488e41872083902),(1618,p 0xc98b5152528162106),(147,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step130761 : Forces 13 101 11 [1,3,9,0,7,8,6,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130762 : Forces 13 101 11 [1,3,9,0,7,8,6,0,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72133 : Forces 13 101 10 [1,3,9,0,7,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130760⟩, step130761⟩, True.intro⟩, step130762⟩, True.intro⟩
  decide +kernel

theorem step130763 : Forces 13 101 11 [1,3,0,9,7,8,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130764 : Forces 13 101 11 [1,3,10,9,7,8,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step130765 : Forces 13 101 11 [1,3,0,9,7,8,6,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130766 : Forces 13 101 11 [1,3,0,9,7,8,6,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130767 : Forces 13 101 11 [1,3,0,9,7,8,6,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72134 : Forces 13 101 10 [1,3,0,9,7,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130765⟩, step130766⟩, True.intro⟩, step130767⟩, True.intro⟩
  decide +kernel

theorem step72135 : Forces 13 101 10 [1,3,0,0,7,8,6,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72136 : Forces 13 101 10 [1,3,0,0,7,8,6,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step72137 : Forces 13 101 10 [1,3,0,0,7,8,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33525 : Forces 13 101 9 [1,3,0,0,7,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72133⟩, step72134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72135⟩, step72136⟩, True.intro⟩, step72137⟩, True.intro⟩
  decide +kernel

theorem step72138 : Forces 13 101 10 [1,3,0,0,7,0,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step130768 : Forces 13 101 11 [1,3,9,0,7,0,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130769 : Forces 13 101 11 [1,3,9,10,7,0,6,8,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step205668 : Forces 13 101 12 [1,3,9,0,7,10,6,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205669 : Forces 13 101 12 [1,3,9,11,7,10,6,8,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step205670 : Forces 13 101 12 [1,3,9,0,7,10,6,8,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205671 : Forces 13 101 12 [1,3,9,0,7,10,6,8,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130770 : Forces 13 101 11 [1,3,9,0,7,10,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205670⟩, True.intro⟩, step205671⟩, True.intro⟩
  decide +kernel

theorem step130771 : Forces 13 101 11 [1,3,9,0,7,0,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step130772 : Forces 13 101 11 [1,3,9,0,7,0,6,8,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72139 : Forces 13 101 10 [1,3,9,0,7,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130769⟩, True.intro⟩, step130770⟩, True.intro⟩, True.intro⟩, step130771⟩, True.intro⟩, step130772⟩, True.intro⟩
  decide +kernel

theorem step130773 : Forces 13 101 11 [1,3,0,9,7,0,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130774 : Forces 13 101 11 [1,3,10,9,7,0,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step130775 : Forces 13 101 11 [1,3,0,9,7,10,6,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130776 : Forces 13 101 11 [1,3,0,9,7,0,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step205672 : Forces 13 101 12 [1,3,0,9,7,0,6,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205673 : Forces 13 101 12 [1,3,11,9,7,0,6,8,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205674 : Forces 13 101 12 [1,3,0,9,7,11,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step205675 : Forces 13 101 12 [1,3,0,9,7,0,6,8,11,5,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130777 : Forces 13 101 11 [1,3,0,9,7,0,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step205672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205673⟩, True.intro⟩, True.intro⟩, step205674⟩, True.intro⟩, True.intro⟩, step205675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72140 : Forces 13 101 10 [1,3,0,9,7,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130774⟩, True.intro⟩, True.intro⟩, step130775⟩, True.intro⟩, True.intro⟩, step130776⟩, True.intro⟩, step130777⟩, True.intro⟩
  decide +kernel

theorem step130778 : Forces 13 101 11 [1,3,0,0,7,9,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130779 : Forces 13 101 11 [1,3,10,0,7,9,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205676 : Forces 13 101 12 [1,3,0,10,7,9,6,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205677 : Forces 13 101 12 [1,3,11,10,7,9,6,8,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205678 : Forces 13 101 12 [1,3,0,10,7,9,6,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205679 : Forces 13 101 12 [1,3,0,10,7,9,6,8,0,5,11,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step130780 : Forces 13 101 11 [1,3,0,10,7,9,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205678⟩, True.intro⟩, step205679⟩, True.intro⟩
  decide +kernel

theorem step130781 : Forces 13 101 11 [1,3,0,0,7,9,6,8,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130782 : Forces 13 101 11 [1,3,0,0,7,9,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72141 : Forces 13 101 10 [1,3,0,0,7,9,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130779⟩, step130780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130781⟩, True.intro⟩, step130782⟩, True.intro⟩
  decide +kernel

theorem step72142 : Forces 13 101 10 [1,3,0,0,7,0,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72143 : Forces 13 101 10 [1,3,0,0,7,0,6,8,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33526 : Forces 13 101 9 [1,3,0,0,7,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step72138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72139⟩, step72140⟩, True.intro⟩, step72141⟩, True.intro⟩, True.intro⟩, step72142⟩, True.intro⟩, step72143⟩, True.intro⟩
  decide +kernel

theorem step72144 : Forces 13 101 10 [1,3,0,0,7,0,6,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72145 : Forces 13 101 10 [1,3,9,0,7,0,6,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step130783 : Forces 13 101 11 [1,3,0,9,7,0,6,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130784 : Forces 13 101 11 [1,3,10,9,7,0,6,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step130785 : Forces 13 101 11 [1,3,0,9,7,10,6,0,8,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130786 : Forces 13 101 11 [1,3,0,9,7,0,6,10,8,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step205680 : Forces 13 101 12 [1,3,0,9,7,0,6,0,8,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205681 : Forces 13 101 12 [1,3,11,9,7,0,6,0,8,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205682 : Forces 13 101 12 [1,3,0,9,7,11,6,0,8,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step205683 : Forces 13 101 12 [1,3,0,9,7,0,6,11,8,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step130787 : Forces 13 101 11 [1,3,0,9,7,0,6,0,8,5,10,2] [] Required := by
  refine splitGap ?_ step205680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205681⟩, True.intro⟩, True.intro⟩, step205682⟩, True.intro⟩, step205683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72146 : Forces 13 101 10 [1,3,0,9,7,0,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130784⟩, True.intro⟩, True.intro⟩, step130785⟩, True.intro⟩, step130786⟩, True.intro⟩, True.intro⟩, step130787⟩, True.intro⟩
  decide +kernel

theorem step130788 : Forces 13 101 11 [1,3,0,0,7,9,6,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130789 : Forces 13 101 11 [1,3,10,0,7,9,6,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step205684 : Forces 13 101 12 [1,3,0,10,7,9,6,0,8,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205685 : Forces 13 101 12 [1,3,11,10,7,9,6,0,8,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step205686 : Forces 13 101 12 [1,3,0,10,7,9,6,11,8,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step205687 : Forces 13 101 12 [1,3,0,10,7,9,6,0,8,5,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step130790 : Forces 13 101 11 [1,3,0,10,7,9,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step205684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205686⟩, True.intro⟩, True.intro⟩, step205687⟩, True.intro⟩
  decide +kernel

theorem step130791 : Forces 13 101 11 [1,3,0,0,7,9,6,10,8,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130792 : Forces 13 101 11 [1,3,0,0,7,9,6,0,8,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72147 : Forces 13 101 10 [1,3,0,0,7,9,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130789⟩, step130790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130791⟩, True.intro⟩, True.intro⟩, step130792⟩, True.intro⟩
  decide +kernel

theorem step72148 : Forces 13 101 10 [1,3,0,0,7,0,6,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130793 : Forces 13 101 11 [1,3,0,0,7,0,6,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step130794 : Forces 13 101 11 [1,3,10,0,7,0,6,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296627 : Forces 13 101 13 [1,3,0,10,7,0,6,0,8,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296628 : Forces 13 101 13 [1,3,12,10,7,0,6,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step437392 : Forces 13 101 16 [1,3,0,10,7,12,6,0,8,5,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437393 : Forces 13 101 16 [1,3,15,10,7,12,6,0,8,5,9,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437394 : Forces 13 101 16 [1,3,0,10,7,12,6,15,8,5,9,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step416468 : Forces 13 101 15 [1,3,0,10,7,12,6,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step437392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373892 : Forces 13 101 14 [1,3,0,10,7,12,6,0,8,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416468
  decide +kernel

theorem step296629 : Forces 13 101 13 [1,3,0,10,7,12,6,0,8,5,9,2] [] Required := by
  refine advance 8 10 ?_ step373892
  decide +kernel

theorem step296630 : Forces 13 101 13 [1,3,0,10,7,0,6,12,8,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step205688 : Forces 13 101 12 [1,3,0,10,7,0,6,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step296627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296628⟩, True.intro⟩, True.intro⟩, step296629⟩, True.intro⟩, step296630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130795 : Forces 13 101 11 [1,3,0,10,7,0,6,0,8,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205688
  decide +kernel

theorem step130796 : Forces 13 101 11 [1,3,0,0,7,10,6,0,8,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130797 : Forces 13 101 11 [1,3,0,0,7,0,6,10,8,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step72149 : Forces 13 101 10 [1,3,0,0,7,0,6,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step130793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130794⟩, step130795⟩, True.intro⟩, step130796⟩, True.intro⟩, step130797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33527 : Forces 13 101 9 [1,3,0,0,7,0,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step72144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72145⟩, step72146⟩, True.intro⟩, step72147⟩, True.intro⟩, step72148⟩, True.intro⟩, True.intro⟩, step72149⟩, True.intro⟩
  decide +kernel

theorem step72150 : Forces 13 101 10 [1,3,0,0,7,0,6,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72151 : Forces 13 101 10 [1,3,9,0,7,0,6,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step205689 : Forces 13 101 12 [1,3,0,9,7,0,6,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205690 : Forces 13 101 12 [1,3,11,9,7,0,6,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296631 : Forces 13 101 13 [1,3,0,9,7,11,6,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296632 : Forces 13 101 13 [1,3,12,9,7,11,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296633 : Forces 13 101 13 [1,3,0,9,7,11,6,12,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296634 : Forces 13 101 13 [1,3,0,9,7,11,6,0,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205691 : Forces 13 101 12 [1,3,0,9,7,11,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step296631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296633⟩, step296634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296635 : Forces 13 101 13 [1,3,0,9,7,0,6,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296636 : Forces 13 101 13 [1,3,12,9,7,0,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416469 : Forces 13 101 15 [1,3,0,9,7,12,6,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416470 : Forces 13 101 15 [1,3,14,9,7,12,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416471 : Forces 13 101 15 [1,3,0,9,7,12,6,11,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step373893 : Forces 13 101 14 [1,3,0,9,7,12,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step416469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296637 : Forces 13 101 13 [1,3,0,9,7,12,6,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373893
  decide +kernel

theorem step296638 : Forces 13 101 13 [1,3,0,9,7,0,6,11,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205692 : Forces 13 101 12 [1,3,0,9,7,0,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step296635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296636⟩, True.intro⟩, True.intro⟩, step296637⟩, True.intro⟩, True.intro⟩, step296638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205693 : Forces 13 101 12 [1,3,0,9,7,0,6,0,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130798 : Forces 13 101 11 [1,3,0,9,7,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step205689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205690⟩, True.intro⟩, True.intro⟩, step205691⟩, True.intro⟩, step205692⟩, step205693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72152 : Forces 13 101 10 [1,3,0,9,7,0,6,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130798
  decide +kernel

theorem step72153 : Forces 13 101 10 [1,3,0,0,7,9,6,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step72154 : Forces 13 101 10 [1,3,0,0,7,0,6,9,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step205694 : Forces 13 101 12 [1,3,0,0,7,0,6,0,9,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step205695 : Forces 13 101 12 [1,3,11,0,7,0,6,0,9,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296639 : Forces 13 101 13 [1,3,0,11,7,0,6,0,9,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296640 : Forces 13 101 13 [1,3,12,11,7,0,6,0,9,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296641 : Forces 13 101 13 [1,3,0,11,7,12,6,0,9,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296642 : Forces 13 101 13 [1,3,0,11,7,0,6,12,9,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step205696 : Forces 13 101 12 [1,3,0,11,7,0,6,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step296639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296640⟩, True.intro⟩, True.intro⟩, step296641⟩, True.intro⟩, step296642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205697 : Forces 13 101 12 [1,3,0,0,7,11,6,0,9,5,8,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step205698 : Forces 13 101 12 [1,3,0,0,7,0,6,11,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step130799 : Forces 13 101 11 [1,3,0,0,7,0,6,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step205694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205695⟩, step205696⟩, True.intro⟩, step205697⟩, True.intro⟩, step205698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72155 : Forces 13 101 10 [1,3,0,0,7,0,6,0,9,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130799
  decide +kernel

theorem step33528 : Forces 13 101 9 [1,3,0,0,7,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step72150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72151⟩, step72152⟩, True.intro⟩, step72153⟩, True.intro⟩, step72154⟩, step72155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14734 : Forces 13 101 8 [1,3,0,0,7,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33523⟩, step33524⟩, True.intro⟩, step33525⟩, True.intro⟩, step33526⟩, step33527⟩, True.intro⟩, step33528⟩, True.intro⟩
  decide +kernel

theorem step33529 : Forces 13 101 9 [1,3,0,0,0,7,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step72156 : Forces 13 101 10 [1,3,8,0,0,7,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step72157 : Forces 13 101 10 [1,3,8,9,0,7,6,0,0,5,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step130800 : Forces 13 101 11 [1,3,8,0,9,7,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step130801 : Forces 13 101 11 [1,3,8,10,9,7,6,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 22 ?_
  decide +kernel

theorem step130802 : Forces 13 101 11 [1,3,8,0,9,7,6,10,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130803 : Forces 13 101 11 [1,3,8,0,9,7,6,0,10,5,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830941478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step130804 : Forces 13 101 11 [1,3,8,0,9,7,6,0,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72158 : Forces 13 101 10 [1,3,8,0,9,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130802⟩, step130803⟩, True.intro⟩, step130804⟩, True.intro⟩
  decide +kernel

theorem step72159 : Forces 13 101 10 [1,3,8,0,0,7,6,9,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step130805 : Forces 13 101 11 [1,3,8,0,0,7,6,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step130806 : Forces 13 101 11 [1,3,8,10,0,7,6,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c3c62902946)] ?_
  decide +kernel

theorem step130807 : Forces 13 101 11 [1,3,8,0,10,7,6,0,9,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b495290714830841478c41852082902),(5,p 0x18b5884202108),(1,p 0x4210)] ?_
  decide +kernel

theorem step130808 : Forces 13 101 11 [1,3,8,0,0,7,6,10,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step130809 : Forces 13 101 11 [1,3,8,0,0,7,6,0,9,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72160 : Forces 13 101 10 [1,3,8,0,0,7,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130806⟩, step130807⟩, True.intro⟩, True.intro⟩, step130808⟩, True.intro⟩, True.intro⟩, step130809⟩, True.intro⟩
  decide +kernel

theorem step72161 : Forces 13 101 10 [1,3,8,0,0,7,6,0,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33530 : Forces 13 101 9 [1,3,8,0,0,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72157⟩, step72158⟩, True.intro⟩, True.intro⟩, step72159⟩, step72160⟩, True.intro⟩, step72161⟩, True.intro⟩
  decide +kernel

theorem step72162 : Forces 13 101 10 [1,3,0,8,0,7,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step72163 : Forces 13 101 10 [1,3,9,8,0,7,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step130810 : Forces 13 101 11 [1,3,0,8,9,7,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130811 : Forces 13 101 11 [1,3,10,8,9,7,6,0,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step130812 : Forces 13 101 11 [1,3,0,8,9,7,6,10,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step205699 : Forces 13 101 12 [1,3,0,8,9,7,6,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205700 : Forces 13 101 12 [1,3,11,8,9,7,6,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205701 : Forces 13 101 12 [1,3,0,8,9,7,6,11,10,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step205702 : Forces 13 101 12 [1,3,0,8,9,7,6,0,10,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130813 : Forces 13 101 11 [1,3,0,8,9,7,6,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205701⟩, True.intro⟩, True.intro⟩, step205702⟩, True.intro⟩
  decide +kernel

theorem step130814 : Forces 13 101 11 [1,3,0,8,9,7,6,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72164 : Forces 13 101 10 [1,3,0,8,9,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130812⟩, step130813⟩, True.intro⟩, step130814⟩, True.intro⟩
  decide +kernel

theorem step130815 : Forces 13 101 11 [1,3,0,8,0,7,6,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130816 : Forces 13 101 11 [1,3,10,8,0,7,6,9,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step205703 : Forces 13 101 12 [1,3,0,8,10,7,6,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205704 : Forces 13 101 12 [1,3,11,8,10,7,6,9,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step205705 : Forces 13 101 12 [1,3,0,8,10,7,6,9,11,5,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step205706 : Forces 13 101 12 [1,3,0,8,10,7,6,9,0,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130817 : Forces 13 101 11 [1,3,0,8,10,7,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205705⟩, True.intro⟩, step205706⟩, True.intro⟩
  decide +kernel

theorem step130818 : Forces 13 101 11 [1,3,0,8,0,7,6,9,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130819 : Forces 13 101 11 [1,3,0,8,0,7,6,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72165 : Forces 13 101 10 [1,3,0,8,0,7,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130816⟩, True.intro⟩, step130817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130818⟩, True.intro⟩, step130819⟩, True.intro⟩
  decide +kernel

theorem step72166 : Forces 13 101 10 [1,3,0,8,0,7,6,0,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130820 : Forces 13 101 11 [1,3,0,8,0,7,6,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step130821 : Forces 13 101 11 [1,3,10,8,0,7,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296643 : Forces 13 101 13 [1,3,0,8,10,7,6,0,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296644 : Forces 13 101 13 [1,3,12,8,10,7,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296645 : Forces 13 101 13 [1,3,0,8,10,7,6,12,0,5,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296646 : Forces 13 101 13 [1,3,0,8,10,7,6,0,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205707 : Forces 13 101 12 [1,3,0,8,10,7,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step296643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296645⟩, step296646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130822 : Forces 13 101 11 [1,3,0,8,10,7,6,0,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205707
  decide +kernel

theorem step130823 : Forces 13 101 11 [1,3,0,8,0,7,6,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step296647 : Forces 13 101 13 [1,3,0,8,0,7,6,0,10,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step296648 : Forces 13 101 13 [1,3,12,8,0,7,6,0,10,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step449733 : Forces 13 101 18 [1,3,0,8,12,7,6,0,10,5,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step449734 : Forces 13 101 18 [1,3,17,8,12,7,6,0,10,5,9,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step449735 : Forces 13 101 18 [1,3,0,8,12,7,6,17,10,5,9,2] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step446184 : Forces 13 101 17 [1,3,0,8,12,7,6,0,10,5,9,2] [] Required := by
  refine splitGap ?_ step449733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437395 : Forces 13 101 16 [1,3,0,8,12,7,6,0,10,5,9,2] [] Required := by
  refine advance 9 12 ?_ step446184
  decide +kernel

theorem step416472 : Forces 13 101 15 [1,3,0,8,12,7,6,0,10,5,9,2] [] Required := by
  refine advance 8 10 ?_ step437395
  decide +kernel

theorem step373894 : Forces 13 101 14 [1,3,0,8,12,7,6,0,10,5,9,2] [] Required := by
  refine advance 9 11 ?_ step416472
  decide +kernel

theorem step296649 : Forces 13 101 13 [1,3,0,8,12,7,6,0,10,5,9,2] [] Required := by
  refine advance 5 7 ?_ step373894
  decide +kernel

theorem step296650 : Forces 13 101 13 [1,3,0,8,0,7,6,12,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205708 : Forces 13 101 12 [1,3,0,8,0,7,6,0,10,5,9,2] [] Required := by
  refine splitGap ?_ step296647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296648⟩, True.intro⟩, step296649⟩, True.intro⟩, True.intro⟩, step296650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130824 : Forces 13 101 11 [1,3,0,8,0,7,6,0,10,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205708
  decide +kernel

theorem step72167 : Forces 13 101 10 [1,3,0,8,0,7,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130821⟩, True.intro⟩, step130822⟩, True.intro⟩, True.intro⟩, step130823⟩, step130824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33531 : Forces 13 101 9 [1,3,0,8,0,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72163⟩, True.intro⟩, step72164⟩, True.intro⟩, True.intro⟩, step72165⟩, step72166⟩, True.intro⟩, step72167⟩, True.intro⟩
  decide +kernel

theorem step72168 : Forces 13 101 10 [1,3,0,0,8,7,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step72169 : Forces 13 101 10 [1,3,9,0,8,7,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step130825 : Forces 13 101 11 [1,3,0,9,8,7,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130826 : Forces 13 101 11 [1,3,10,9,8,7,6,0,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step205709 : Forces 13 101 12 [1,3,0,9,8,7,6,10,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205710 : Forces 13 101 12 [1,3,11,9,8,7,6,10,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step205711 : Forces 13 101 12 [1,3,0,9,8,7,6,10,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205712 : Forces 13 101 12 [1,3,0,9,8,7,6,10,0,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130827 : Forces 13 101 11 [1,3,0,9,8,7,6,10,0,5,0,2] [] Required := by
  refine splitGap ?_ step205709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205711⟩, True.intro⟩, step205712⟩, True.intro⟩
  decide +kernel

theorem step130828 : Forces 13 101 11 [1,3,0,9,8,7,6,0,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130829 : Forces 13 101 11 [1,3,0,9,8,7,6,0,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72170 : Forces 13 101 10 [1,3,0,9,8,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130827⟩, step130828⟩, True.intro⟩, step130829⟩, True.intro⟩
  decide +kernel

theorem step72171 : Forces 13 101 10 [1,3,0,0,8,7,6,9,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step130830 : Forces 13 101 11 [1,3,0,0,8,7,6,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130831 : Forces 13 101 11 [1,3,10,0,8,7,6,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205713 : Forces 13 101 12 [1,3,0,10,8,7,6,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205714 : Forces 13 101 12 [1,3,11,10,8,7,6,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205715 : Forces 13 101 12 [1,3,0,10,8,7,6,11,9,5,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step205716 : Forces 13 101 12 [1,3,0,10,8,7,6,0,9,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130832 : Forces 13 101 11 [1,3,0,10,8,7,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205715⟩, True.intro⟩, True.intro⟩, step205716⟩, True.intro⟩
  decide +kernel

theorem step130833 : Forces 13 101 11 [1,3,0,0,8,7,6,10,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130834 : Forces 13 101 11 [1,3,0,0,8,7,6,0,9,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72172 : Forces 13 101 10 [1,3,0,0,8,7,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130831⟩, step130832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130833⟩, True.intro⟩, True.intro⟩, step130834⟩, True.intro⟩
  decide +kernel

theorem step72173 : Forces 13 101 10 [1,3,0,0,8,7,6,0,0,5,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step33532 : Forces 13 101 9 [1,3,0,0,8,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72169⟩, step72170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72171⟩, step72172⟩, True.intro⟩, step72173⟩, True.intro⟩
  decide +kernel

theorem step72174 : Forces 13 101 10 [1,3,0,0,0,7,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step72175 : Forces 13 101 10 [1,3,9,0,0,7,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step130835 : Forces 13 101 11 [1,3,0,9,0,7,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130836 : Forces 13 101 11 [1,3,10,9,0,7,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205717 : Forces 13 101 12 [1,3,0,9,10,7,6,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205718 : Forces 13 101 12 [1,3,11,9,10,7,6,8,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205719 : Forces 13 101 12 [1,3,0,9,10,7,6,8,11,5,0,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step205720 : Forces 13 101 12 [1,3,0,9,10,7,6,8,0,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130837 : Forces 13 101 11 [1,3,0,9,10,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205719⟩, True.intro⟩, step205720⟩, True.intro⟩
  decide +kernel

theorem step130838 : Forces 13 101 11 [1,3,0,9,0,7,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step205721 : Forces 13 101 12 [1,3,0,9,0,7,6,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step205722 : Forces 13 101 12 [1,3,11,9,0,7,6,8,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step446185 : Forces 13 101 17 [1,3,0,9,11,7,6,8,0,5,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446186 : Forces 13 101 17 [1,3,16,9,11,7,6,8,0,5,10,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step446187 : Forces 13 101 17 [1,3,0,9,11,7,6,8,16,5,10,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step437396 : Forces 13 101 16 [1,3,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step446185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416473 : Forces 13 101 15 [1,3,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 9 11 ?_ step437396
  decide +kernel

theorem step373895 : Forces 13 101 14 [1,3,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 6 8 ?_ step416473
  decide +kernel

theorem step296651 : Forces 13 101 13 [1,3,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 5 7 ?_ step373895
  decide +kernel

theorem step205723 : Forces 13 101 12 [1,3,0,9,11,7,6,8,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296651
  decide +kernel

theorem step205724 : Forces 13 101 12 [1,3,0,9,0,7,6,8,11,5,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step130839 : Forces 13 101 11 [1,3,0,9,0,7,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step205721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205722⟩, True.intro⟩, step205723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72176 : Forces 13 101 10 [1,3,0,9,0,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130836⟩, True.intro⟩, step130837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130838⟩, True.intro⟩, step130839⟩, True.intro⟩
  decide +kernel

theorem step130840 : Forces 13 101 11 [1,3,0,0,9,7,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130841 : Forces 13 101 11 [1,3,10,0,9,7,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205725 : Forces 13 101 12 [1,3,0,10,9,7,6,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205726 : Forces 13 101 12 [1,3,11,10,9,7,6,8,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205727 : Forces 13 101 12 [1,3,0,10,9,7,6,8,11,5,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step205728 : Forces 13 101 12 [1,3,0,10,9,7,6,8,0,5,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step130842 : Forces 13 101 11 [1,3,0,10,9,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205727⟩, True.intro⟩, step205728⟩, True.intro⟩
  decide +kernel

theorem step130843 : Forces 13 101 11 [1,3,0,0,9,7,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step130844 : Forces 13 101 11 [1,3,0,0,9,7,6,8,0,5,10,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step72177 : Forces 13 101 10 [1,3,0,0,9,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130841⟩, step130842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130843⟩, True.intro⟩, step130844⟩, True.intro⟩
  decide +kernel

theorem step72178 : Forces 13 101 10 [1,3,0,0,0,7,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72179 : Forces 13 101 10 [1,3,0,0,0,7,6,8,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33533 : Forces 13 101 9 [1,3,0,0,0,7,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step72174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72175⟩, step72176⟩, step72177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72178⟩, True.intro⟩, step72179⟩, True.intro⟩
  decide +kernel

theorem step33534 : Forces 13 101 9 [1,3,0,0,0,7,6,0,8,5,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step33535 : Forces 13 101 9 [1,3,0,0,0,7,6,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step14735 : Forces 13 101 8 [1,3,0,0,0,7,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33530⟩, step33531⟩, step33532⟩, True.intro⟩, True.intro⟩, step33533⟩, step33534⟩, True.intro⟩, step33535⟩, True.intro⟩
  decide +kernel

end Pure13L101
