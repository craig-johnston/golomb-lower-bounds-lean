import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33508 : Forces 13 101 9 [1,3,7,0,0,0,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a278a41852082902),(1,p 0xc98b5194c941c89e68841842082102),(1,p 0xc98b5134c841c79a2908)] ?_
  decide +kernel

theorem step33509 : Forces 13 101 9 [1,3,7,8,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step72072 : Forces 13 101 10 [1,3,7,0,8,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step72073 : Forces 13 101 10 [1,3,7,9,8,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step296577 : Forces 13 101 13 [1,3,7,0,8,9,6,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296578 : Forces 13 101 13 [1,3,7,12,8,9,6,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step373857 : Forces 13 101 14 [1,3,7,0,8,9,6,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373858 : Forces 13 101 14 [1,3,7,13,8,9,6,12,0,5,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step373859 : Forces 13 101 14 [1,3,7,0,8,9,6,12,13,5,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step373860 : Forces 13 101 14 [1,3,7,0,8,9,6,12,0,5,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step296579 : Forces 13 101 13 [1,3,7,0,8,9,6,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373859⟩, True.intro⟩, step373860⟩, True.intro⟩
  decide +kernel

theorem step296580 : Forces 13 101 13 [1,3,7,0,8,9,6,0,12,5,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step296581 : Forces 13 101 13 [1,3,7,0,8,9,6,0,0,5,12,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step205622 : Forces 13 101 12 [1,3,7,0,8,9,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296579⟩, step296580⟩, True.intro⟩, step296581⟩, True.intro⟩
  decide +kernel

theorem step130686 : Forces 13 101 11 [1,3,7,0,8,9,6,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205622
  decide +kernel

theorem step72074 : Forces 13 101 10 [1,3,7,0,8,9,6,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130686
  decide +kernel

theorem step296582 : Forces 13 101 13 [1,3,7,0,8,0,6,9,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296583 : Forces 13 101 13 [1,3,7,12,8,0,6,9,0,5,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step373861 : Forces 13 101 14 [1,3,7,0,8,12,6,9,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373862 : Forces 13 101 14 [1,3,7,13,8,12,6,9,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step373863 : Forces 13 101 14 [1,3,7,0,8,12,6,9,13,5,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step373864 : Forces 13 101 14 [1,3,7,0,8,12,6,9,0,5,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step296584 : Forces 13 101 13 [1,3,7,0,8,12,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step373861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373863⟩, True.intro⟩, step373864⟩, True.intro⟩
  decide +kernel

theorem step296585 : Forces 13 101 13 [1,3,7,0,8,0,6,9,12,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step373865 : Forces 13 101 14 [1,3,7,0,8,0,6,9,0,5,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step373866 : Forces 13 101 14 [1,3,7,13,8,0,6,9,0,5,12,2] [] Required := by
  refine priced 10 [(1,p 0x324a50252722398a),(1,p 0x2a4a50252722398a)] ?_
  decide +kernel

theorem step373867 : Forces 13 101 14 [1,3,7,0,8,13,6,9,0,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step373868 : Forces 13 101 14 [1,3,7,0,8,0,6,9,13,5,12,2] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902),(3,p 0x318c)] ?_
  decide +kernel

theorem step296586 : Forces 13 101 13 [1,3,7,0,8,0,6,9,0,5,12,2] [] Required := by
  refine splitGap ?_ step373865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373866⟩, True.intro⟩, step373867⟩, True.intro⟩, True.intro⟩, step373868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205623 : Forces 13 101 12 [1,3,7,0,8,0,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step296582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296583⟩, True.intro⟩, step296584⟩, True.intro⟩, True.intro⟩, step296585⟩, True.intro⟩, step296586⟩, True.intro⟩
  decide +kernel

theorem step130687 : Forces 13 101 11 [1,3,7,0,8,0,6,9,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205623
  decide +kernel

theorem step72075 : Forces 13 101 10 [1,3,7,0,8,0,6,9,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130687
  decide +kernel

theorem step296587 : Forces 13 101 13 [1,3,7,0,8,0,6,0,9,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step296588 : Forces 13 101 13 [1,3,7,12,8,0,6,0,9,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b493250722398a),(1,p 0xc98b513250722398a)] ?_
  decide +kernel

theorem step373869 : Forces 13 101 14 [1,3,7,0,8,12,6,0,9,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step373870 : Forces 13 101 14 [1,3,7,13,8,12,6,0,9,5,0,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step373871 : Forces 13 101 14 [1,3,7,0,8,12,6,13,9,5,0,2] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a458a41842082102)] ?_
  decide +kernel

theorem step373872 : Forces 13 101 14 [1,3,7,0,8,12,6,0,9,5,13,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step296589 : Forces 13 101 13 [1,3,7,0,8,12,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step373869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373871⟩, True.intro⟩, True.intro⟩, step373872⟩, True.intro⟩
  decide +kernel

theorem step296590 : Forces 13 101 13 [1,3,7,0,8,0,6,12,9,5,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d244731458a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step296591 : Forces 13 101 13 [1,3,7,0,8,0,6,0,9,5,12,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step205624 : Forces 13 101 12 [1,3,7,0,8,0,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step296587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296588⟩, True.intro⟩, step296589⟩, True.intro⟩, step296590⟩, True.intro⟩, True.intro⟩, step296591⟩, True.intro⟩
  decide +kernel

theorem step130688 : Forces 13 101 11 [1,3,7,0,8,0,6,0,9,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205624
  decide +kernel

theorem step72076 : Forces 13 101 10 [1,3,7,0,8,0,6,0,9,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130688
  decide +kernel

theorem step72077 : Forces 13 101 10 [1,3,7,0,8,0,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33510 : Forces 13 101 9 [1,3,7,0,8,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72073⟩, True.intro⟩, step72074⟩, True.intro⟩, step72075⟩, step72076⟩, True.intro⟩, step72077⟩, True.intro⟩
  decide +kernel

theorem step72078 : Forces 13 101 10 [1,3,7,0,0,8,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step72079 : Forces 13 101 10 [1,3,7,9,0,8,6,0,0,5,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step296592 : Forces 13 101 13 [1,3,7,0,9,8,6,0,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step296593 : Forces 13 101 13 [1,3,7,12,9,8,6,0,0,5,0,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step373873 : Forces 13 101 14 [1,3,7,0,9,8,6,12,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373874 : Forces 13 101 14 [1,3,7,13,9,8,6,12,0,5,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step373875 : Forces 13 101 14 [1,3,7,0,9,8,6,12,13,5,0,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step373876 : Forces 13 101 14 [1,3,7,0,9,8,6,12,0,5,13,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step296594 : Forces 13 101 13 [1,3,7,0,9,8,6,12,0,5,0,2] [] Required := by
  refine splitGap ?_ step373873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373875⟩, True.intro⟩, step373876⟩, True.intro⟩
  decide +kernel

theorem step296595 : Forces 13 101 13 [1,3,7,0,9,8,6,0,12,5,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step296596 : Forces 13 101 13 [1,3,7,0,9,8,6,0,0,5,12,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step205625 : Forces 13 101 12 [1,3,7,0,9,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step296592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296594⟩, step296595⟩, True.intro⟩, step296596⟩, True.intro⟩
  decide +kernel

theorem step130689 : Forces 13 101 11 [1,3,7,0,9,8,6,0,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205625
  decide +kernel

theorem step72080 : Forces 13 101 10 [1,3,7,0,9,8,6,0,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130689
  decide +kernel

theorem step72081 : Forces 13 101 10 [1,3,7,0,0,8,6,9,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281e58841842082102),(1,p 0xc98b51529281a2108),(2,p 0x294a)] ?_
  decide +kernel

theorem step72082 : Forces 13 101 10 [1,3,7,0,0,8,6,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step72083 : Forces 13 101 10 [1,3,7,0,0,8,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33511 : Forces 13 101 9 [1,3,7,0,0,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72079⟩, step72080⟩, True.intro⟩, True.intro⟩, step72081⟩, step72082⟩, True.intro⟩, step72083⟩, True.intro⟩
  decide +kernel

theorem step72084 : Forces 13 101 10 [1,3,7,0,0,0,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step72085 : Forces 13 101 10 [1,3,7,9,0,0,6,8,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step296597 : Forces 13 101 13 [1,3,7,0,9,0,6,8,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step296598 : Forces 13 101 13 [1,3,7,12,9,0,6,8,0,5,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d464a4a0524e4483143188),(937,p 0x3262d454a4a0524e4483143188),(313,p 0x19316a2a5250292722318a)] ?_
  decide +kernel

theorem step373877 : Forces 13 101 14 [1,3,7,0,9,12,6,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373878 : Forces 13 101 14 [1,3,7,13,9,12,6,8,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d46494a04a4e),(1,p 0x3262d45494a04a4e)] ?_
  decide +kernel

theorem step373879 : Forces 13 101 14 [1,3,7,0,9,12,6,8,13,5,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step373880 : Forces 13 101 14 [1,3,7,0,9,12,6,8,0,5,13,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step296599 : Forces 13 101 13 [1,3,7,0,9,12,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step373877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373879⟩, True.intro⟩, step373880⟩, True.intro⟩
  decide +kernel

theorem step296600 : Forces 13 101 13 [1,3,7,0,9,0,6,8,12,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d244831458a41842082102)] ?_
  decide +kernel

theorem step296601 : Forces 13 101 13 [1,3,7,0,9,0,6,8,0,5,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step205626 : Forces 13 101 12 [1,3,7,0,9,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step296597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step296598⟩, True.intro⟩, step296599⟩, True.intro⟩, True.intro⟩, step296600⟩, True.intro⟩, step296601⟩, True.intro⟩
  decide +kernel

theorem step130690 : Forces 13 101 11 [1,3,7,0,9,0,6,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step205626
  decide +kernel

theorem step72086 : Forces 13 101 10 [1,3,7,0,9,0,6,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step130690
  decide +kernel

theorem step72087 : Forces 13 101 10 [1,3,7,0,0,9,6,8,0,5,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51529281e58841842082102),(1,p 0xc98b51529281a2108),(2,p 0x294a)] ?_
  decide +kernel

theorem step72088 : Forces 13 101 10 [1,3,7,0,0,0,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72089 : Forces 13 101 10 [1,3,7,0,0,0,6,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step33512 : Forces 13 101 9 [1,3,7,0,0,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step72084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72085⟩, step72086⟩, step72087⟩, True.intro⟩, True.intro⟩, step72088⟩, True.intro⟩, step72089⟩, True.intro⟩
  decide +kernel

theorem step33513 : Forces 13 101 9 [1,3,7,0,0,0,6,0,8,5,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d254a41c89e68a41852082902),(833,p 0x64c5a862d254941c89e58841842082102),(417,p 0x64c5a862d254941c79e58841842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step33514 : Forces 13 101 9 [1,3,7,0,0,0,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14732 : Forces 13 101 8 [1,3,7,0,0,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33509⟩, step33510⟩, step33511⟩, True.intro⟩, step33512⟩, step33513⟩, True.intro⟩, step33514⟩, True.intro⟩
  decide +kernel

theorem step33515 : Forces 13 101 9 [1,3,0,7,0,0,6,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step33516 : Forces 13 101 9 [1,3,8,7,0,0,6,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step72090 : Forces 13 101 10 [1,3,0,7,8,0,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step72091 : Forces 13 101 10 [1,3,9,7,8,0,6,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step72092 : Forces 13 101 10 [1,3,0,7,8,9,6,0,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step72093 : Forces 13 101 10 [1,3,0,7,8,0,6,9,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step130691 : Forces 13 101 11 [1,3,0,7,8,0,6,0,9,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130692 : Forces 13 101 11 [1,3,10,7,8,0,6,0,9,5,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step205627 : Forces 13 101 12 [1,3,0,7,8,10,6,0,9,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205628 : Forces 13 101 12 [1,3,11,7,8,10,6,0,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step205629 : Forces 13 101 12 [1,3,0,7,8,10,6,11,9,5,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step205630 : Forces 13 101 12 [1,3,0,7,8,10,6,0,9,5,11,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step130693 : Forces 13 101 11 [1,3,0,7,8,10,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step205627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205629⟩, True.intro⟩, True.intro⟩, step205630⟩, True.intro⟩
  decide +kernel

theorem step130694 : Forces 13 101 11 [1,3,0,7,8,0,6,10,9,5,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step130695 : Forces 13 101 11 [1,3,0,7,8,0,6,0,9,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72094 : Forces 13 101 10 [1,3,0,7,8,0,6,0,9,5,0,2] [] Required := by
  refine splitGap ?_ step130691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130692⟩, True.intro⟩, True.intro⟩, step130693⟩, True.intro⟩, step130694⟩, True.intro⟩, True.intro⟩, step130695⟩, True.intro⟩
  decide +kernel

theorem step130696 : Forces 13 101 11 [1,3,0,7,8,0,6,0,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130697 : Forces 13 101 11 [1,3,10,7,8,0,6,0,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130698 : Forces 13 101 11 [1,3,0,7,8,10,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130699 : Forces 13 101 11 [1,3,0,7,8,0,6,10,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step130700 : Forces 13 101 11 [1,3,0,7,8,0,6,0,10,5,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step72095 : Forces 13 101 10 [1,3,0,7,8,0,6,0,0,5,9,2] [] Required := by
  refine splitGap ?_ step130696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130697⟩, True.intro⟩, True.intro⟩, step130698⟩, True.intro⟩, step130699⟩, step130700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33517 : Forces 13 101 9 [1,3,0,7,8,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72091⟩, True.intro⟩, True.intro⟩, step72092⟩, True.intro⟩, step72093⟩, step72094⟩, True.intro⟩, step72095⟩, True.intro⟩
  decide +kernel

theorem step72096 : Forces 13 101 10 [1,3,0,7,0,8,6,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step72097 : Forces 13 101 10 [1,3,9,7,0,8,6,0,0,5,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step130701 : Forces 13 101 11 [1,3,0,7,9,8,6,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step130702 : Forces 13 101 11 [1,3,10,7,9,8,6,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step130703 : Forces 13 101 11 [1,3,0,7,9,8,6,10,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step205631 : Forces 13 101 12 [1,3,0,7,9,8,6,0,10,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205632 : Forces 13 101 12 [1,3,11,7,9,8,6,0,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step205633 : Forces 13 101 12 [1,3,0,7,9,8,6,11,10,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step205634 : Forces 13 101 12 [1,3,0,7,9,8,6,0,10,5,11,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step130704 : Forces 13 101 11 [1,3,0,7,9,8,6,0,10,5,0,2] [] Required := by
  refine splitGap ?_ step205631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205633⟩, True.intro⟩, True.intro⟩, step205634⟩, True.intro⟩
  decide +kernel

theorem step130705 : Forces 13 101 11 [1,3,0,7,9,8,6,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72098 : Forces 13 101 10 [1,3,0,7,9,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step130701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130703⟩, step130704⟩, True.intro⟩, step130705⟩, True.intro⟩
  decide +kernel

theorem step130706 : Forces 13 101 11 [1,3,0,7,0,8,6,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130707 : Forces 13 101 11 [1,3,10,7,0,8,6,9,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step205635 : Forces 13 101 12 [1,3,0,7,10,8,6,9,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205636 : Forces 13 101 12 [1,3,11,7,10,8,6,9,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step205637 : Forces 13 101 12 [1,3,0,7,10,8,6,9,11,5,0,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step205638 : Forces 13 101 12 [1,3,0,7,10,8,6,9,0,5,11,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step130708 : Forces 13 101 11 [1,3,0,7,10,8,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step205635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205637⟩, True.intro⟩, step205638⟩, True.intro⟩
  decide +kernel

theorem step130709 : Forces 13 101 11 [1,3,0,7,0,8,6,9,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130710 : Forces 13 101 11 [1,3,0,7,0,8,6,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step72099 : Forces 13 101 10 [1,3,0,7,0,8,6,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step130706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130707⟩, True.intro⟩, step130708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130709⟩, True.intro⟩, step130710⟩, True.intro⟩
  decide +kernel

theorem step72100 : Forces 13 101 10 [1,3,0,7,0,8,6,0,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step72101 : Forces 13 101 10 [1,3,0,7,0,8,6,0,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33518 : Forces 13 101 9 [1,3,0,7,0,8,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step72096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72097⟩, True.intro⟩, step72098⟩, True.intro⟩, True.intro⟩, step72099⟩, step72100⟩, True.intro⟩, step72101⟩, True.intro⟩
  decide +kernel

theorem step72102 : Forces 13 101 10 [1,3,0,7,0,0,6,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step72103 : Forces 13 101 10 [1,3,9,7,0,0,6,8,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step130711 : Forces 13 101 11 [1,3,0,7,9,0,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130712 : Forces 13 101 11 [1,3,10,7,9,0,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step130713 : Forces 13 101 11 [1,3,0,7,9,10,6,8,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130714 : Forces 13 101 11 [1,3,0,7,9,0,6,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step205639 : Forces 13 101 12 [1,3,0,7,9,0,6,8,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205640 : Forces 13 101 12 [1,3,11,7,9,0,6,8,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205641 : Forces 13 101 12 [1,3,0,7,9,11,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step205642 : Forces 13 101 12 [1,3,0,7,9,0,6,8,11,5,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130715 : Forces 13 101 11 [1,3,0,7,9,0,6,8,0,5,10,2] [] Required := by
  refine splitGap ?_ step205639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205640⟩, True.intro⟩, True.intro⟩, step205641⟩, True.intro⟩, True.intro⟩, step205642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72104 : Forces 13 101 10 [1,3,0,7,9,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130712⟩, True.intro⟩, True.intro⟩, step130713⟩, True.intro⟩, True.intro⟩, step130714⟩, True.intro⟩, step130715⟩, True.intro⟩
  decide +kernel

theorem step130716 : Forces 13 101 11 [1,3,0,7,0,9,6,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130717 : Forces 13 101 11 [1,3,10,7,0,9,6,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205643 : Forces 13 101 12 [1,3,0,7,10,9,6,8,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205644 : Forces 13 101 12 [1,3,11,7,10,9,6,8,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205645 : Forces 13 101 12 [1,3,0,7,10,9,6,8,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step296602 : Forces 13 101 13 [1,3,0,7,10,9,6,8,0,5,11,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step296603 : Forces 13 101 13 [1,3,12,7,10,9,6,8,0,5,11,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step296604 : Forces 13 101 13 [1,3,0,7,10,9,6,8,12,5,11,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205646 : Forces 13 101 12 [1,3,0,7,10,9,6,8,0,5,11,2] [] Required := by
  refine splitGap ?_ step296602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130718 : Forces 13 101 11 [1,3,0,7,10,9,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step205643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205645⟩, True.intro⟩, step205646⟩, True.intro⟩
  decide +kernel

theorem step130719 : Forces 13 101 11 [1,3,0,7,0,9,6,8,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130720 : Forces 13 101 11 [1,3,0,7,0,9,6,8,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72105 : Forces 13 101 10 [1,3,0,7,0,9,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step130716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130717⟩, True.intro⟩, step130718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130719⟩, True.intro⟩, step130720⟩, True.intro⟩
  decide +kernel

theorem step72106 : Forces 13 101 10 [1,3,0,7,0,0,6,8,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72107 : Forces 13 101 10 [1,3,0,7,0,0,6,8,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33519 : Forces 13 101 9 [1,3,0,7,0,0,6,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step72102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72103⟩, True.intro⟩, step72104⟩, step72105⟩, True.intro⟩, True.intro⟩, step72106⟩, True.intro⟩, step72107⟩, True.intro⟩
  decide +kernel

theorem step72108 : Forces 13 101 10 [1,3,0,7,0,0,6,0,8,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72109 : Forces 13 101 10 [1,3,9,7,0,0,6,0,8,5,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step130721 : Forces 13 101 11 [1,3,0,7,9,0,6,0,8,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130722 : Forces 13 101 11 [1,3,10,7,9,0,6,0,8,5,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step130723 : Forces 13 101 11 [1,3,0,7,9,10,6,0,8,5,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step130724 : Forces 13 101 11 [1,3,0,7,9,0,6,10,8,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step205647 : Forces 13 101 12 [1,3,0,7,9,0,6,0,8,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205648 : Forces 13 101 12 [1,3,11,7,9,0,6,0,8,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step205649 : Forces 13 101 12 [1,3,0,7,9,11,6,0,8,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step205650 : Forces 13 101 12 [1,3,0,7,9,0,6,11,8,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step130725 : Forces 13 101 11 [1,3,0,7,9,0,6,0,8,5,10,2] [] Required := by
  refine splitGap ?_ step205647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205648⟩, True.intro⟩, True.intro⟩, step205649⟩, True.intro⟩, step205650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72110 : Forces 13 101 10 [1,3,0,7,9,0,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step130721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130722⟩, True.intro⟩, True.intro⟩, step130723⟩, True.intro⟩, step130724⟩, True.intro⟩, True.intro⟩, step130725⟩, True.intro⟩
  decide +kernel

theorem step72111 : Forces 13 101 10 [1,3,0,7,0,9,6,0,8,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step72112 : Forces 13 101 10 [1,3,0,7,0,0,6,9,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step130726 : Forces 13 101 11 [1,3,0,7,0,0,6,0,8,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step130727 : Forces 13 101 11 [1,3,10,7,0,0,6,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296605 : Forces 13 101 13 [1,3,0,7,10,0,6,0,8,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296606 : Forces 13 101 13 [1,3,12,7,10,0,6,0,8,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296607 : Forces 13 101 13 [1,3,0,7,10,12,6,0,8,5,9,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step296608 : Forces 13 101 13 [1,3,0,7,10,0,6,12,8,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step205651 : Forces 13 101 12 [1,3,0,7,10,0,6,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step296605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296606⟩, True.intro⟩, True.intro⟩, step296607⟩, True.intro⟩, step296608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130728 : Forces 13 101 11 [1,3,0,7,10,0,6,0,8,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205651
  decide +kernel

theorem step130729 : Forces 13 101 11 [1,3,0,7,0,10,6,0,8,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130730 : Forces 13 101 11 [1,3,0,7,0,0,6,10,8,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step72113 : Forces 13 101 10 [1,3,0,7,0,0,6,0,8,5,9,2] [] Required := by
  refine splitGap ?_ step130726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130727⟩, True.intro⟩, step130728⟩, step130729⟩, True.intro⟩, step130730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33520 : Forces 13 101 9 [1,3,0,7,0,0,6,0,8,5,0,2] [] Required := by
  refine splitGap ?_ step72108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72109⟩, True.intro⟩, step72110⟩, step72111⟩, True.intro⟩, step72112⟩, True.intro⟩, True.intro⟩, step72113⟩, True.intro⟩
  decide +kernel

theorem step72114 : Forces 13 101 10 [1,3,0,7,0,0,6,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72115 : Forces 13 101 10 [1,3,9,7,0,0,6,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step205652 : Forces 13 101 12 [1,3,0,7,9,0,6,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205653 : Forces 13 101 12 [1,3,11,7,9,0,6,0,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296609 : Forces 13 101 13 [1,3,0,7,9,11,6,0,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step296610 : Forces 13 101 13 [1,3,12,7,9,11,6,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416457 : Forces 13 101 15 [1,3,0,7,9,11,6,12,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416458 : Forces 13 101 15 [1,3,14,7,9,11,6,12,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416459 : Forces 13 101 15 [1,3,0,7,9,11,6,12,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step373881 : Forces 13 101 14 [1,3,0,7,9,11,6,12,0,5,8,2] [] Required := by
  refine splitGap ?_ step416457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296611 : Forces 13 101 13 [1,3,0,7,9,11,6,12,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373881
  decide +kernel

theorem step296612 : Forces 13 101 13 [1,3,0,7,9,11,6,0,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205654 : Forces 13 101 12 [1,3,0,7,9,11,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step296609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296611⟩, step296612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296613 : Forces 13 101 13 [1,3,0,7,9,0,6,11,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296614 : Forces 13 101 13 [1,3,12,7,9,0,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416460 : Forces 13 101 15 [1,3,0,7,9,12,6,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416461 : Forces 13 101 15 [1,3,14,7,9,12,6,11,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416462 : Forces 13 101 15 [1,3,0,7,9,12,6,11,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step373882 : Forces 13 101 14 [1,3,0,7,9,12,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step416460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296615 : Forces 13 101 13 [1,3,0,7,9,12,6,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373882
  decide +kernel

theorem step296616 : Forces 13 101 13 [1,3,0,7,9,0,6,11,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205655 : Forces 13 101 12 [1,3,0,7,9,0,6,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step296613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296614⟩, True.intro⟩, True.intro⟩, step296615⟩, True.intro⟩, True.intro⟩, step296616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205656 : Forces 13 101 12 [1,3,0,7,9,0,6,0,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130731 : Forces 13 101 11 [1,3,0,7,9,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step205652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205653⟩, True.intro⟩, True.intro⟩, step205654⟩, True.intro⟩, step205655⟩, step205656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72116 : Forces 13 101 10 [1,3,0,7,9,0,6,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130731
  decide +kernel

theorem step72117 : Forces 13 101 10 [1,3,0,7,0,9,6,0,0,5,8,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step72118 : Forces 13 101 10 [1,3,0,7,0,0,6,9,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step205657 : Forces 13 101 12 [1,3,0,7,0,0,6,0,9,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step205658 : Forces 13 101 12 [1,3,11,7,0,0,6,0,9,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296617 : Forces 13 101 13 [1,3,0,7,11,0,6,0,9,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296618 : Forces 13 101 13 [1,3,12,7,11,0,6,0,9,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296619 : Forces 13 101 13 [1,3,0,7,11,12,6,0,9,5,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296620 : Forces 13 101 13 [1,3,0,7,11,0,6,12,9,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step205659 : Forces 13 101 12 [1,3,0,7,11,0,6,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step296617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296618⟩, True.intro⟩, True.intro⟩, step296619⟩, True.intro⟩, step296620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296621 : Forces 13 101 13 [1,3,0,7,0,11,6,0,9,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step296622 : Forces 13 101 13 [1,3,12,7,0,11,6,0,9,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446181 : Forces 13 101 17 [1,3,0,7,12,11,6,0,9,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step446182 : Forces 13 101 17 [1,3,16,7,12,11,6,0,9,5,8,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step446183 : Forces 13 101 17 [1,3,0,7,12,11,6,16,9,5,8,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step437388 : Forces 13 101 16 [1,3,0,7,12,11,6,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step446181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416463 : Forces 13 101 15 [1,3,0,7,12,11,6,0,9,5,8,2] [] Required := by
  refine advance 9 12 ?_ step437388
  decide +kernel

theorem step373883 : Forces 13 101 14 [1,3,0,7,12,11,6,0,9,5,8,2] [] Required := by
  refine advance 8 10 ?_ step416463
  decide +kernel

theorem step296623 : Forces 13 101 13 [1,3,0,7,12,11,6,0,9,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373883
  decide +kernel

theorem step296624 : Forces 13 101 13 [1,3,0,7,0,11,6,12,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step205660 : Forces 13 101 12 [1,3,0,7,0,11,6,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step296621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296622⟩, True.intro⟩, step296623⟩, True.intro⟩, True.intro⟩, step296624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205661 : Forces 13 101 12 [1,3,0,7,0,0,6,11,9,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step130732 : Forces 13 101 11 [1,3,0,7,0,0,6,0,9,5,8,2] [] Required := by
  refine splitGap ?_ step205657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205658⟩, True.intro⟩, step205659⟩, step205660⟩, True.intro⟩, step205661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72119 : Forces 13 101 10 [1,3,0,7,0,0,6,0,9,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130732
  decide +kernel

theorem step33521 : Forces 13 101 9 [1,3,0,7,0,0,6,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step72114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72115⟩, True.intro⟩, step72116⟩, step72117⟩, True.intro⟩, step72118⟩, step72119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14733 : Forces 13 101 8 [1,3,0,7,0,0,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step33515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33516⟩, True.intro⟩, step33517⟩, step33518⟩, True.intro⟩, step33519⟩, step33520⟩, True.intro⟩, step33521⟩, True.intro⟩
  decide +kernel

end Pure13L101
