import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20857 : Forces 13 101 8 [4,1,0,6,0,0,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step20858 : Forces 13 101 8 [4,1,7,6,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step20859 : Forces 13 101 8 [4,1,0,6,7,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(556,p 0xc98b51965544831439882c518828c2),(555,p 0xc98b51955344831439882c518828c2),(556,p 0x64c5a89a279a318a)] ?_
  decide +kernel

theorem step47772 : Forces 13 101 9 [4,1,0,6,0,7,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47773 : Forces 13 101 9 [4,1,8,6,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step47774 : Forces 13 101 9 [4,1,0,6,8,7,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step97775 : Forces 13 101 10 [4,1,0,6,0,7,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step97776 : Forces 13 101 10 [4,1,9,6,0,7,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step97777 : Forces 13 101 10 [4,1,0,6,9,7,8,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step163759 : Forces 13 101 11 [4,1,0,6,0,7,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163760 : Forces 13 101 11 [4,1,10,6,0,7,8,9,0,3,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step163761 : Forces 13 101 11 [4,1,0,6,10,7,8,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step163762 : Forces 13 101 11 [4,1,0,6,0,7,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163763 : Forces 13 101 11 [4,1,0,6,0,7,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97778 : Forces 13 101 10 [4,1,0,6,0,7,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step163759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163760⟩, True.intro⟩, step163761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163762⟩, True.intro⟩, step163763⟩, True.intro⟩
  decide +kernel

theorem step97779 : Forces 13 101 10 [4,1,0,6,0,7,8,0,9,3,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step97780 : Forces 13 101 10 [4,1,0,6,0,7,8,0,0,3,9,2] [] Required := by
  refine priced 6 [(1,p 0xcaa420e21061e394824418820c2)] ?_
  decide +kernel

theorem step47775 : Forces 13 101 9 [4,1,0,6,0,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step97775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97776⟩, True.intro⟩, step97777⟩, True.intro⟩, True.intro⟩, step97778⟩, step97779⟩, True.intro⟩, step97780⟩, True.intro⟩
  decide +kernel

theorem step97781 : Forces 13 101 10 [4,1,0,6,0,7,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97782 : Forces 13 101 10 [4,1,9,6,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97783 : Forces 13 101 10 [4,1,0,6,9,7,0,8,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97784 : Forces 13 101 10 [4,1,0,6,0,7,9,8,0,3,0,2] [] Required := by
  refine priced 10000 [(435,p 0x3262d464c4a0524e292622414834618828c2),(435,p 0xc98b51929281e314824418820c2),(434,p 0xc98b51729281e314824418820c2)] ?_
  decide +kernel

theorem step97785 : Forces 13 101 10 [4,1,0,6,0,7,0,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97786 : Forces 13 101 10 [4,1,0,6,0,7,0,8,0,3,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step47776 : Forces 13 101 9 [4,1,0,6,0,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97782⟩, True.intro⟩, step97783⟩, True.intro⟩, step97784⟩, True.intro⟩, step97785⟩, True.intro⟩, step97786⟩, True.intro⟩
  decide +kernel

theorem step47777 : Forces 13 101 9 [4,1,0,6,0,7,0,0,8,3,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step47778 : Forces 13 101 9 [4,1,0,6,0,7,0,0,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(833,p 0x113c7398314a),(833,p 0x4210)] ?_
  decide +kernel

theorem step20860 : Forces 13 101 8 [4,1,0,6,0,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47773⟩, True.intro⟩, step47774⟩, True.intro⟩, step47775⟩, step47776⟩, step47777⟩, True.intro⟩, step47778⟩, True.intro⟩
  decide +kernel

theorem step47779 : Forces 13 101 9 [4,1,0,6,0,0,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47780 : Forces 13 101 9 [4,1,8,6,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step47781 : Forces 13 101 9 [4,1,0,6,8,0,7,0,0,3,0,2] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8cb2520e44831439882c518828c2),(555,p 0x64c5a8caa4a0e44831439882c518828c2),(278,p 0xc98b51521081e318a),(278,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step97787 : Forces 13 101 10 [4,1,0,6,0,8,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step97788 : Forces 13 101 10 [4,1,9,6,0,8,7,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step97789 : Forces 13 101 10 [4,1,0,6,9,8,7,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step163764 : Forces 13 101 11 [4,1,0,6,0,8,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163765 : Forces 13 101 11 [4,1,10,6,0,8,7,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step163766 : Forces 13 101 11 [4,1,0,6,10,8,7,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step163767 : Forces 13 101 11 [4,1,0,6,0,8,7,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163768 : Forces 13 101 11 [4,1,0,6,0,8,7,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97790 : Forces 13 101 10 [4,1,0,6,0,8,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step163764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163765⟩, True.intro⟩, step163766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163767⟩, True.intro⟩, step163768⟩, True.intro⟩
  decide +kernel

theorem step97791 : Forces 13 101 10 [4,1,0,6,0,8,7,0,9,3,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step163769 : Forces 13 101 11 [4,1,0,6,0,8,7,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step163770 : Forces 13 101 11 [4,1,10,6,0,8,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163771 : Forces 13 101 11 [4,1,0,6,10,8,7,0,0,3,9,2] [] Required := by
  refine priced 2 [(1,p 0x55121070e18c4)] ?_
  decide +kernel

theorem step403117 : Forces 13 101 14 [4,1,0,6,0,8,7,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403118 : Forces 13 101 14 [4,1,13,6,0,8,7,10,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step449162 : Forces 13 101 17 [4,1,0,6,13,8,7,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449163 : Forces 13 101 17 [4,1,16,6,13,8,7,10,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step449164 : Forces 13 101 17 [4,1,0,6,13,8,7,10,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step444336 : Forces 13 101 16 [4,1,0,6,13,8,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step449162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431716 : Forces 13 101 15 [4,1,0,6,13,8,7,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step444336
  decide +kernel

theorem step403119 : Forces 13 101 14 [4,1,0,6,13,8,7,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431716
  decide +kernel

theorem step403120 : Forces 13 101 14 [4,1,0,6,0,8,7,10,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step347708 : Forces 13 101 13 [4,1,0,6,0,8,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step403117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403118⟩, True.intro⟩, step403119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250855 : Forces 13 101 12 [4,1,0,6,0,8,7,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347708
  decide +kernel

theorem step163772 : Forces 13 101 11 [4,1,0,6,0,8,7,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250855
  decide +kernel

theorem step163773 : Forces 13 101 11 [4,1,0,6,0,8,7,0,10,3,9,2] [] Required := by
  refine priced 5 [(1,p 0x2a420e21061e314824418818c2)] ?_
  decide +kernel

theorem step97792 : Forces 13 101 10 [4,1,0,6,0,8,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step163769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163770⟩, True.intro⟩, step163771⟩, True.intro⟩, True.intro⟩, step163772⟩, step163773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47782 : Forces 13 101 9 [4,1,0,6,0,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step97787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97788⟩, True.intro⟩, step97789⟩, True.intro⟩, True.intro⟩, step97790⟩, step97791⟩, True.intro⟩, step97792⟩, True.intro⟩
  decide +kernel

theorem step97793 : Forces 13 101 10 [4,1,0,6,0,0,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97794 : Forces 13 101 10 [4,1,9,6,0,0,7,8,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step97795 : Forces 13 101 10 [4,1,0,6,9,0,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step163774 : Forces 13 101 11 [4,1,0,6,0,9,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163775 : Forces 13 101 11 [4,1,10,6,0,9,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163776 : Forces 13 101 11 [4,1,0,6,10,9,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step163777 : Forces 13 101 11 [4,1,0,6,0,9,7,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163778 : Forces 13 101 11 [4,1,0,6,0,9,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97796 : Forces 13 101 10 [4,1,0,6,0,9,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step163774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163775⟩, True.intro⟩, step163776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163777⟩, True.intro⟩, step163778⟩, True.intro⟩
  decide +kernel

theorem step97797 : Forces 13 101 10 [4,1,0,6,0,0,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step163779 : Forces 13 101 11 [4,1,0,6,0,0,7,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163780 : Forces 13 101 11 [4,1,10,6,0,0,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163781 : Forces 13 101 11 [4,1,0,6,10,0,7,8,0,3,9,2] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step403121 : Forces 13 101 14 [4,1,0,6,0,10,7,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403122 : Forces 13 101 14 [4,1,13,6,0,10,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step449165 : Forces 13 101 17 [4,1,0,6,13,10,7,8,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449166 : Forces 13 101 17 [4,1,16,6,13,10,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step449167 : Forces 13 101 17 [4,1,0,6,13,10,7,8,16,3,9,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step444337 : Forces 13 101 16 [4,1,0,6,13,10,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step449165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431717 : Forces 13 101 15 [4,1,0,6,13,10,7,8,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step444337
  decide +kernel

theorem step403123 : Forces 13 101 14 [4,1,0,6,13,10,7,8,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431717
  decide +kernel

theorem step403124 : Forces 13 101 14 [4,1,0,6,0,10,7,8,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step347709 : Forces 13 101 13 [4,1,0,6,0,10,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step403121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403122⟩, True.intro⟩, step403123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250856 : Forces 13 101 12 [4,1,0,6,0,10,7,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347709
  decide +kernel

theorem step163782 : Forces 13 101 11 [4,1,0,6,0,10,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250856
  decide +kernel

theorem step163783 : Forces 13 101 11 [4,1,0,6,0,0,7,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step97798 : Forces 13 101 10 [4,1,0,6,0,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step163779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163780⟩, True.intro⟩, step163781⟩, step163782⟩, True.intro⟩, True.intro⟩, step163783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47783 : Forces 13 101 9 [4,1,0,6,0,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97794⟩, True.intro⟩, step97795⟩, step97796⟩, True.intro⟩, True.intro⟩, step97797⟩, True.intro⟩, step97798⟩, True.intro⟩
  decide +kernel

theorem step47784 : Forces 13 101 9 [4,1,0,6,0,0,7,0,8,3,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step97799 : Forces 13 101 10 [4,1,0,6,0,0,7,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97800 : Forces 13 101 10 [4,1,9,6,0,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97801 : Forces 13 101 10 [4,1,0,6,9,0,7,0,0,3,8,2] [] Required := by
  refine priced 10002 [(667,p 0xcb2520e44831439882c518828c2),(333,p 0xcaa420e44731439882c518820c2),(667,p 0x2a890838f18c50e18c4),(333,p 0x8420318c)] ?_
  decide +kernel

theorem step97802 : Forces 13 101 10 [4,1,0,6,0,9,7,0,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e314824418820c2),(834,p 0xca6420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step347710 : Forces 13 101 13 [4,1,0,6,0,0,7,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step347711 : Forces 13 101 13 [4,1,12,6,0,0,7,9,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step347712 : Forces 13 101 13 [4,1,0,6,12,0,7,9,0,3,8,2] [] Required := by
  refine priced 9998 [(937,p 0x64c4a0524e44831439882c518828c2),(313,p 0xa4a4398c24418818c2),(1875,p 0x318c)] ?_
  decide +kernel

theorem step347713 : Forces 13 101 13 [4,1,0,6,0,12,7,9,0,3,8,2] [] Required := by
  refine priced 9999 [(1304,p 0x32525025271e314824418820c2),(435,p 0x292916294824418818c2),(2609,p 0x294a)] ?_
  decide +kernel

theorem step347714 : Forces 13 101 13 [4,1,0,6,0,0,7,9,12,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step250857 : Forces 13 101 12 [4,1,0,6,0,0,7,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step347710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347711⟩, True.intro⟩, step347712⟩, step347713⟩, True.intro⟩, True.intro⟩, step347714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163784 : Forces 13 101 11 [4,1,0,6,0,0,7,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step250857
  decide +kernel

theorem step97803 : Forces 13 101 10 [4,1,0,6,0,0,7,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step163784
  decide +kernel

theorem step97804 : Forces 13 101 10 [4,1,0,6,0,0,7,0,9,3,8,2] [] Required := by
  refine priced 10001 [(238,p 0x64c41c9a239482c518828c2),(238,p 0x4c941c89e294824418818c2),(1191,p 0x4c941c79e294824418818c2),(238,p 0x4c941c79e29481c318818c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step47785 : Forces 13 101 9 [4,1,0,6,0,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step97799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97800⟩, True.intro⟩, step97801⟩, step97802⟩, True.intro⟩, step97803⟩, step97804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20861 : Forces 13 101 8 [4,1,0,6,0,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47780⟩, True.intro⟩, step47781⟩, step47782⟩, True.intro⟩, step47783⟩, step47784⟩, True.intro⟩, step47785⟩, True.intro⟩
  decide +kernel

theorem step47786 : Forces 13 101 9 [4,1,0,6,0,0,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47787 : Forces 13 101 9 [4,1,8,6,0,0,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step47788 : Forces 13 101 9 [4,1,0,6,8,0,0,7,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step97805 : Forces 13 101 10 [4,1,0,6,0,8,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97806 : Forces 13 101 10 [4,1,9,6,0,8,0,7,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97807 : Forces 13 101 10 [4,1,0,6,9,8,0,7,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163785 : Forces 13 101 11 [4,1,0,6,0,8,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163786 : Forces 13 101 11 [4,1,10,6,0,8,9,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step163787 : Forces 13 101 11 [4,1,0,6,10,8,9,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step163788 : Forces 13 101 11 [4,1,0,6,0,8,9,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step250858 : Forces 13 101 12 [4,1,0,6,0,8,9,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step250859 : Forces 13 101 12 [4,1,11,6,0,8,9,7,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step250860 : Forces 13 101 12 [4,1,0,6,11,8,9,7,0,3,10,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step250861 : Forces 13 101 12 [4,1,0,6,0,8,9,7,11,3,10,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step163789 : Forces 13 101 11 [4,1,0,6,0,8,9,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step250858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250859⟩, True.intro⟩, step250860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97808 : Forces 13 101 10 [4,1,0,6,0,8,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step163785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163786⟩, True.intro⟩, step163787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163788⟩, True.intro⟩, step163789⟩, True.intro⟩
  decide +kernel

theorem step97809 : Forces 13 101 10 [4,1,0,6,0,8,0,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163790 : Forces 13 101 11 [4,1,0,6,0,8,0,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163791 : Forces 13 101 11 [4,1,10,6,0,8,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163792 : Forces 13 101 11 [4,1,0,6,10,8,0,7,0,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step403125 : Forces 13 101 14 [4,1,0,6,0,8,10,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403126 : Forces 13 101 14 [4,1,13,6,0,8,10,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step444338 : Forces 13 101 16 [4,1,0,6,13,8,10,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444339 : Forces 13 101 16 [4,1,15,6,13,8,10,7,0,3,9,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step444340 : Forces 13 101 16 [4,1,0,6,13,8,10,7,15,3,9,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step431718 : Forces 13 101 15 [4,1,0,6,13,8,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step444338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403127 : Forces 13 101 14 [4,1,0,6,13,8,10,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431718
  decide +kernel

theorem step403128 : Forces 13 101 14 [4,1,0,6,0,8,10,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step347715 : Forces 13 101 13 [4,1,0,6,0,8,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step403125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403126⟩, True.intro⟩, step403127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250862 : Forces 13 101 12 [4,1,0,6,0,8,10,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347715
  decide +kernel

theorem step163793 : Forces 13 101 11 [4,1,0,6,0,8,10,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250862
  decide +kernel

theorem step163794 : Forces 13 101 11 [4,1,0,6,0,8,0,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97810 : Forces 13 101 10 [4,1,0,6,0,8,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step163790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163791⟩, True.intro⟩, step163792⟩, True.intro⟩, step163793⟩, True.intro⟩, step163794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47789 : Forces 13 101 9 [4,1,0,6,0,8,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97806⟩, True.intro⟩, step97807⟩, True.intro⟩, step97808⟩, True.intro⟩, step97809⟩, True.intro⟩, step97810⟩, True.intro⟩
  decide +kernel

theorem step97811 : Forces 13 101 10 [4,1,0,6,0,0,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97812 : Forces 13 101 10 [4,1,9,6,0,0,8,7,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step97813 : Forces 13 101 10 [4,1,0,6,9,0,8,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step163795 : Forces 13 101 11 [4,1,0,6,0,9,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163796 : Forces 13 101 11 [4,1,10,6,0,9,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163797 : Forces 13 101 11 [4,1,0,6,10,9,8,7,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163798 : Forces 13 101 11 [4,1,0,6,0,9,8,7,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step163799 : Forces 13 101 11 [4,1,0,6,0,9,8,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97814 : Forces 13 101 10 [4,1,0,6,0,9,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step163795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163796⟩, True.intro⟩, step163797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163798⟩, True.intro⟩, step163799⟩, True.intro⟩
  decide +kernel

theorem step97815 : Forces 13 101 10 [4,1,0,6,0,0,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step163800 : Forces 13 101 11 [4,1,0,6,0,0,8,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163801 : Forces 13 101 11 [4,1,10,6,0,0,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163802 : Forces 13 101 11 [4,1,0,6,10,0,8,7,0,3,9,2] [] Required := by
  refine priced 9997 [(980,p 0x64c4a0524e44831441882c518828c2),(196,p 0x25291e318a24418820c2),(589,p 0x318c)] ?_
  decide +kernel

theorem step403129 : Forces 13 101 14 [4,1,0,6,0,10,8,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403130 : Forces 13 101 14 [4,1,13,6,0,10,8,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step449168 : Forces 13 101 17 [4,1,0,6,13,10,8,7,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449169 : Forces 13 101 17 [4,1,16,6,13,10,8,7,0,3,9,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step449170 : Forces 13 101 17 [4,1,0,6,13,10,8,7,16,3,9,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step444341 : Forces 13 101 16 [4,1,0,6,13,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step449168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431719 : Forces 13 101 15 [4,1,0,6,13,10,8,7,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step444341
  decide +kernel

theorem step403131 : Forces 13 101 14 [4,1,0,6,13,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431719
  decide +kernel

theorem step403132 : Forces 13 101 14 [4,1,0,6,0,10,8,7,13,3,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step347716 : Forces 13 101 13 [4,1,0,6,0,10,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step403129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403130⟩, True.intro⟩, step403131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250863 : Forces 13 101 12 [4,1,0,6,0,10,8,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347716
  decide +kernel

theorem step163803 : Forces 13 101 11 [4,1,0,6,0,10,8,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250863
  decide +kernel

theorem step163804 : Forces 13 101 11 [4,1,0,6,0,0,8,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step97816 : Forces 13 101 10 [4,1,0,6,0,0,8,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step163800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163801⟩, True.intro⟩, step163802⟩, step163803⟩, True.intro⟩, True.intro⟩, step163804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47790 : Forces 13 101 9 [4,1,0,6,0,0,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97812⟩, True.intro⟩, step97813⟩, step97814⟩, True.intro⟩, True.intro⟩, step97815⟩, True.intro⟩, step97816⟩, True.intro⟩
  decide +kernel

theorem step47791 : Forces 13 101 9 [4,1,0,6,0,0,0,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step47792 : Forces 13 101 9 [4,1,0,6,0,0,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(476,p 0x1931282a8a239482c518828c2),(476,p 0x1929282289a314824418820c2),(477,p 0x1729282289a294824418820c2),(1904,p 0x79a294a)] ?_
  decide +kernel

theorem step20862 : Forces 13 101 8 [4,1,0,6,0,0,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step47786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47787⟩, True.intro⟩, step47788⟩, step47789⟩, step47790⟩, True.intro⟩, step47791⟩, True.intro⟩, step47792⟩, True.intro⟩
  decide +kernel

theorem step20863 : Forces 13 101 8 [4,1,0,6,0,0,0,0,7,3,0,2] [] Required := by
  refine priced 10002 [(476,p 0xc98b50c5a4caa89e39482c518828c2),(238,p 0xc98b50c5a4caa89e394824418820c2),(715,p 0xc98b50c5a4aa679e394824418820c2)] ?_
  decide +kernel

theorem step20864 : Forces 13 101 8 [4,1,0,6,0,0,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x329a279a294824418820c2),(1666,p 0x9a279a294a),(3334,p 0x2279a294a)] ?_
  decide +kernel

theorem step9279 : Forces 13 101 7 [4,1,0,6,0,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step20857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20858⟩, True.intro⟩, step20859⟩, step20860⟩, step20861⟩, step20862⟩, step20863⟩, True.intro⟩, step20864⟩, True.intro⟩
  decide +kernel

end Pure13L101
