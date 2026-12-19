import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41923 : Forces 13 101 9 [1,0,4,0,7,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step148003 : Forces 13 101 11 [1,8,4,0,7,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step148004 : Forces 13 101 11 [1,8,4,10,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step225840 : Forces 13 101 12 [1,8,4,0,7,10,6,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step225841 : Forces 13 101 12 [1,8,4,11,7,10,6,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step225842 : Forces 13 101 12 [1,8,4,0,7,10,6,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step424575 : Forces 13 101 15 [1,8,4,0,7,10,6,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424576 : Forces 13 101 15 [1,8,4,14,7,10,6,0,11,0,3,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step441542 : Forces 13 101 16 [1,8,4,0,7,10,6,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441543 : Forces 13 101 16 [1,8,4,15,7,10,6,14,11,0,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x326292),(1428,p 0x5294)] ?_
  decide +kernel

theorem step441544 : Forces 13 101 16 [1,8,4,0,7,10,6,14,11,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step424577 : Forces 13 101 15 [1,8,4,0,7,10,6,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step441542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424578 : Forces 13 101 15 [1,8,4,0,7,10,6,0,11,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387716 : Forces 13 101 14 [1,8,4,0,7,10,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step424575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424577⟩, True.intro⟩, step424578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318840 : Forces 13 101 13 [1,8,4,0,7,10,6,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387716
  decide +kernel

theorem step225843 : Forces 13 101 12 [1,8,4,0,7,10,6,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318840
  decide +kernel

theorem step225844 : Forces 13 101 12 [1,8,4,0,7,10,6,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148005 : Forces 13 101 11 [1,8,4,0,7,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step225840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225842⟩, step225843⟩, step225844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225845 : Forces 13 101 12 [1,8,4,0,7,0,6,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step225846 : Forces 13 101 12 [1,8,4,11,7,0,6,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step424579 : Forces 13 101 15 [1,8,4,0,7,11,6,10,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step424580 : Forces 13 101 15 [1,8,4,14,7,11,6,10,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step424581 : Forces 13 101 15 [1,8,4,0,7,11,6,10,14,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step424582 : Forces 13 101 15 [1,8,4,0,7,11,6,10,0,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387717 : Forces 13 101 14 [1,8,4,0,7,11,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step424579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424581⟩, step424582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318841 : Forces 13 101 13 [1,8,4,0,7,11,6,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387717
  decide +kernel

theorem step225847 : Forces 13 101 12 [1,8,4,0,7,11,6,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318841
  decide +kernel

theorem step424583 : Forces 13 101 15 [1,8,4,0,7,0,6,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424584 : Forces 13 101 15 [1,8,4,14,7,0,6,10,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step424585 : Forces 13 101 15 [1,8,4,0,7,14,6,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step441545 : Forces 13 101 16 [1,8,4,0,7,0,6,10,11,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step441546 : Forces 13 101 16 [1,8,4,15,7,0,6,10,11,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step441547 : Forces 13 101 16 [1,8,4,0,7,15,6,10,11,14,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step424586 : Forces 13 101 15 [1,8,4,0,7,0,6,10,11,14,3,2] [] Required := by
  refine splitGap ?_ step441545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441546⟩, True.intro⟩, step441547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387718 : Forces 13 101 14 [1,8,4,0,7,0,6,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step424583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424584⟩, True.intro⟩, step424585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318842 : Forces 13 101 13 [1,8,4,0,7,0,6,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387718
  decide +kernel

theorem step225848 : Forces 13 101 12 [1,8,4,0,7,0,6,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318842
  decide +kernel

theorem step225849 : Forces 13 101 12 [1,8,4,0,7,0,6,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148006 : Forces 13 101 11 [1,8,4,0,7,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step225845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225846⟩, True.intro⟩, step225847⟩, True.intro⟩, True.intro⟩, step225848⟩, step225849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225850 : Forces 13 101 12 [1,8,4,0,7,0,6,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225851 : Forces 13 101 12 [1,8,4,11,7,0,6,0,10,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step424587 : Forces 13 101 15 [1,8,4,0,7,11,6,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424588 : Forces 13 101 15 [1,8,4,14,7,11,6,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step424589 : Forces 13 101 15 [1,8,4,0,7,11,6,14,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step424590 : Forces 13 101 15 [1,8,4,0,7,11,6,0,10,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387719 : Forces 13 101 14 [1,8,4,0,7,11,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step424587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424589⟩, True.intro⟩, step424590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318843 : Forces 13 101 13 [1,8,4,0,7,11,6,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387719
  decide +kernel

theorem step225852 : Forces 13 101 12 [1,8,4,0,7,11,6,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318843
  decide +kernel

theorem step424591 : Forces 13 101 15 [1,8,4,0,7,0,6,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424592 : Forces 13 101 15 [1,8,4,14,7,0,6,11,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step424593 : Forces 13 101 15 [1,8,4,0,7,14,6,11,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424594 : Forces 13 101 15 [1,8,4,0,7,0,6,11,10,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387720 : Forces 13 101 14 [1,8,4,0,7,0,6,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step424591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424592⟩, True.intro⟩, step424593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318844 : Forces 13 101 13 [1,8,4,0,7,0,6,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387720
  decide +kernel

theorem step225853 : Forces 13 101 12 [1,8,4,0,7,0,6,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318844
  decide +kernel

theorem step225854 : Forces 13 101 12 [1,8,4,0,7,0,6,0,10,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step148007 : Forces 13 101 11 [1,8,4,0,7,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step225850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225851⟩, True.intro⟩, step225852⟩, True.intro⟩, step225853⟩, True.intro⟩, step225854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148008 : Forces 13 101 11 [1,8,4,0,7,0,6,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86584 : Forces 13 101 10 [1,8,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step148003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148004⟩, True.intro⟩, step148005⟩, True.intro⟩, step148006⟩, step148007⟩, step148008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41924 : Forces 13 101 9 [1,8,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86584
  decide +kernel

theorem step41925 : Forces 13 101 9 [1,0,4,8,7,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step86585 : Forces 13 101 10 [1,0,4,0,7,8,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step86586 : Forces 13 101 10 [1,9,4,0,7,8,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step86587 : Forces 13 101 10 [1,0,4,9,7,8,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step86588 : Forces 13 101 10 [1,0,4,0,7,8,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step148009 : Forces 13 101 11 [1,0,4,0,7,8,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148010 : Forces 13 101 11 [1,10,4,0,7,8,6,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step148011 : Forces 13 101 11 [1,0,4,10,7,8,6,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step225855 : Forces 13 101 12 [1,0,4,0,7,8,6,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225856 : Forces 13 101 12 [1,11,4,0,7,8,6,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225857 : Forces 13 101 12 [1,0,4,11,7,8,6,10,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step225858 : Forces 13 101 12 [1,0,4,0,7,8,6,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148012 : Forces 13 101 11 [1,0,4,0,7,8,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step225855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225856⟩, True.intro⟩, step225857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148013 : Forces 13 101 11 [1,0,4,0,7,8,6,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86589 : Forces 13 101 10 [1,0,4,0,7,8,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148010⟩, True.intro⟩, step148011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148012⟩, True.intro⟩, step148013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86590 : Forces 13 101 10 [1,0,4,0,7,8,6,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41926 : Forces 13 101 9 [1,0,4,0,7,8,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86586⟩, True.intro⟩, step86587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86588⟩, step86589⟩, step86590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86591 : Forces 13 101 10 [1,0,4,0,7,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step86592 : Forces 13 101 10 [1,9,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step86593 : Forces 13 101 10 [1,0,4,9,7,0,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step148014 : Forces 13 101 11 [1,0,4,0,7,9,6,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step148015 : Forces 13 101 11 [1,10,4,0,7,9,6,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148016 : Forces 13 101 11 [1,0,4,10,7,9,6,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step225859 : Forces 13 101 12 [1,0,4,0,7,9,6,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225860 : Forces 13 101 12 [1,11,4,0,7,9,6,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225861 : Forces 13 101 12 [1,0,4,11,7,9,6,8,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step225862 : Forces 13 101 12 [1,0,4,0,7,9,6,8,10,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step148017 : Forces 13 101 11 [1,0,4,0,7,9,6,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step225859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225860⟩, True.intro⟩, step225861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148018 : Forces 13 101 11 [1,0,4,0,7,9,6,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86594 : Forces 13 101 10 [1,0,4,0,7,9,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step148014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148015⟩, True.intro⟩, step148016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148017⟩, step148018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148019 : Forces 13 101 11 [1,0,4,0,7,0,6,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148020 : Forces 13 101 11 [1,10,4,0,7,0,6,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148021 : Forces 13 101 11 [1,0,4,10,7,0,6,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step148022 : Forces 13 101 11 [1,0,4,0,7,10,6,8,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148023 : Forces 13 101 11 [1,0,4,0,7,0,6,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86595 : Forces 13 101 10 [1,0,4,0,7,0,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step148019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148020⟩, True.intro⟩, step148021⟩, True.intro⟩, step148022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86596 : Forces 13 101 10 [1,0,4,0,7,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41927 : Forces 13 101 9 [1,0,4,0,7,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86592⟩, True.intro⟩, step86593⟩, True.intro⟩, step86594⟩, True.intro⟩, True.intro⟩, step86595⟩, step86596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86597 : Forces 13 101 10 [1,0,4,0,7,0,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step225863 : Forces 13 101 12 [1,9,4,0,7,0,6,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225864 : Forces 13 101 12 [1,9,4,11,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step318845 : Forces 13 101 13 [1,9,4,0,7,11,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318846 : Forces 13 101 13 [1,9,4,12,7,11,6,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step318847 : Forces 13 101 13 [1,9,4,0,7,11,6,12,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step318848 : Forces 13 101 13 [1,9,4,0,7,11,6,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225865 : Forces 13 101 12 [1,9,4,0,7,11,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step318845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318847⟩, True.intro⟩, step318848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318849 : Forces 13 101 13 [1,9,4,0,7,0,6,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318850 : Forces 13 101 13 [1,9,4,12,7,0,6,11,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step318851 : Forces 13 101 13 [1,9,4,0,7,12,6,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step318852 : Forces 13 101 13 [1,9,4,0,7,0,6,11,8,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225866 : Forces 13 101 12 [1,9,4,0,7,0,6,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step318849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318850⟩, True.intro⟩, step318851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225867 : Forces 13 101 12 [1,9,4,0,7,0,6,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148024 : Forces 13 101 11 [1,9,4,0,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step225863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225864⟩, True.intro⟩, step225865⟩, True.intro⟩, step225866⟩, True.intro⟩, step225867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86598 : Forces 13 101 10 [1,9,4,0,7,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148024
  decide +kernel

theorem step86599 : Forces 13 101 10 [1,0,4,9,7,0,6,0,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e4c831439881cc3162882),(1,p 0x19314932520e447314398818c3162882),(3,p 0x193149264a0e447314318818c3162882)] ?_
  decide +kernel

theorem step148025 : Forces 13 101 11 [1,0,4,0,7,9,6,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148026 : Forces 13 101 11 [1,10,4,0,7,9,6,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step148027 : Forces 13 101 11 [1,0,4,10,7,9,6,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148028 : Forces 13 101 11 [1,0,4,0,7,9,6,10,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148029 : Forces 13 101 11 [1,0,4,0,7,9,6,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86600 : Forces 13 101 10 [1,0,4,0,7,9,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step148025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148026⟩, True.intro⟩, step148027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148028⟩, True.intro⟩, step148029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148030 : Forces 13 101 11 [1,0,4,0,7,0,6,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148031 : Forces 13 101 11 [1,10,4,0,7,0,6,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148032 : Forces 13 101 11 [1,0,4,10,7,0,6,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step148033 : Forces 13 101 11 [1,0,4,0,7,10,6,9,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148034 : Forces 13 101 11 [1,0,4,0,7,0,6,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86601 : Forces 13 101 10 [1,0,4,0,7,0,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step148030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148031⟩, True.intro⟩, step148032⟩, True.intro⟩, step148033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86602 : Forces 13 101 10 [1,0,4,0,7,0,6,0,8,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41928 : Forces 13 101 9 [1,0,4,0,7,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86598⟩, True.intro⟩, step86599⟩, True.intro⟩, step86600⟩, True.intro⟩, step86601⟩, True.intro⟩, step86602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86603 : Forces 13 101 10 [1,0,4,0,7,0,6,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step86604 : Forces 13 101 10 [1,9,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step86605 : Forces 13 101 10 [1,0,4,9,7,0,6,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step86606 : Forces 13 101 10 [1,0,4,0,7,9,6,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x653210710830b14830e1882),(833,p 0x551210710830b14830e1882)] ?_
  decide +kernel

theorem step148035 : Forces 13 101 11 [1,0,4,0,7,0,6,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step148036 : Forces 13 101 11 [1,10,4,0,7,0,6,9,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step148037 : Forces 13 101 11 [1,0,4,10,7,0,6,9,0,8,3,2] [] Required := by
  refine priced 10000 [(221,p 0x64c4a0624e44831441881cc3162882),(441,p 0x64c4a0524e44831441881cc3162882),(220,p 0x64c4a0524e448314398818c3162882),(736,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step318853 : Forces 13 101 13 [1,0,4,0,7,10,6,9,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step318854 : Forces 13 101 13 [1,12,4,0,7,10,6,9,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318855 : Forces 13 101 13 [1,0,4,12,7,10,6,9,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step318856 : Forces 13 101 13 [1,0,4,0,7,10,6,9,12,8,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step225868 : Forces 13 101 12 [1,0,4,0,7,10,6,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step318853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318854⟩, True.intro⟩, step318855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148038 : Forces 13 101 11 [1,0,4,0,7,10,6,9,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step225868
  decide +kernel

theorem step148039 : Forces 13 101 11 [1,0,4,0,7,0,6,9,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86607 : Forces 13 101 10 [1,0,4,0,7,0,6,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step148035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148036⟩, True.intro⟩, step148037⟩, True.intro⟩, step148038⟩, True.intro⟩, True.intro⟩, step148039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86608 : Forces 13 101 10 [1,0,4,0,7,0,6,0,9,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41929 : Forces 13 101 9 [1,0,4,0,7,0,6,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step86603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86604⟩, True.intro⟩, step86605⟩, True.intro⟩, step86606⟩, True.intro⟩, step86607⟩, step86608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19044 : Forces 13 101 8 [1,0,4,0,7,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41924⟩, True.intro⟩, step41925⟩, True.intro⟩, step41926⟩, True.intro⟩, step41927⟩, step41928⟩, step41929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41930 : Forces 13 101 9 [1,0,4,0,0,7,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step41931 : Forces 13 101 9 [1,8,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step86609 : Forces 13 101 10 [1,0,4,8,0,7,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step86610 : Forces 13 101 10 [1,9,4,8,0,7,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86611 : Forces 13 101 10 [1,0,4,8,9,7,6,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step148040 : Forces 13 101 11 [1,0,4,8,0,7,6,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148041 : Forces 13 101 11 [1,10,4,8,0,7,6,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148042 : Forces 13 101 11 [1,0,4,8,10,7,6,9,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step148043 : Forces 13 101 11 [1,0,4,8,0,7,6,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148044 : Forces 13 101 11 [1,0,4,8,0,7,6,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86612 : Forces 13 101 10 [1,0,4,8,0,7,6,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step148040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148041⟩, True.intro⟩, True.intro⟩, step148042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148043⟩, step148044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86613 : Forces 13 101 10 [1,0,4,8,0,7,6,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step86614 : Forces 13 101 10 [1,0,4,8,0,7,6,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41932 : Forces 13 101 9 [1,0,4,8,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86610⟩, True.intro⟩, True.intro⟩, step86611⟩, True.intro⟩, True.intro⟩, step86612⟩, step86613⟩, step86614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86615 : Forces 13 101 10 [1,0,4,0,8,7,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step86616 : Forces 13 101 10 [1,9,4,0,8,7,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86617 : Forces 13 101 10 [1,0,4,9,8,7,6,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step86618 : Forces 13 101 10 [1,0,4,0,8,7,6,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step148045 : Forces 13 101 11 [1,0,4,0,8,7,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148046 : Forces 13 101 11 [1,10,4,0,8,7,6,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step148047 : Forces 13 101 11 [1,0,4,10,8,7,6,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step225869 : Forces 13 101 12 [1,0,4,0,8,7,6,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225870 : Forces 13 101 12 [1,11,4,0,8,7,6,10,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225871 : Forces 13 101 12 [1,0,4,11,8,7,6,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step225872 : Forces 13 101 12 [1,0,4,0,8,7,6,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148048 : Forces 13 101 11 [1,0,4,0,8,7,6,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step225869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225870⟩, True.intro⟩, step225871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148049 : Forces 13 101 11 [1,0,4,0,8,7,6,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86619 : Forces 13 101 10 [1,0,4,0,8,7,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step148045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148046⟩, True.intro⟩, step148047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148048⟩, True.intro⟩, step148049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86620 : Forces 13 101 10 [1,0,4,0,8,7,6,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step41933 : Forces 13 101 9 [1,0,4,0,8,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86616⟩, True.intro⟩, step86617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86618⟩, step86619⟩, step86620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86621 : Forces 13 101 10 [1,0,4,0,0,7,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step86622 : Forces 13 101 10 [1,9,4,0,0,7,6,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step86623 : Forces 13 101 10 [1,0,4,9,0,7,6,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step86624 : Forces 13 101 10 [1,0,4,0,9,7,6,8,0,0,3,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e2d2612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step148050 : Forces 13 101 11 [1,0,4,0,0,7,6,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148051 : Forces 13 101 11 [1,10,4,0,0,7,6,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148052 : Forces 13 101 11 [1,0,4,10,0,7,6,8,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step148053 : Forces 13 101 11 [1,0,4,0,10,7,6,8,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148054 : Forces 13 101 11 [1,0,4,0,0,7,6,8,9,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step86625 : Forces 13 101 10 [1,0,4,0,0,7,6,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step148050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148051⟩, True.intro⟩, step148052⟩, step148053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86626 : Forces 13 101 10 [1,0,4,0,0,7,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41934 : Forces 13 101 9 [1,0,4,0,0,7,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86622⟩, True.intro⟩, step86623⟩, step86624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86625⟩, step86626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86627 : Forces 13 101 10 [1,0,4,0,0,7,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step86628 : Forces 13 101 10 [1,9,4,0,0,7,6,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86629 : Forces 13 101 10 [1,0,4,9,0,7,6,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step148055 : Forces 13 101 11 [1,0,4,0,9,7,6,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step318857 : Forces 13 101 13 [1,10,4,0,9,7,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318858 : Forces 13 101 13 [1,10,4,12,9,7,6,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step450309 : Forces 13 101 18 [1,10,4,0,9,7,6,12,8,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450310 : Forces 13 101 18 [1,10,4,17,9,7,6,12,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450311 : Forces 13 101 18 [1,10,4,0,9,7,6,12,8,17,3,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step448380 : Forces 13 101 17 [1,10,4,0,9,7,6,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step450309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441548 : Forces 13 101 16 [1,10,4,0,9,7,6,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step448380
  decide +kernel

theorem step424595 : Forces 13 101 15 [1,10,4,0,9,7,6,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441548
  decide +kernel

theorem step387721 : Forces 13 101 14 [1,10,4,0,9,7,6,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424595
  decide +kernel

theorem step318859 : Forces 13 101 13 [1,10,4,0,9,7,6,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step387721
  decide +kernel

theorem step318860 : Forces 13 101 13 [1,10,4,0,9,7,6,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step225873 : Forces 13 101 12 [1,10,4,0,9,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step318857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318859⟩, True.intro⟩, step318860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148056 : Forces 13 101 11 [1,10,4,0,9,7,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225873
  decide +kernel

theorem step148057 : Forces 13 101 11 [1,0,4,10,9,7,6,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148058 : Forces 13 101 11 [1,0,4,0,9,7,6,10,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148059 : Forces 13 101 11 [1,0,4,0,9,7,6,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step86630 : Forces 13 101 10 [1,0,4,0,9,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step148055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148056⟩, True.intro⟩, step148057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148058⟩, True.intro⟩, step148059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148060 : Forces 13 101 11 [1,0,4,0,0,7,6,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148061 : Forces 13 101 11 [1,10,4,0,0,7,6,9,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148062 : Forces 13 101 11 [1,0,4,10,0,7,6,9,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step148063 : Forces 13 101 11 [1,0,4,0,10,7,6,9,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148064 : Forces 13 101 11 [1,0,4,0,0,7,6,9,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86631 : Forces 13 101 10 [1,0,4,0,0,7,6,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step148060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148061⟩, True.intro⟩, step148062⟩, step148063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86632 : Forces 13 101 10 [1,0,4,0,0,7,6,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step41935 : Forces 13 101 9 [1,0,4,0,0,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86628⟩, True.intro⟩, step86629⟩, step86630⟩, True.intro⟩, True.intro⟩, step86631⟩, True.intro⟩, step86632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41936 : Forces 13 101 9 [1,0,4,0,0,7,6,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19045 : Forces 13 101 8 [1,0,4,0,0,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41931⟩, True.intro⟩, step41932⟩, step41933⟩, True.intro⟩, True.intro⟩, step41934⟩, step41935⟩, step41936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41937 : Forces 13 101 9 [1,0,4,0,0,0,6,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step41938 : Forces 13 101 9 [1,8,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step86633 : Forces 13 101 10 [1,0,4,8,0,0,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step86634 : Forces 13 101 10 [1,9,4,8,0,0,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86635 : Forces 13 101 10 [1,0,4,8,9,0,6,7,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step148065 : Forces 13 101 11 [1,0,4,8,0,9,6,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148066 : Forces 13 101 11 [1,10,4,8,0,9,6,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step148067 : Forces 13 101 11 [1,0,4,8,10,9,6,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step225874 : Forces 13 101 12 [1,0,4,8,0,9,6,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step225875 : Forces 13 101 12 [1,11,4,8,0,9,6,7,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step225876 : Forces 13 101 12 [1,0,4,8,11,9,6,7,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step225877 : Forces 13 101 12 [1,0,4,8,0,9,6,7,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step148068 : Forces 13 101 11 [1,0,4,8,0,9,6,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step225874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225875⟩, True.intro⟩, True.intro⟩, step225876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148069 : Forces 13 101 11 [1,0,4,8,0,9,6,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86636 : Forces 13 101 10 [1,0,4,8,0,9,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step148065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148066⟩, True.intro⟩, True.intro⟩, step148067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148068⟩, step148069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148070 : Forces 13 101 11 [1,0,4,8,0,0,6,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148071 : Forces 13 101 11 [1,10,4,8,0,0,6,7,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step148072 : Forces 13 101 11 [1,0,4,8,10,0,6,7,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step148073 : Forces 13 101 11 [1,0,4,8,0,10,6,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148074 : Forces 13 101 11 [1,0,4,8,0,0,6,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86637 : Forces 13 101 10 [1,0,4,8,0,0,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step148070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148071⟩, True.intro⟩, True.intro⟩, step148072⟩, step148073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86638 : Forces 13 101 10 [1,0,4,8,0,0,6,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41939 : Forces 13 101 9 [1,0,4,8,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86634⟩, True.intro⟩, True.intro⟩, step86635⟩, step86636⟩, True.intro⟩, True.intro⟩, step86637⟩, step86638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86639 : Forces 13 101 10 [1,0,4,0,8,0,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step86640 : Forces 13 101 10 [1,9,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86641 : Forces 13 101 10 [1,0,4,9,8,0,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step148075 : Forces 13 101 11 [1,0,4,0,8,9,6,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step148076 : Forces 13 101 11 [1,10,4,0,8,9,6,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step148077 : Forces 13 101 11 [1,0,4,10,8,9,6,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step148078 : Forces 13 101 11 [1,0,4,0,8,9,6,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148079 : Forces 13 101 11 [1,0,4,0,8,9,6,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86642 : Forces 13 101 10 [1,0,4,0,8,9,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step148075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148076⟩, True.intro⟩, step148077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148078⟩, step148079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148080 : Forces 13 101 11 [1,0,4,0,8,0,6,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step318861 : Forces 13 101 13 [1,10,4,0,8,0,6,7,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318862 : Forces 13 101 13 [1,10,4,12,8,0,6,7,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step450312 : Forces 13 101 18 [1,10,4,0,8,12,6,7,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450313 : Forces 13 101 18 [1,10,4,17,8,12,6,7,9,0,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step450314 : Forces 13 101 18 [1,10,4,0,8,12,6,7,9,17,3,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step448381 : Forces 13 101 17 [1,10,4,0,8,12,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step450312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441549 : Forces 13 101 16 [1,10,4,0,8,12,6,7,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448381
  decide +kernel

theorem step424596 : Forces 13 101 15 [1,10,4,0,8,12,6,7,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441549
  decide +kernel

theorem step387722 : Forces 13 101 14 [1,10,4,0,8,12,6,7,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424596
  decide +kernel

theorem step318863 : Forces 13 101 13 [1,10,4,0,8,12,6,7,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step387722
  decide +kernel

theorem step318864 : Forces 13 101 13 [1,10,4,0,8,0,6,7,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step225878 : Forces 13 101 12 [1,10,4,0,8,0,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step318861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318862⟩, True.intro⟩, step318863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148081 : Forces 13 101 11 [1,10,4,0,8,0,6,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225878
  decide +kernel

theorem step148082 : Forces 13 101 11 [1,0,4,10,8,0,6,7,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step148083 : Forces 13 101 11 [1,0,4,0,8,10,6,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148084 : Forces 13 101 11 [1,0,4,0,8,0,6,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86643 : Forces 13 101 10 [1,0,4,0,8,0,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step148080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148081⟩, True.intro⟩, step148082⟩, True.intro⟩, step148083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148085 : Forces 13 101 11 [1,0,4,0,8,0,6,7,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step148086 : Forces 13 101 11 [1,10,4,0,8,0,6,7,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step148087 : Forces 13 101 11 [1,0,4,10,8,0,6,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step225879 : Forces 13 101 12 [1,0,4,0,8,10,6,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225880 : Forces 13 101 12 [1,11,4,0,8,10,6,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225881 : Forces 13 101 12 [1,0,4,11,8,10,6,7,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step225882 : Forces 13 101 12 [1,0,4,0,8,10,6,7,11,9,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step148088 : Forces 13 101 11 [1,0,4,0,8,10,6,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step225879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225880⟩, True.intro⟩, step225881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148089 : Forces 13 101 11 [1,0,4,0,8,0,6,7,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86644 : Forces 13 101 10 [1,0,4,0,8,0,6,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step148085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148086⟩, True.intro⟩, step148087⟩, True.intro⟩, step148088⟩, True.intro⟩, True.intro⟩, step148089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41940 : Forces 13 101 9 [1,0,4,0,8,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86640⟩, True.intro⟩, step86641⟩, True.intro⟩, step86642⟩, True.intro⟩, True.intro⟩, step86643⟩, step86644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86645 : Forces 13 101 10 [1,0,4,0,0,8,6,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step86646 : Forces 13 101 10 [1,9,4,0,0,8,6,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86647 : Forces 13 101 10 [1,0,4,9,0,8,6,7,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step86648 : Forces 13 101 10 [1,0,4,0,9,8,6,7,0,0,3,2] [] Required := by
  refine priced 10005 [(385,p 0x1964c4a0624e2d2612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step148090 : Forces 13 101 11 [1,0,4,0,0,8,6,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148091 : Forces 13 101 11 [1,10,4,0,0,8,6,7,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step148092 : Forces 13 101 11 [1,0,4,10,0,8,6,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step148093 : Forces 13 101 11 [1,0,4,0,10,8,6,7,9,0,3,2] [] Required := by
  refine priced 10002 [(317,p 0x64c5246290314718a31320831e3882),(80,p 0x64c5246290314718a31120831a3082),(1349,p 0x18a50910830e1882)] ?_
  decide +kernel

theorem step148094 : Forces 13 101 11 [1,0,4,0,0,8,6,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86649 : Forces 13 101 10 [1,0,4,0,0,8,6,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step148090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148091⟩, True.intro⟩, step148092⟩, step148093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86650 : Forces 13 101 10 [1,0,4,0,0,8,6,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41941 : Forces 13 101 9 [1,0,4,0,0,8,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86646⟩, True.intro⟩, step86647⟩, step86648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86649⟩, step86650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86651 : Forces 13 101 10 [1,0,4,0,0,0,6,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step86652 : Forces 13 101 10 [1,9,4,0,0,0,6,7,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86653 : Forces 13 101 10 [1,0,4,9,0,0,6,7,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step148095 : Forces 13 101 11 [1,0,4,0,9,0,6,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148096 : Forces 13 101 11 [1,10,4,0,9,0,6,7,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148097 : Forces 13 101 11 [1,0,4,10,9,0,6,7,8,0,3,2] [] Required := by
  refine priced 10002 [(179,p 0xc98a48c520628e4c931439881cc3162882),(714,p 0xc98a48c5205a8e4c8314398818c3162882),(714,p 0x18c60e1882)] ?_
  decide +kernel

theorem step225883 : Forces 13 101 12 [1,0,4,0,9,10,6,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225884 : Forces 13 101 12 [1,11,4,0,9,10,6,7,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225885 : Forces 13 101 12 [1,0,4,11,9,10,6,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step225886 : Forces 13 101 12 [1,0,4,0,9,10,6,7,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148098 : Forces 13 101 11 [1,0,4,0,9,10,6,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step225883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225884⟩, True.intro⟩, step225885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148099 : Forces 13 101 11 [1,0,4,0,9,0,6,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86654 : Forces 13 101 10 [1,0,4,0,9,0,6,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step148095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148096⟩, True.intro⟩, step148097⟩, True.intro⟩, step148098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86655 : Forces 13 101 10 [1,0,4,0,0,9,6,7,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86656 : Forces 13 101 10 [1,0,4,0,0,0,6,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step41942 : Forces 13 101 9 [1,0,4,0,0,0,6,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step86651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86652⟩, True.intro⟩, step86653⟩, step86654⟩, step86655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41943 : Forces 13 101 9 [1,0,4,0,0,0,6,7,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19046 : Forces 13 101 8 [1,0,4,0,0,0,6,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step41937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41938⟩, True.intro⟩, step41939⟩, step41940⟩, step41941⟩, True.intro⟩, True.intro⟩, step41942⟩, step41943⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
