import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29561 : Forces 13 101 9 [1,0,3,0,5,7,0,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step29562 : Forces 13 101 9 [1,8,3,0,5,7,0,0,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step29563 : Forces 13 101 9 [1,0,3,8,5,7,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step62990 : Forces 13 101 10 [1,0,3,0,5,7,8,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step62991 : Forces 13 101 10 [1,9,3,0,5,7,8,0,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step62992 : Forces 13 101 10 [1,0,3,9,5,7,8,0,0,0,2,4] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step62993 : Forces 13 101 10 [1,0,3,0,5,7,8,9,0,0,2,4] [] Required := by
  refine priced 10004 [(385,p 0x1964c4a0524e25261292911c831a3082),(769,p 0x657252812938b14830e1882),(384,p 0xca64a5014840e1882),(385,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step116726 : Forces 13 101 11 [1,0,3,0,5,7,8,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116727 : Forces 13 101 11 [1,10,3,0,5,7,8,0,9,0,2,4] [] Required := by
  refine priced 10006 [(556,p 0xc98a499290712830941478e41862083102),(2222,p 0x16a5084202108),(1111,p 0x4210)] ?_
  decide +kernel

theorem step116728 : Forces 13 101 11 [1,0,3,10,5,7,8,0,9,0,2,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step116729 : Forces 13 101 11 [1,0,3,0,5,7,8,10,9,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116730 : Forces 13 101 11 [1,0,3,0,5,7,8,0,9,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step62994 : Forces 13 101 10 [1,0,3,0,5,7,8,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116727⟩, True.intro⟩, step116728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116729⟩, True.intro⟩, step116730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62995 : Forces 13 101 10 [1,0,3,0,5,7,8,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29564 : Forces 13 101 9 [1,0,3,0,5,7,8,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step62990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step62991⟩, True.intro⟩, step62992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62993⟩, step62994⟩, step62995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62996 : Forces 13 101 10 [1,0,3,0,5,7,0,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step62997 : Forces 13 101 10 [1,9,3,0,5,7,0,8,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step62998 : Forces 13 101 10 [1,0,3,9,5,7,0,8,0,0,2,4] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step62999 : Forces 13 101 10 [1,0,3,0,5,7,9,8,0,0,2,4] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a05a4e25261292911c831a3082),(454,p 0x657252812938b14830e1882),(455,p 0xca64a5014840e1882),(454,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step63000 : Forces 13 101 10 [1,0,3,0,5,7,0,8,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63001 : Forces 13 101 10 [1,0,3,0,5,7,0,8,0,9,2,4] [] Required := by
  refine priced 9999 [(283,p 0xc98941320e610728d1883162882),(283,p 0xc98941320e610728d1883122082),(1132,p 0xb92941120e60e728b14830e1882),(377,p 0x94a439ce10840e1882)] ?_
  decide +kernel

theorem step29565 : Forces 13 101 9 [1,0,3,0,5,7,0,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step62996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step62997⟩, True.intro⟩, step62998⟩, True.intro⟩, True.intro⟩, step62999⟩, True.intro⟩, step63000⟩, step63001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63002 : Forces 13 101 10 [1,0,3,0,5,7,0,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63003 : Forces 13 101 10 [1,9,3,0,5,7,0,0,8,0,2,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step63004 : Forces 13 101 10 [1,0,3,9,5,7,0,0,8,0,2,4] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step116731 : Forces 13 101 11 [1,0,3,0,5,7,9,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116732 : Forces 13 101 11 [1,10,3,0,5,7,9,0,8,0,2,4] [] Required := by
  refine priced 10004 [(556,p 0xc98a499250712830941478e41862083102),(555,p 0xc96a4932107162906),(2222,p 0xa5284210)] ?_
  decide +kernel

theorem step116733 : Forces 13 101 11 [1,0,3,10,5,7,9,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116734 : Forces 13 101 11 [1,0,3,0,5,7,9,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116735 : Forces 13 101 11 [1,0,3,0,5,7,9,0,8,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step63005 : Forces 13 101 10 [1,0,3,0,5,7,9,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step116731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116732⟩, True.intro⟩, step116733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116734⟩, True.intro⟩, step116735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63006 : Forces 13 101 10 [1,0,3,0,5,7,0,9,8,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63007 : Forces 13 101 10 [1,0,3,0,5,7,0,0,8,9,2,4] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step29566 : Forces 13 101 9 [1,0,3,0,5,7,0,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63003⟩, True.intro⟩, step63004⟩, True.intro⟩, True.intro⟩, step63005⟩, step63006⟩, True.intro⟩, step63007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29567 : Forces 13 101 9 [1,0,3,0,5,7,0,0,0,8,2,4] [] Required := by
  refine priced 10001 [(588,p 0x195d320e610728d1883122082),(294,p 0x1955120e610728d1883122082),(589,p 0x194d120e60e728b14830e1882),(588,p 0x2689e39cc10840e1882)] ?_
  decide +kernel

theorem step13616 : Forces 13 101 8 [1,0,3,0,5,7,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29562⟩, True.intro⟩, step29563⟩, True.intro⟩, True.intro⟩, step29564⟩, step29565⟩, step29566⟩, step29567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29568 : Forces 13 101 9 [1,0,3,0,5,0,7,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step116736 : Forces 13 101 11 [1,8,3,0,5,0,7,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step116737 : Forces 13 101 11 [1,8,3,10,5,0,7,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step116738 : Forces 13 101 11 [1,8,3,0,5,10,7,0,0,0,2,4] [] Required := by
  refine priced 10000 [(1667,p 0x194d32107162906),(1666,p 0x6534c841c2908),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step360984 : Forces 13 101 14 [1,8,3,0,5,0,7,10,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step360985 : Forces 13 101 14 [1,8,3,13,5,0,7,10,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step360986 : Forces 13 101 14 [1,8,3,0,5,13,7,10,0,0,2,4] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step409813 : Forces 13 101 15 [1,8,3,0,5,0,7,10,13,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409814 : Forces 13 101 15 [1,8,3,14,5,0,7,10,13,0,2,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step434735 : Forces 13 101 16 [1,8,3,0,5,14,7,10,13,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434736 : Forces 13 101 16 [1,8,3,15,5,14,7,10,13,0,2,4] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step434737 : Forces 13 101 16 [1,8,3,0,5,14,7,10,13,15,2,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step409815 : Forces 13 101 15 [1,8,3,0,5,14,7,10,13,0,2,4] [] Required := by
  refine splitGap ?_ step434735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434738 : Forces 13 101 16 [1,8,3,0,5,0,7,10,13,14,2,4] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step434739 : Forces 13 101 16 [1,8,3,15,5,0,7,10,13,14,2,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step434740 : Forces 13 101 16 [1,8,3,0,5,15,7,10,13,14,2,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step409816 : Forces 13 101 15 [1,8,3,0,5,0,7,10,13,14,2,4] [] Required := by
  refine splitGap ?_ step434738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434739⟩, True.intro⟩, step434740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360987 : Forces 13 101 14 [1,8,3,0,5,0,7,10,13,0,2,4] [] Required := by
  refine splitGap ?_ step409813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409814⟩, True.intro⟩, step409815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360988 : Forces 13 101 14 [1,8,3,0,5,0,7,10,0,13,2,4] [] Required := by
  refine priced 3 [(1,p 0x12948f18c5162106)] ?_
  decide +kernel

theorem step274936 : Forces 13 101 13 [1,8,3,0,5,0,7,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step360984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360985⟩, True.intro⟩, step360986⟩, True.intro⟩, True.intro⟩, step360987⟩, step360988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186404 : Forces 13 101 12 [1,8,3,0,5,0,7,10,0,0,2,4] [] Required := by
  refine advance 0 3 ?_ step274936
  decide +kernel

theorem step116739 : Forces 13 101 11 [1,8,3,0,5,0,7,10,0,0,2,4] [] Required := by
  refine advance 1 3 ?_ step186404
  decide +kernel

theorem step116740 : Forces 13 101 11 [1,8,3,0,5,0,7,0,10,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step116741 : Forces 13 101 11 [1,8,3,0,5,0,7,0,0,10,2,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step63008 : Forces 13 101 10 [1,8,3,0,5,0,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116737⟩, True.intro⟩, step116738⟩, True.intro⟩, step116739⟩, step116740⟩, step116741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29569 : Forces 13 101 9 [1,8,3,0,5,0,7,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63008
  decide +kernel

theorem step29570 : Forces 13 101 9 [1,0,3,8,5,0,7,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step63009 : Forces 13 101 10 [1,0,3,0,5,8,7,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step63010 : Forces 13 101 10 [1,9,3,0,5,8,7,0,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step63011 : Forces 13 101 10 [1,0,3,9,5,8,7,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step63012 : Forces 13 101 10 [1,0,3,0,5,8,7,9,0,0,2,4] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a05a4e25261292911c831a3082),(454,p 0x657252812938b14830e1882),(455,p 0xca64a5014840e1882),(454,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step116742 : Forces 13 101 11 [1,0,3,0,5,8,7,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116743 : Forces 13 101 11 [1,10,3,0,5,8,7,0,9,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step116744 : Forces 13 101 11 [1,0,3,10,5,8,7,0,9,0,2,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step116745 : Forces 13 101 11 [1,0,3,0,5,8,7,10,9,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116746 : Forces 13 101 11 [1,0,3,0,5,8,7,0,9,10,2,4] [] Required := by
  refine priced 10 [(1,p 0x13250710830b1483122082),(1,p 0x13250710830b14830e1882)] ?_
  decide +kernel

theorem step63013 : Forces 13 101 10 [1,0,3,0,5,8,7,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116743⟩, True.intro⟩, step116744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116745⟩, True.intro⟩, step116746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63014 : Forces 13 101 10 [1,0,3,0,5,8,7,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29571 : Forces 13 101 9 [1,0,3,0,5,8,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63010⟩, True.intro⟩, step63011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63012⟩, step63013⟩, step63014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63015 : Forces 13 101 10 [1,0,3,0,5,0,7,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step186405 : Forces 13 101 12 [1,9,3,0,5,0,7,8,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186406 : Forces 13 101 12 [1,9,3,11,5,0,7,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step186407 : Forces 13 101 12 [1,9,3,0,5,11,7,8,0,0,2,4] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step409817 : Forces 13 101 15 [1,9,3,0,5,0,7,8,11,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409818 : Forces 13 101 15 [1,9,3,14,5,0,7,8,11,0,2,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step409819 : Forces 13 101 15 [1,9,3,0,5,14,7,8,11,0,2,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step449472 : Forces 13 101 18 [1,9,3,0,5,0,7,8,11,14,2,4] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449473 : Forces 13 101 18 [1,9,3,17,5,0,7,8,11,14,2,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step450561 : Forces 13 101 19 [1,9,3,0,5,17,7,8,11,14,2,4] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450562 : Forces 13 101 19 [1,9,3,18,5,17,7,8,11,14,2,4] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step449474 : Forces 13 101 18 [1,9,3,0,5,17,7,8,11,14,2,4] [] Required := by
  refine splitGap ?_ step450561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445378 : Forces 13 101 17 [1,9,3,0,5,0,7,8,11,14,2,4] [] Required := by
  refine splitGap ?_ step449472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449473⟩, True.intro⟩, step449474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434741 : Forces 13 101 16 [1,9,3,0,5,0,7,8,11,14,2,4] [] Required := by
  refine advance 9 11 ?_ step445378
  decide +kernel

theorem step409820 : Forces 13 101 15 [1,9,3,0,5,0,7,8,11,14,2,4] [] Required := by
  refine advance 6 8 ?_ step434741
  decide +kernel

theorem step360989 : Forces 13 101 14 [1,9,3,0,5,0,7,8,11,0,2,4] [] Required := by
  refine splitGap ?_ step409817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409818⟩, True.intro⟩, step409819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274937 : Forces 13 101 13 [1,9,3,0,5,0,7,8,11,0,2,4] [] Required := by
  refine advance 0 3 ?_ step360989
  decide +kernel

theorem step186408 : Forces 13 101 12 [1,9,3,0,5,0,7,8,11,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274937
  decide +kernel

theorem step186409 : Forces 13 101 12 [1,9,3,0,5,0,7,8,0,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116747 : Forces 13 101 11 [1,9,3,0,5,0,7,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step186405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186406⟩, True.intro⟩, step186407⟩, True.intro⟩, True.intro⟩, step186408⟩, step186409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63016 : Forces 13 101 10 [1,9,3,0,5,0,7,8,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116747
  decide +kernel

theorem step63017 : Forces 13 101 10 [1,0,3,9,5,0,7,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63018 : Forces 13 101 10 [1,0,3,0,5,9,7,8,0,0,2,4] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a05a4e25261292911c831a3082),(454,p 0x657252812938b14830e1882),(455,p 0xca64a5014840e1882),(454,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step63019 : Forces 13 101 10 [1,0,3,0,5,0,7,8,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63020 : Forces 13 101 10 [1,0,3,0,5,0,7,8,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29572 : Forces 13 101 9 [1,0,3,0,5,0,7,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63016⟩, True.intro⟩, step63017⟩, True.intro⟩, step63018⟩, True.intro⟩, True.intro⟩, step63019⟩, step63020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63021 : Forces 13 101 10 [1,0,3,0,5,0,7,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186410 : Forces 13 101 12 [1,9,3,0,5,0,7,0,8,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186411 : Forces 13 101 12 [1,9,3,11,5,0,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step409821 : Forces 13 101 15 [1,9,3,0,5,11,7,0,8,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409822 : Forces 13 101 15 [1,9,3,14,5,11,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434742 : Forces 13 101 16 [1,9,3,0,5,11,7,14,8,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434743 : Forces 13 101 16 [1,9,3,15,5,11,7,14,8,0,2,4] [] Required := by
  refine collision 1 5 5 8 32 ?_
  decide +kernel

theorem step434744 : Forces 13 101 16 [1,9,3,0,5,11,7,14,8,15,2,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step409823 : Forces 13 101 15 [1,9,3,0,5,11,7,14,8,0,2,4] [] Required := by
  refine splitGap ?_ step434742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409824 : Forces 13 101 15 [1,9,3,0,5,11,7,0,8,14,2,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step360990 : Forces 13 101 14 [1,9,3,0,5,11,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step409821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409823⟩, True.intro⟩, step409824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274938 : Forces 13 101 13 [1,9,3,0,5,11,7,0,8,0,2,4] [] Required := by
  refine advance 0 3 ?_ step360990
  decide +kernel

theorem step186412 : Forces 13 101 12 [1,9,3,0,5,11,7,0,8,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274938
  decide +kernel

theorem step409825 : Forces 13 101 15 [1,9,3,0,5,0,7,11,8,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409826 : Forces 13 101 15 [1,9,3,14,5,0,7,11,8,0,2,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step409827 : Forces 13 101 15 [1,9,3,0,5,14,7,11,8,0,2,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step409828 : Forces 13 101 15 [1,9,3,0,5,0,7,11,8,14,2,4] [] Required := by
  refine priced 10 [(1,p 0x44731458a41842082102),(1,p 0x111cc5162906)] ?_
  decide +kernel

theorem step360991 : Forces 13 101 14 [1,9,3,0,5,0,7,11,8,0,2,4] [] Required := by
  refine splitGap ?_ step409825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409826⟩, True.intro⟩, step409827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274939 : Forces 13 101 13 [1,9,3,0,5,0,7,11,8,0,2,4] [] Required := by
  refine advance 0 3 ?_ step360991
  decide +kernel

theorem step186413 : Forces 13 101 12 [1,9,3,0,5,0,7,11,8,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274939
  decide +kernel

theorem step186414 : Forces 13 101 12 [1,9,3,0,5,0,7,0,8,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116748 : Forces 13 101 11 [1,9,3,0,5,0,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step186410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186411⟩, True.intro⟩, step186412⟩, True.intro⟩, step186413⟩, True.intro⟩, step186414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63022 : Forces 13 101 10 [1,9,3,0,5,0,7,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116748
  decide +kernel

theorem step63023 : Forces 13 101 10 [1,0,3,9,5,0,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step116749 : Forces 13 101 11 [1,0,3,0,5,9,7,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116750 : Forces 13 101 11 [1,10,3,0,5,9,7,0,8,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step116751 : Forces 13 101 11 [1,0,3,10,5,9,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116752 : Forces 13 101 11 [1,0,3,0,5,9,7,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116753 : Forces 13 101 11 [1,0,3,0,5,9,7,0,8,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step63024 : Forces 13 101 10 [1,0,3,0,5,9,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step116749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116750⟩, True.intro⟩, step116751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116752⟩, True.intro⟩, step116753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63025 : Forces 13 101 10 [1,0,3,0,5,0,7,9,8,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63026 : Forces 13 101 10 [1,0,3,0,5,0,7,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29573 : Forces 13 101 9 [1,0,3,0,5,0,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63022⟩, True.intro⟩, step63023⟩, True.intro⟩, step63024⟩, True.intro⟩, step63025⟩, True.intro⟩, step63026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29574 : Forces 13 101 9 [1,0,3,0,5,0,7,0,0,8,2,4] [] Required := by
  refine priced 4 [(1,p 0x174c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step13617 : Forces 13 101 8 [1,0,3,0,5,0,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29569⟩, True.intro⟩, step29570⟩, True.intro⟩, step29571⟩, True.intro⟩, step29572⟩, step29573⟩, step29574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29575 : Forces 13 101 9 [1,0,3,0,5,0,0,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step116754 : Forces 13 101 11 [1,8,3,0,5,0,0,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step116755 : Forces 13 101 11 [1,8,3,10,5,0,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step116756 : Forces 13 101 11 [1,8,3,0,5,10,0,7,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x1964a4a0990730839468c41852082902),(3,p 0x5494a439ce)] ?_
  decide +kernel

theorem step360992 : Forces 13 101 14 [1,8,3,0,5,0,10,7,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step360993 : Forces 13 101 14 [1,8,3,13,5,0,10,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step360994 : Forces 13 101 14 [1,8,3,0,5,13,10,7,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x6532528162106)] ?_
  decide +kernel

theorem step409829 : Forces 13 101 15 [1,8,3,0,5,0,10,7,13,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409830 : Forces 13 101 15 [1,8,3,14,5,0,10,7,13,0,2,4] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step434745 : Forces 13 101 16 [1,8,3,0,5,14,10,7,13,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434746 : Forces 13 101 16 [1,8,3,15,5,14,10,7,13,0,2,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step434747 : Forces 13 101 16 [1,8,3,0,5,14,10,7,13,15,2,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step409831 : Forces 13 101 15 [1,8,3,0,5,14,10,7,13,0,2,4] [] Required := by
  refine splitGap ?_ step434745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409832 : Forces 13 101 15 [1,8,3,0,5,0,10,7,13,14,2,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step360995 : Forces 13 101 14 [1,8,3,0,5,0,10,7,13,0,2,4] [] Required := by
  refine splitGap ?_ step409829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409830⟩, True.intro⟩, step409831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360996 : Forces 13 101 14 [1,8,3,0,5,0,10,7,0,13,2,4] [] Required := by
  refine priced 3 [(1,p 0x992940d18c5162106)] ?_
  decide +kernel

theorem step274940 : Forces 13 101 13 [1,8,3,0,5,0,10,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step360992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360993⟩, True.intro⟩, step360994⟩, True.intro⟩, True.intro⟩, step360995⟩, step360996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186415 : Forces 13 101 12 [1,8,3,0,5,0,10,7,0,0,2,4] [] Required := by
  refine advance 0 3 ?_ step274940
  decide +kernel

theorem step116757 : Forces 13 101 11 [1,8,3,0,5,0,10,7,0,0,2,4] [] Required := by
  refine advance 1 3 ?_ step186415
  decide +kernel

theorem step116758 : Forces 13 101 11 [1,8,3,0,5,0,0,7,10,0,2,4] [] Required := by
  refine priced 10000 [(1111,p 0x19314916a41344731468a41852082902),(556,p 0x2d4a1e318c),(2777,p 0x1e318c)] ?_
  decide +kernel

theorem step116759 : Forces 13 101 11 [1,8,3,0,5,0,0,7,0,10,2,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step63027 : Forces 13 101 10 [1,8,3,0,5,0,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step116754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116755⟩, True.intro⟩, step116756⟩, step116757⟩, True.intro⟩, step116758⟩, step116759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29576 : Forces 13 101 9 [1,8,3,0,5,0,0,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63027
  decide +kernel

theorem step29577 : Forces 13 101 9 [1,0,3,8,5,0,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step63028 : Forces 13 101 10 [1,0,3,0,5,8,0,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63029 : Forces 13 101 10 [1,9,3,0,5,8,0,7,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step63030 : Forces 13 101 10 [1,0,3,9,5,8,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63031 : Forces 13 101 10 [1,0,3,0,5,8,9,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63032 : Forces 13 101 10 [1,0,3,0,5,8,0,7,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63033 : Forces 13 101 10 [1,0,3,0,5,8,0,7,0,9,2,4] [] Required := by
  refine priced 9999 [(283,p 0xc98941320e610728d1883162882),(283,p 0xc98941320e610728d1883122082),(1132,p 0xb92941120e60e728b14830e1882),(377,p 0x94a439ce10840e1882)] ?_
  decide +kernel

theorem step29578 : Forces 13 101 9 [1,0,3,0,5,8,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63029⟩, True.intro⟩, step63030⟩, True.intro⟩, True.intro⟩, step63031⟩, True.intro⟩, step63032⟩, step63033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63034 : Forces 13 101 10 [1,0,3,0,5,0,8,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step186416 : Forces 13 101 12 [1,9,3,0,5,0,8,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186417 : Forces 13 101 12 [1,9,3,11,5,0,8,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step186418 : Forces 13 101 12 [1,9,3,0,5,11,8,7,0,0,2,4] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step409833 : Forces 13 101 15 [1,9,3,0,5,0,8,7,11,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409834 : Forces 13 101 15 [1,9,3,14,5,0,8,7,11,0,2,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step445379 : Forces 13 101 17 [1,9,3,0,5,14,8,7,11,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445380 : Forces 13 101 17 [1,9,3,16,5,14,8,7,11,0,2,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step445381 : Forces 13 101 17 [1,9,3,0,5,14,8,7,11,16,2,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step434748 : Forces 13 101 16 [1,9,3,0,5,14,8,7,11,0,2,4] [] Required := by
  refine splitGap ?_ step445379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409835 : Forces 13 101 15 [1,9,3,0,5,14,8,7,11,0,2,4] [] Required := by
  refine advance 6 8 ?_ step434748
  decide +kernel

theorem step409836 : Forces 13 101 15 [1,9,3,0,5,0,8,7,11,14,2,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step360997 : Forces 13 101 14 [1,9,3,0,5,0,8,7,11,0,2,4] [] Required := by
  refine splitGap ?_ step409833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409834⟩, True.intro⟩, step409835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274941 : Forces 13 101 13 [1,9,3,0,5,0,8,7,11,0,2,4] [] Required := by
  refine advance 0 3 ?_ step360997
  decide +kernel

theorem step186419 : Forces 13 101 12 [1,9,3,0,5,0,8,7,11,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274941
  decide +kernel

theorem step186420 : Forces 13 101 12 [1,9,3,0,5,0,8,7,0,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116760 : Forces 13 101 11 [1,9,3,0,5,0,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186417⟩, True.intro⟩, step186418⟩, True.intro⟩, True.intro⟩, step186419⟩, step186420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63035 : Forces 13 101 10 [1,9,3,0,5,0,8,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116760
  decide +kernel

theorem step63036 : Forces 13 101 10 [1,0,3,9,5,0,8,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63037 : Forces 13 101 10 [1,0,3,0,5,9,8,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63038 : Forces 13 101 10 [1,0,3,0,5,0,8,7,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63039 : Forces 13 101 10 [1,0,3,0,5,0,8,7,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step29579 : Forces 13 101 9 [1,0,3,0,5,0,8,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63035⟩, True.intro⟩, step63036⟩, True.intro⟩, step63037⟩, True.intro⟩, True.intro⟩, step63038⟩, step63039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29580 : Forces 13 101 9 [1,0,3,0,5,0,0,7,8,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29581 : Forces 13 101 9 [1,0,3,0,5,0,0,7,0,8,2,4] [] Required := by
  refine priced 10000 [(313,p 0x1931282e890628d1883162882),(312,p 0x19312826890628d1883162882),(833,p 0x1725282288e628b14830e1882),(417,p 0x94a489a318a10840e1882)] ?_
  decide +kernel

theorem step13618 : Forces 13 101 8 [1,0,3,0,5,0,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29576⟩, True.intro⟩, step29577⟩, True.intro⟩, step29578⟩, step29579⟩, True.intro⟩, step29580⟩, step29581⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
