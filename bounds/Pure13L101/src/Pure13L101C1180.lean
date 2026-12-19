import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36460 : Forces 13 101 9 [1,0,5,0,3,7,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step36461 : Forces 13 101 9 [1,8,5,0,3,7,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(385,p 0x32cb2990730839478c41862083102),(384,p 0x32caa990730839478c41862083102),(3846,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step36462 : Forces 13 101 9 [1,0,5,8,3,7,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step77041 : Forces 13 101 10 [1,0,5,0,3,7,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step77042 : Forces 13 101 10 [1,9,5,0,3,7,8,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step77043 : Forces 13 101 10 [1,0,5,9,3,7,8,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step77044 : Forces 13 101 10 [1,0,5,0,3,7,8,9,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step213720 : Forces 13 101 12 [1,0,5,0,3,7,8,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step379039 : Forces 13 101 14 [1,11,5,0,3,7,8,0,9,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379040 : Forces 13 101 14 [1,11,5,13,3,7,8,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step419472 : Forces 13 101 15 [1,11,5,0,3,7,8,13,9,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419473 : Forces 13 101 15 [1,11,5,14,3,7,8,13,9,0,4,2] [] Required := by
  refine collision 2 5 7 9 22 ?_
  decide +kernel

theorem step419474 : Forces 13 101 15 [1,11,5,0,3,7,8,13,9,14,4,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step379041 : Forces 13 101 14 [1,11,5,0,3,7,8,13,9,0,4,2] [] Required := by
  refine splitGap ?_ step419472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379042 : Forces 13 101 14 [1,11,5,0,3,7,8,0,9,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306311 : Forces 13 101 13 [1,11,5,0,3,7,8,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step379039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379041⟩, True.intro⟩, step379042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213721 : Forces 13 101 12 [1,11,5,0,3,7,8,0,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step306311
  decide +kernel

theorem step213722 : Forces 13 101 12 [1,0,5,11,3,7,8,0,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step213723 : Forces 13 101 12 [1,0,5,0,3,7,8,11,9,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x326292314814a38f1c83162882),(909,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step213724 : Forces 13 101 12 [1,0,5,0,3,7,8,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step137117 : Forces 13 101 11 [1,0,5,0,3,7,8,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step213720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213721⟩, True.intro⟩, step213722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213723⟩, True.intro⟩, step213724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77045 : Forces 13 101 10 [1,0,5,0,3,7,8,0,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137117
  decide +kernel

theorem step77046 : Forces 13 101 10 [1,0,5,0,3,7,8,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step36463 : Forces 13 101 9 [1,0,5,0,3,7,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step77041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77042⟩, True.intro⟩, step77043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77044⟩, step77045⟩, step77046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77047 : Forces 13 101 10 [1,0,5,0,3,7,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step77048 : Forces 13 101 10 [1,9,5,0,3,7,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step77049 : Forces 13 101 10 [1,0,5,9,3,7,0,8,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step213725 : Forces 13 101 12 [1,0,5,0,3,7,9,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step213726 : Forces 13 101 12 [1,11,5,0,3,7,9,8,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step213727 : Forces 13 101 12 [1,0,5,11,3,7,9,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step213728 : Forces 13 101 12 [1,0,5,0,3,7,9,8,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step213729 : Forces 13 101 12 [1,0,5,0,3,7,9,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step137118 : Forces 13 101 11 [1,0,5,0,3,7,9,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step213725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213726⟩, True.intro⟩, step213727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213728⟩, step213729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77050 : Forces 13 101 10 [1,0,5,0,3,7,9,8,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137118
  decide +kernel

theorem step213730 : Forces 13 101 12 [1,0,5,0,3,7,0,8,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step213731 : Forces 13 101 12 [1,11,5,0,3,7,0,8,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step213732 : Forces 13 101 12 [1,0,5,11,3,7,0,8,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step213733 : Forces 13 101 12 [1,0,5,0,3,7,11,8,9,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x326292314814a38f1883162882),(370,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step213734 : Forces 13 101 12 [1,0,5,0,3,7,0,8,9,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137119 : Forces 13 101 11 [1,0,5,0,3,7,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step213730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213731⟩, True.intro⟩, step213732⟩, True.intro⟩, True.intro⟩, step213733⟩, True.intro⟩, True.intro⟩, step213734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77051 : Forces 13 101 10 [1,0,5,0,3,7,0,8,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137119
  decide +kernel

theorem step213735 : Forces 13 101 12 [1,0,5,0,3,7,0,8,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step213736 : Forces 13 101 12 [1,11,5,0,3,7,0,8,0,9,4,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step213737 : Forces 13 101 12 [1,0,5,11,3,7,0,8,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step213738 : Forces 13 101 12 [1,0,5,0,3,7,11,8,0,9,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step213739 : Forces 13 101 12 [1,0,5,0,3,7,0,8,11,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137120 : Forces 13 101 11 [1,0,5,0,3,7,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step213735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213736⟩, True.intro⟩, step213737⟩, True.intro⟩, True.intro⟩, step213738⟩, True.intro⟩, step213739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77052 : Forces 13 101 10 [1,0,5,0,3,7,0,8,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step137120
  decide +kernel

theorem step36464 : Forces 13 101 9 [1,0,5,0,3,7,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step77047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77048⟩, True.intro⟩, step77049⟩, True.intro⟩, True.intro⟩, step77050⟩, True.intro⟩, step77051⟩, step77052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77053 : Forces 13 101 10 [1,0,5,0,3,7,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step77054 : Forces 13 101 10 [1,9,5,0,3,7,0,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step77055 : Forces 13 101 10 [1,0,5,9,3,7,0,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step213740 : Forces 13 101 12 [1,0,5,0,3,7,9,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step213741 : Forces 13 101 12 [1,11,5,0,3,7,9,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step213742 : Forces 13 101 12 [1,0,5,11,3,7,9,0,8,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step213743 : Forces 13 101 12 [1,0,5,0,3,7,9,11,8,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step213744 : Forces 13 101 12 [1,0,5,0,3,7,9,0,8,11,4,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step137121 : Forces 13 101 11 [1,0,5,0,3,7,9,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step213740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213741⟩, True.intro⟩, step213742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213743⟩, True.intro⟩, step213744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77056 : Forces 13 101 10 [1,0,5,0,3,7,9,0,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137121
  decide +kernel

theorem step213745 : Forces 13 101 12 [1,0,5,0,3,7,0,9,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step213746 : Forces 13 101 12 [1,11,5,0,3,7,0,9,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step213747 : Forces 13 101 12 [1,0,5,11,3,7,0,9,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step213748 : Forces 13 101 12 [1,0,5,0,3,7,11,9,8,0,4,2] [] Required := by
  refine priced 10001 [(741,p 0x326292314814a38f1883162882),(370,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step213749 : Forces 13 101 12 [1,0,5,0,3,7,0,9,8,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step137122 : Forces 13 101 11 [1,0,5,0,3,7,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step213745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213746⟩, True.intro⟩, step213747⟩, True.intro⟩, True.intro⟩, step213748⟩, True.intro⟩, True.intro⟩, step213749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77057 : Forces 13 101 10 [1,0,5,0,3,7,0,9,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step137122
  decide +kernel

theorem step77058 : Forces 13 101 10 [1,0,5,0,3,7,0,0,8,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36465 : Forces 13 101 9 [1,0,5,0,3,7,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step77053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77054⟩, True.intro⟩, step77055⟩, True.intro⟩, True.intro⟩, step77056⟩, step77057⟩, True.intro⟩, step77058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77059 : Forces 13 101 10 [1,0,5,0,3,7,0,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step77060 : Forces 13 101 10 [1,9,5,0,3,7,0,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step77061 : Forces 13 101 10 [1,0,5,9,3,7,0,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step77062 : Forces 13 101 10 [1,0,5,0,3,7,9,0,0,8,4,2] [] Required := by
  refine priced 20 [(1,p 0xca6420e210610828d14830e1882),(1,p 0xca6420e210610828b14830e1882),(1,p 0xba6420e210610828b14830e1882),(1,p 0x2e990838b14830e1882),(1,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step213750 : Forces 13 101 12 [1,0,5,0,3,7,0,9,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step213751 : Forces 13 101 12 [1,11,5,0,3,7,0,9,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step213752 : Forces 13 101 12 [1,0,5,11,3,7,0,9,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step213753 : Forces 13 101 12 [1,0,5,0,3,7,11,9,0,8,4,2] [] Required := by
  refine priced 10001 [(938,p 0xc94940d14830e1882),(937,p 0xb92940d14830e1882),(625,p 0x4a5210840e1882)] ?_
  decide +kernel

theorem step213754 : Forces 13 101 12 [1,0,5,0,3,7,0,9,11,8,4,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step137123 : Forces 13 101 11 [1,0,5,0,3,7,0,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step213750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step213751⟩, True.intro⟩, step213752⟩, True.intro⟩, True.intro⟩, step213753⟩, True.intro⟩, step213754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77063 : Forces 13 101 10 [1,0,5,0,3,7,0,9,0,8,4,2] [] Required := by
  refine advance 4 6 ?_ step137123
  decide +kernel

theorem step77064 : Forces 13 101 10 [1,0,5,0,3,7,0,0,9,8,4,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36466 : Forces 13 101 9 [1,0,5,0,3,7,0,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step77059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77060⟩, True.intro⟩, step77061⟩, True.intro⟩, True.intro⟩, step77062⟩, step77063⟩, step77064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16367 : Forces 13 101 8 [1,0,5,0,3,7,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step36460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36461⟩, True.intro⟩, step36462⟩, True.intro⟩, True.intro⟩, step36463⟩, step36464⟩, step36465⟩, step36466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36467 : Forces 13 101 9 [1,0,5,0,3,0,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step137124 : Forces 13 101 11 [1,8,5,0,3,0,7,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step137125 : Forces 13 101 11 [1,8,5,10,3,0,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step137126 : Forces 13 101 11 [1,8,5,0,3,10,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step213755 : Forces 13 101 12 [1,8,5,0,3,0,7,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213756 : Forces 13 101 12 [1,8,5,11,3,0,7,10,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213757 : Forces 13 101 12 [1,8,5,0,3,11,7,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306312 : Forces 13 101 13 [1,8,5,0,3,0,7,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306313 : Forces 13 101 13 [1,8,5,12,3,0,7,10,11,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446961 : Forces 13 101 17 [1,8,5,0,3,12,7,10,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446962 : Forces 13 101 17 [1,8,5,16,3,12,7,10,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step446963 : Forces 13 101 17 [1,8,5,0,3,12,7,10,11,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step439063 : Forces 13 101 16 [1,8,5,0,3,12,7,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step446961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419475 : Forces 13 101 15 [1,8,5,0,3,12,7,10,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step439063
  decide +kernel

theorem step379043 : Forces 13 101 14 [1,8,5,0,3,12,7,10,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step419475
  decide +kernel

theorem step306314 : Forces 13 101 13 [1,8,5,0,3,12,7,10,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step379043
  decide +kernel

theorem step439064 : Forces 13 101 16 [1,8,5,0,3,0,7,10,11,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step439065 : Forces 13 101 16 [1,8,5,15,3,0,7,10,11,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step439066 : Forces 13 101 16 [1,8,5,0,3,15,7,10,11,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step419476 : Forces 13 101 15 [1,8,5,0,3,0,7,10,11,12,4,2] [] Required := by
  refine splitGap ?_ step439064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439065⟩, True.intro⟩, step439066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379044 : Forces 13 101 14 [1,8,5,0,3,0,7,10,11,12,4,2] [] Required := by
  refine advance 0 3 ?_ step419476
  decide +kernel

theorem step306315 : Forces 13 101 13 [1,8,5,0,3,0,7,10,11,12,4,2] [] Required := by
  refine advance 1 3 ?_ step379044
  decide +kernel

theorem step213758 : Forces 13 101 12 [1,8,5,0,3,0,7,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step306312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306313⟩, True.intro⟩, step306314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213759 : Forces 13 101 12 [1,8,5,0,3,0,7,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step137127 : Forces 13 101 11 [1,8,5,0,3,0,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step213755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213756⟩, True.intro⟩, step213757⟩, True.intro⟩, True.intro⟩, step213758⟩, step213759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213760 : Forces 13 101 12 [1,8,5,0,3,0,7,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213761 : Forces 13 101 12 [1,8,5,11,3,0,7,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213762 : Forces 13 101 12 [1,8,5,0,3,11,7,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step306316 : Forces 13 101 13 [1,8,5,0,3,0,7,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306317 : Forces 13 101 13 [1,8,5,12,3,0,7,11,10,0,4,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446964 : Forces 13 101 17 [1,8,5,0,3,12,7,11,10,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446965 : Forces 13 101 17 [1,8,5,16,3,12,7,11,10,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step446966 : Forces 13 101 17 [1,8,5,0,3,12,7,11,10,16,4,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step439067 : Forces 13 101 16 [1,8,5,0,3,12,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step446964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419477 : Forces 13 101 15 [1,8,5,0,3,12,7,11,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step439067
  decide +kernel

theorem step379045 : Forces 13 101 14 [1,8,5,0,3,12,7,11,10,0,4,2] [] Required := by
  refine advance 0 3 ?_ step419477
  decide +kernel

theorem step306318 : Forces 13 101 13 [1,8,5,0,3,12,7,11,10,0,4,2] [] Required := by
  refine advance 1 3 ?_ step379045
  decide +kernel

theorem step306319 : Forces 13 101 13 [1,8,5,0,3,0,7,11,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step213763 : Forces 13 101 12 [1,8,5,0,3,0,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step306316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306317⟩, True.intro⟩, step306318⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213764 : Forces 13 101 12 [1,8,5,0,3,0,7,0,10,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step137128 : Forces 13 101 11 [1,8,5,0,3,0,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step213760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213761⟩, True.intro⟩, step213762⟩, True.intro⟩, step213763⟩, True.intro⟩, step213764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137129 : Forces 13 101 11 [1,8,5,0,3,0,7,0,0,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step77065 : Forces 13 101 10 [1,8,5,0,3,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step137124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137125⟩, True.intro⟩, step137126⟩, True.intro⟩, step137127⟩, step137128⟩, step137129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36468 : Forces 13 101 9 [1,8,5,0,3,0,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step77065
  decide +kernel

theorem step36469 : Forces 13 101 9 [1,0,5,8,3,0,7,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step77066 : Forces 13 101 10 [1,0,5,0,3,8,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step77067 : Forces 13 101 10 [1,9,5,0,3,8,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step77068 : Forces 13 101 10 [1,0,5,9,3,8,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step77069 : Forces 13 101 10 [1,0,5,0,3,8,7,9,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step137130 : Forces 13 101 11 [1,0,5,0,3,8,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137131 : Forces 13 101 11 [1,10,5,0,3,8,7,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step137132 : Forces 13 101 11 [1,0,5,10,3,8,7,0,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step137133 : Forces 13 101 11 [1,0,5,0,3,8,7,10,9,0,4,2] [] Required := by
  refine priced 10000 [(119,p 0x326292314814a3911c831a3082),(357,p 0x326292314814a38f1c83162882),(1310,p 0xc94a48b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step137134 : Forces 13 101 11 [1,0,5,0,3,8,7,0,9,10,4,2] [] Required := by
  refine priced 16 [(2,p 0x26420e210610828d14830e1882),(2,p 0x890838b10830e1882),(2,p 0x4210)] ?_
  decide +kernel

theorem step77070 : Forces 13 101 10 [1,0,5,0,3,8,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step137130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137131⟩, True.intro⟩, step137132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137133⟩, True.intro⟩, step137134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77071 : Forces 13 101 10 [1,0,5,0,3,8,7,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step36470 : Forces 13 101 9 [1,0,5,0,3,8,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step77066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77067⟩, True.intro⟩, step77068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77069⟩, step77070⟩, step77071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77072 : Forces 13 101 10 [1,0,5,0,3,0,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step77073 : Forces 13 101 10 [1,9,5,0,3,0,7,8,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step77074 : Forces 13 101 10 [1,0,5,9,3,0,7,8,0,0,4,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step77075 : Forces 13 101 10 [1,0,5,0,3,9,7,8,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x655252812938d14830e1882),(1,p 0x655252812938b10830e1882)] ?_
  decide +kernel

theorem step137135 : Forces 13 101 11 [1,0,5,0,3,0,7,8,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step137136 : Forces 13 101 11 [1,10,5,0,3,0,7,8,9,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step137137 : Forces 13 101 11 [1,0,5,10,3,0,7,8,9,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step137138 : Forces 13 101 11 [1,0,5,0,3,10,7,8,9,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step137139 : Forces 13 101 11 [1,0,5,0,3,0,7,8,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step77076 : Forces 13 101 10 [1,0,5,0,3,0,7,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step137135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137136⟩, True.intro⟩, step137137⟩, True.intro⟩, step137138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77077 : Forces 13 101 10 [1,0,5,0,3,0,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step36471 : Forces 13 101 9 [1,0,5,0,3,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step77072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77073⟩, True.intro⟩, step77074⟩, True.intro⟩, step77075⟩, True.intro⟩, True.intro⟩, step77076⟩, step77077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77078 : Forces 13 101 10 [1,0,5,0,3,0,7,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213765 : Forces 13 101 12 [1,9,5,0,3,0,7,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213766 : Forces 13 101 12 [1,9,5,11,3,0,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213767 : Forces 13 101 12 [1,9,5,0,3,11,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step306320 : Forces 13 101 13 [1,9,5,0,3,0,7,11,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306321 : Forces 13 101 13 [1,9,5,12,3,0,7,11,8,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step306322 : Forces 13 101 13 [1,9,5,0,3,12,7,11,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step306323 : Forces 13 101 13 [1,9,5,0,3,0,7,11,8,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step213768 : Forces 13 101 12 [1,9,5,0,3,0,7,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step306320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306321⟩, True.intro⟩, step306322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213769 : Forces 13 101 12 [1,9,5,0,3,0,7,0,8,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step137140 : Forces 13 101 11 [1,9,5,0,3,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step213765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213766⟩, True.intro⟩, step213767⟩, True.intro⟩, step213768⟩, True.intro⟩, step213769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77079 : Forces 13 101 10 [1,9,5,0,3,0,7,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step137140
  decide +kernel

theorem step77080 : Forces 13 101 10 [1,0,5,9,3,0,7,0,8,0,4,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step137141 : Forces 13 101 11 [1,0,5,0,3,9,7,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step137142 : Forces 13 101 11 [1,10,5,0,3,9,7,0,8,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step137143 : Forces 13 101 11 [1,0,5,10,3,9,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step137144 : Forces 13 101 11 [1,0,5,0,3,9,7,10,8,0,4,2] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a38f1c83162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step137145 : Forces 13 101 11 [1,0,5,0,3,9,7,0,8,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step77081 : Forces 13 101 10 [1,0,5,0,3,9,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step137141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137142⟩, True.intro⟩, step137143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137144⟩, True.intro⟩, step137145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137146 : Forces 13 101 11 [1,0,5,0,3,0,7,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step137147 : Forces 13 101 11 [1,10,5,0,3,0,7,9,8,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137148 : Forces 13 101 11 [1,0,5,10,3,0,7,9,8,0,4,2] [] Required := by
  refine priced 10001 [(577,p 0xc98a48c520528e4c831439881cc3162882),(192,p 0x326292294822398a18c4162882),(289,p 0x19314922398a18c4162882),(192,p 0xc98a48f1cc5162882)] ?_
  decide +kernel

theorem step137149 : Forces 13 101 11 [1,0,5,0,3,10,7,9,8,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step137150 : Forces 13 101 11 [1,0,5,0,3,0,7,9,8,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step77082 : Forces 13 101 10 [1,0,5,0,3,0,7,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step137146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137147⟩, True.intro⟩, step137148⟩, True.intro⟩, step137149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77083 : Forces 13 101 10 [1,0,5,0,3,0,7,0,8,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36472 : Forces 13 101 9 [1,0,5,0,3,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step77078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77079⟩, True.intro⟩, step77080⟩, True.intro⟩, step77081⟩, True.intro⟩, step77082⟩, True.intro⟩, step77083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77084 : Forces 13 101 10 [1,0,5,0,3,0,7,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step77085 : Forces 13 101 10 [1,9,5,0,3,0,7,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step77086 : Forces 13 101 10 [1,0,5,9,3,0,7,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step77087 : Forces 13 101 10 [1,0,5,0,3,9,7,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step137151 : Forces 13 101 11 [1,0,5,0,3,0,7,9,0,8,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step137152 : Forces 13 101 11 [1,10,5,0,3,0,7,9,0,8,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step137153 : Forces 13 101 11 [1,0,5,10,3,0,7,9,0,8,4,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0524e448314398818c3162882),(500,p 0x29291e398a18c40e1882),(667,p 0x25290a1082)] ?_
  decide +kernel

theorem step137154 : Forces 13 101 11 [1,0,5,0,3,10,7,9,0,8,4,2] [] Required := by
  refine priced 10000 [(714,p 0x19292812938d14830e1882),(1607,p 0xa92940b14830e1882),(179,p 0x25290e1882)] ?_
  decide +kernel

theorem step137155 : Forces 13 101 11 [1,0,5,0,3,0,7,9,10,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step77088 : Forces 13 101 10 [1,0,5,0,3,0,7,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step137151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137152⟩, True.intro⟩, step137153⟩, True.intro⟩, step137154⟩, True.intro⟩, True.intro⟩, step137155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77089 : Forces 13 101 10 [1,0,5,0,3,0,7,0,9,8,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36473 : Forces 13 101 9 [1,0,5,0,3,0,7,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step77084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77085⟩, True.intro⟩, step77086⟩, True.intro⟩, step77087⟩, True.intro⟩, step77088⟩, step77089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16368 : Forces 13 101 8 [1,0,5,0,3,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step36467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36468⟩, True.intro⟩, step36469⟩, True.intro⟩, step36470⟩, True.intro⟩, step36471⟩, step36472⟩, step36473⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
