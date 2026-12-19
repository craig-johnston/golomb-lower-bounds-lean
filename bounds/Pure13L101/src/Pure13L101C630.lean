import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30301 : Forces 13 101 9 [1,0,4,0,6,7,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step30302 : Forces 13 101 9 [1,8,4,0,6,7,0,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step30303 : Forces 13 101 9 [1,0,4,8,6,7,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step64134 : Forces 13 101 10 [1,0,4,0,6,7,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64135 : Forces 13 101 10 [1,9,4,0,6,7,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64136 : Forces 13 101 10 [1,0,4,9,6,7,8,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step118288 : Forces 13 101 11 [1,0,4,0,6,7,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118289 : Forces 13 101 11 [1,10,4,0,6,7,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118290 : Forces 13 101 11 [1,0,4,10,6,7,8,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step188539 : Forces 13 101 12 [1,0,4,0,6,7,8,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188540 : Forces 13 101 12 [1,11,4,0,6,7,8,9,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188541 : Forces 13 101 12 [1,0,4,11,6,7,8,9,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188542 : Forces 13 101 12 [1,0,4,0,6,7,8,9,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step118291 : Forces 13 101 11 [1,0,4,0,6,7,8,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step188539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188540⟩, True.intro⟩, step188541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118292 : Forces 13 101 11 [1,0,4,0,6,7,8,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64137 : Forces 13 101 10 [1,0,4,0,6,7,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118289⟩, True.intro⟩, step118290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118291⟩, step118292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118293 : Forces 13 101 11 [1,0,4,0,6,7,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118294 : Forces 13 101 11 [1,10,4,0,6,7,8,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118295 : Forces 13 101 11 [1,0,4,10,6,7,8,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step188543 : Forces 13 101 12 [1,0,4,0,6,7,8,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188544 : Forces 13 101 12 [1,11,4,0,6,7,8,10,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188545 : Forces 13 101 12 [1,0,4,11,6,7,8,10,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step188546 : Forces 13 101 12 [1,0,4,0,6,7,8,10,9,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step118296 : Forces 13 101 11 [1,0,4,0,6,7,8,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step188543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188544⟩, True.intro⟩, step188545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118297 : Forces 13 101 11 [1,0,4,0,6,7,8,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64138 : Forces 13 101 10 [1,0,4,0,6,7,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118294⟩, True.intro⟩, step118295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118296⟩, True.intro⟩, step118297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64139 : Forces 13 101 10 [1,0,4,0,6,7,8,0,0,9,2,3] [] Required := by
  refine priced 10 [(2,p 0x653210710830d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30304 : Forces 13 101 9 [1,0,4,0,6,7,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64135⟩, True.intro⟩, step64136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64137⟩, step64138⟩, step64139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64140 : Forces 13 101 10 [1,0,4,0,6,7,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step64141 : Forces 13 101 10 [1,9,4,0,6,7,0,8,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64142 : Forces 13 101 10 [1,0,4,9,6,7,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step118298 : Forces 13 101 11 [1,0,4,0,6,7,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118299 : Forces 13 101 11 [1,10,4,0,6,7,9,8,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step118300 : Forces 13 101 11 [1,0,4,10,6,7,9,8,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step188547 : Forces 13 101 12 [1,0,4,0,6,7,9,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188548 : Forces 13 101 12 [1,11,4,0,6,7,9,8,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188549 : Forces 13 101 12 [1,0,4,11,6,7,9,8,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188550 : Forces 13 101 12 [1,0,4,0,6,7,9,8,10,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118301 : Forces 13 101 11 [1,0,4,0,6,7,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step188547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188548⟩, True.intro⟩, step188549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118302 : Forces 13 101 11 [1,0,4,0,6,7,9,8,0,10,2,3] [] Required := by
  refine priced 8 [(1,p 0xc92940d14830e1882),(1,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step64143 : Forces 13 101 10 [1,0,4,0,6,7,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step118298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118299⟩, True.intro⟩, step118300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118301⟩, step118302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118303 : Forces 13 101 11 [1,0,4,0,6,7,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276183 : Forces 13 101 13 [1,10,4,0,6,7,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276184 : Forces 13 101 13 [1,10,4,12,6,7,0,8,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445458 : Forces 13 101 17 [1,10,4,0,6,7,12,8,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445459 : Forces 13 101 17 [1,10,4,16,6,7,12,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step445460 : Forces 13 101 17 [1,10,4,0,6,7,12,8,9,16,2,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step434857 : Forces 13 101 16 [1,10,4,0,6,7,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step445458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410183 : Forces 13 101 15 [1,10,4,0,6,7,12,8,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434857
  decide +kernel

theorem step361539 : Forces 13 101 14 [1,10,4,0,6,7,12,8,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410183
  decide +kernel

theorem step276185 : Forces 13 101 13 [1,10,4,0,6,7,12,8,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361539
  decide +kernel

theorem step276186 : Forces 13 101 13 [1,10,4,0,6,7,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188551 : Forces 13 101 12 [1,10,4,0,6,7,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276184⟩, True.intro⟩, True.intro⟩, step276185⟩, True.intro⟩, True.intro⟩, step276186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118304 : Forces 13 101 11 [1,10,4,0,6,7,0,8,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188551
  decide +kernel

theorem step118305 : Forces 13 101 11 [1,0,4,10,6,7,0,8,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step118306 : Forces 13 101 11 [1,0,4,0,6,7,10,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step118307 : Forces 13 101 11 [1,0,4,0,6,7,0,8,9,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64144 : Forces 13 101 10 [1,0,4,0,6,7,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step118303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118304⟩, True.intro⟩, step118305⟩, True.intro⟩, True.intro⟩, step118306⟩, True.intro⟩, True.intro⟩, step118307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118308 : Forces 13 101 11 [1,0,4,0,6,7,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step118309 : Forces 13 101 11 [1,10,4,0,6,7,0,8,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118310 : Forces 13 101 11 [1,0,4,10,6,7,0,8,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step118311 : Forces 13 101 11 [1,0,4,0,6,7,10,8,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xc92940d14830e1882),(1,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step118312 : Forces 13 101 11 [1,0,4,0,6,7,0,8,10,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64145 : Forces 13 101 10 [1,0,4,0,6,7,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step118308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118309⟩, True.intro⟩, step118310⟩, True.intro⟩, True.intro⟩, step118311⟩, True.intro⟩, step118312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30305 : Forces 13 101 9 [1,0,4,0,6,7,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64141⟩, True.intro⟩, step64142⟩, True.intro⟩, True.intro⟩, step64143⟩, True.intro⟩, step64144⟩, step64145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64146 : Forces 13 101 10 [1,0,4,0,6,7,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step64147 : Forces 13 101 10 [1,9,4,0,6,7,0,0,8,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64148 : Forces 13 101 10 [1,0,4,9,6,7,0,0,8,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step118313 : Forces 13 101 11 [1,0,4,0,6,7,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step276187 : Forces 13 101 13 [1,10,4,0,6,7,9,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276188 : Forces 13 101 13 [1,10,4,12,6,7,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step449488 : Forces 13 101 18 [1,10,4,0,6,7,9,12,8,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449489 : Forces 13 101 18 [1,10,4,17,6,7,9,12,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step449490 : Forces 13 101 18 [1,10,4,0,6,7,9,12,8,17,2,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step445461 : Forces 13 101 17 [1,10,4,0,6,7,9,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step449488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434858 : Forces 13 101 16 [1,10,4,0,6,7,9,12,8,0,2,3] [] Required := by
  refine advance 5 7 ?_ step445461
  decide +kernel

theorem step410184 : Forces 13 101 15 [1,10,4,0,6,7,9,12,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434858
  decide +kernel

theorem step361540 : Forces 13 101 14 [1,10,4,0,6,7,9,12,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410184
  decide +kernel

theorem step276189 : Forces 13 101 13 [1,10,4,0,6,7,9,12,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361540
  decide +kernel

theorem step276190 : Forces 13 101 13 [1,10,4,0,6,7,9,0,8,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step188552 : Forces 13 101 12 [1,10,4,0,6,7,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276189⟩, True.intro⟩, step276190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118314 : Forces 13 101 11 [1,10,4,0,6,7,9,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188552
  decide +kernel

theorem step118315 : Forces 13 101 11 [1,0,4,10,6,7,9,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step188553 : Forces 13 101 12 [1,0,4,0,6,7,9,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188554 : Forces 13 101 12 [1,11,4,0,6,7,9,10,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188555 : Forces 13 101 12 [1,0,4,11,6,7,9,10,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step188556 : Forces 13 101 12 [1,0,4,0,6,7,9,10,8,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118316 : Forces 13 101 11 [1,0,4,0,6,7,9,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step188553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188554⟩, True.intro⟩, step188555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118317 : Forces 13 101 11 [1,0,4,0,6,7,9,0,8,10,2,3] [] Required := by
  refine priced 16 [(1,p 0x324a0e250610828f1c83162882),(2,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step64149 : Forces 13 101 10 [1,0,4,0,6,7,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step118313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118314⟩, True.intro⟩, step118315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118316⟩, True.intro⟩, step118317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118318 : Forces 13 101 11 [1,0,4,0,6,7,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276191 : Forces 13 101 13 [1,10,4,0,6,7,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276192 : Forces 13 101 13 [1,10,4,12,6,7,0,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445462 : Forces 13 101 17 [1,10,4,0,6,7,12,9,8,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445463 : Forces 13 101 17 [1,10,4,16,6,7,12,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step445464 : Forces 13 101 17 [1,10,4,0,6,7,12,9,8,16,2,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step434859 : Forces 13 101 16 [1,10,4,0,6,7,12,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step445462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410185 : Forces 13 101 15 [1,10,4,0,6,7,12,9,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434859
  decide +kernel

theorem step361541 : Forces 13 101 14 [1,10,4,0,6,7,12,9,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410185
  decide +kernel

theorem step276193 : Forces 13 101 13 [1,10,4,0,6,7,12,9,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step361541
  decide +kernel

theorem step276194 : Forces 13 101 13 [1,10,4,0,6,7,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188557 : Forces 13 101 12 [1,10,4,0,6,7,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276192⟩, True.intro⟩, True.intro⟩, step276193⟩, True.intro⟩, True.intro⟩, step276194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118319 : Forces 13 101 11 [1,10,4,0,6,7,0,9,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188557
  decide +kernel

theorem step118320 : Forces 13 101 11 [1,0,4,10,6,7,0,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step118321 : Forces 13 101 11 [1,0,4,0,6,7,10,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step118322 : Forces 13 101 11 [1,0,4,0,6,7,0,9,8,10,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d18830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step64150 : Forces 13 101 10 [1,0,4,0,6,7,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step118318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118319⟩, True.intro⟩, step118320⟩, True.intro⟩, True.intro⟩, step118321⟩, True.intro⟩, True.intro⟩, step118322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64151 : Forces 13 101 10 [1,0,4,0,6,7,0,0,8,9,2,3] [] Required := by
  refine priced 10002 [(536,p 0x65320e610728d18830e1882),(714,p 0x4d11ce60e728d18830e1882),(536,p 0x9a239cc14840e1882),(714,p 0x99e39cc14840e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step30306 : Forces 13 101 9 [1,0,4,0,6,7,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64147⟩, True.intro⟩, step64148⟩, True.intro⟩, True.intro⟩, step64149⟩, step64150⟩, True.intro⟩, step64151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30307 : Forces 13 101 9 [1,0,4,0,6,7,0,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step13952 : Forces 13 101 8 [1,0,4,0,6,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30302⟩, True.intro⟩, step30303⟩, True.intro⟩, True.intro⟩, step30304⟩, step30305⟩, step30306⟩, step30307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30308 : Forces 13 101 9 [1,0,4,0,6,0,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step118323 : Forces 13 101 11 [1,8,4,0,6,0,7,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step118324 : Forces 13 101 11 [1,8,4,10,6,0,7,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step188558 : Forces 13 101 12 [1,8,4,0,6,10,7,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step188559 : Forces 13 101 12 [1,8,4,11,6,10,7,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step188560 : Forces 13 101 12 [1,8,4,0,6,10,7,11,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step410186 : Forces 13 101 15 [1,8,4,0,6,10,7,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410187 : Forces 13 101 15 [1,8,4,14,6,10,7,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434860 : Forces 13 101 16 [1,8,4,0,6,10,7,14,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434861 : Forces 13 101 16 [1,8,4,15,6,10,7,14,11,0,2,3] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step434862 : Forces 13 101 16 [1,8,4,0,6,10,7,14,11,15,2,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step410188 : Forces 13 101 15 [1,8,4,0,6,10,7,14,11,0,2,3] [] Required := by
  refine splitGap ?_ step434860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410189 : Forces 13 101 15 [1,8,4,0,6,10,7,0,11,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step361542 : Forces 13 101 14 [1,8,4,0,6,10,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step410186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410188⟩, True.intro⟩, step410189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276195 : Forces 13 101 13 [1,8,4,0,6,10,7,0,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361542
  decide +kernel

theorem step188561 : Forces 13 101 12 [1,8,4,0,6,10,7,0,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276195
  decide +kernel

theorem step188562 : Forces 13 101 12 [1,8,4,0,6,10,7,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step118325 : Forces 13 101 11 [1,8,4,0,6,10,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step188558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188560⟩, step188561⟩, step188562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188563 : Forces 13 101 12 [1,8,4,0,6,0,7,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188564 : Forces 13 101 12 [1,8,4,11,6,0,7,10,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188565 : Forces 13 101 12 [1,8,4,0,6,11,7,10,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step410190 : Forces 13 101 15 [1,8,4,0,6,0,7,10,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410191 : Forces 13 101 15 [1,8,4,14,6,0,7,10,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step410192 : Forces 13 101 15 [1,8,4,0,6,14,7,10,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step434863 : Forces 13 101 16 [1,8,4,0,6,0,7,10,11,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step434864 : Forces 13 101 16 [1,8,4,15,6,0,7,10,11,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step434865 : Forces 13 101 16 [1,8,4,0,6,15,7,10,11,14,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410193 : Forces 13 101 15 [1,8,4,0,6,0,7,10,11,14,2,3] [] Required := by
  refine splitGap ?_ step434863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434864⟩, True.intro⟩, step434865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361543 : Forces 13 101 14 [1,8,4,0,6,0,7,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step410190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410191⟩, True.intro⟩, step410192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276196 : Forces 13 101 13 [1,8,4,0,6,0,7,10,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361543
  decide +kernel

theorem step188566 : Forces 13 101 12 [1,8,4,0,6,0,7,10,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276196
  decide +kernel

theorem step188567 : Forces 13 101 12 [1,8,4,0,6,0,7,10,0,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118326 : Forces 13 101 11 [1,8,4,0,6,0,7,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step188563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188564⟩, True.intro⟩, step188565⟩, True.intro⟩, True.intro⟩, step188566⟩, step188567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188568 : Forces 13 101 12 [1,8,4,0,6,0,7,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188569 : Forces 13 101 12 [1,8,4,11,6,0,7,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step410194 : Forces 13 101 15 [1,8,4,0,6,11,7,0,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step410195 : Forces 13 101 15 [1,8,4,14,6,11,7,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step410196 : Forces 13 101 15 [1,8,4,0,6,11,7,14,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step410197 : Forces 13 101 15 [1,8,4,0,6,11,7,0,10,14,2,3] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step361544 : Forces 13 101 14 [1,8,4,0,6,11,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step410194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410196⟩, True.intro⟩, step410197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276197 : Forces 13 101 13 [1,8,4,0,6,11,7,0,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361544
  decide +kernel

theorem step188570 : Forces 13 101 12 [1,8,4,0,6,11,7,0,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276197
  decide +kernel

theorem step410198 : Forces 13 101 15 [1,8,4,0,6,0,7,11,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step410199 : Forces 13 101 15 [1,8,4,14,6,0,7,11,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step410200 : Forces 13 101 15 [1,8,4,0,6,14,7,11,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step434866 : Forces 13 101 16 [1,8,4,0,6,0,7,11,10,14,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step434867 : Forces 13 101 16 [1,8,4,15,6,0,7,11,10,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step434868 : Forces 13 101 16 [1,8,4,0,6,15,7,11,10,14,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step410201 : Forces 13 101 15 [1,8,4,0,6,0,7,11,10,14,2,3] [] Required := by
  refine splitGap ?_ step434866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434867⟩, True.intro⟩, step434868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361545 : Forces 13 101 14 [1,8,4,0,6,0,7,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step410198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410199⟩, True.intro⟩, step410200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276198 : Forces 13 101 13 [1,8,4,0,6,0,7,11,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361545
  decide +kernel

theorem step188571 : Forces 13 101 12 [1,8,4,0,6,0,7,11,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276198
  decide +kernel

theorem step188572 : Forces 13 101 12 [1,8,4,0,6,0,7,0,10,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118327 : Forces 13 101 11 [1,8,4,0,6,0,7,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step188568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188569⟩, True.intro⟩, step188570⟩, True.intro⟩, step188571⟩, True.intro⟩, step188572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118328 : Forces 13 101 11 [1,8,4,0,6,0,7,0,0,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64152 : Forces 13 101 10 [1,8,4,0,6,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step118323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118324⟩, True.intro⟩, step118325⟩, True.intro⟩, step118326⟩, step118327⟩, step118328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30309 : Forces 13 101 9 [1,8,4,0,6,0,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64152
  decide +kernel

theorem step30310 : Forces 13 101 9 [1,0,4,8,6,0,7,0,0,0,2,3] [] Required := by
  refine priced 5001 [(48,p 0x32cb2620e44831439881cc3162882),(481,p 0x32cae4a0e448314398818c3162882),(192,p 0x329a6420e18c60e1882)] ?_
  decide +kernel

theorem step64153 : Forces 13 101 10 [1,0,4,0,6,8,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64154 : Forces 13 101 10 [1,9,4,0,6,8,7,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step64155 : Forces 13 101 10 [1,0,4,9,6,8,7,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step118329 : Forces 13 101 11 [1,0,4,0,6,8,7,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118330 : Forces 13 101 11 [1,10,4,0,6,8,7,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118331 : Forces 13 101 11 [1,0,4,10,6,8,7,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step188573 : Forces 13 101 12 [1,0,4,0,6,8,7,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188574 : Forces 13 101 12 [1,11,4,0,6,8,7,9,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188575 : Forces 13 101 12 [1,0,4,11,6,8,7,9,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step188576 : Forces 13 101 12 [1,0,4,0,6,8,7,9,10,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step118332 : Forces 13 101 11 [1,0,4,0,6,8,7,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step188573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188574⟩, True.intro⟩, step188575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118333 : Forces 13 101 11 [1,0,4,0,6,8,7,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64156 : Forces 13 101 10 [1,0,4,0,6,8,7,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step118329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118330⟩, True.intro⟩, step118331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118332⟩, step118333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118334 : Forces 13 101 11 [1,0,4,0,6,8,7,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118335 : Forces 13 101 11 [1,10,4,0,6,8,7,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step118336 : Forces 13 101 11 [1,0,4,10,6,8,7,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step188577 : Forces 13 101 12 [1,0,4,0,6,8,7,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188578 : Forces 13 101 12 [1,11,4,0,6,8,7,10,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step188579 : Forces 13 101 12 [1,0,4,11,6,8,7,10,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188580 : Forces 13 101 12 [1,0,4,0,6,8,7,10,9,11,2,3] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step118337 : Forces 13 101 11 [1,0,4,0,6,8,7,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step188577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188578⟩, True.intro⟩, step188579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118338 : Forces 13 101 11 [1,0,4,0,6,8,7,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64157 : Forces 13 101 10 [1,0,4,0,6,8,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step118334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118335⟩, True.intro⟩, step118336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118337⟩, True.intro⟩, step118338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64158 : Forces 13 101 10 [1,0,4,0,6,8,7,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step30311 : Forces 13 101 9 [1,0,4,0,6,8,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64154⟩, True.intro⟩, step64155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64156⟩, step64157⟩, step64158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64159 : Forces 13 101 10 [1,0,4,0,6,0,7,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step188581 : Forces 13 101 12 [1,9,4,0,6,0,7,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step188582 : Forces 13 101 12 [1,9,4,11,6,0,7,8,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step276199 : Forces 13 101 13 [1,9,4,0,6,11,7,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step276200 : Forces 13 101 13 [1,9,4,12,6,11,7,8,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step445465 : Forces 13 101 17 [1,9,4,0,6,11,7,8,12,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445466 : Forces 13 101 17 [1,9,4,16,6,11,7,8,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step445467 : Forces 13 101 17 [1,9,4,0,6,11,7,8,12,16,2,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step434869 : Forces 13 101 16 [1,9,4,0,6,11,7,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step445465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410202 : Forces 13 101 15 [1,9,4,0,6,11,7,8,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step434869
  decide +kernel

theorem step361546 : Forces 13 101 14 [1,9,4,0,6,11,7,8,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410202
  decide +kernel

theorem step276201 : Forces 13 101 13 [1,9,4,0,6,11,7,8,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361546
  decide +kernel

theorem step276202 : Forces 13 101 13 [1,9,4,0,6,11,7,8,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188583 : Forces 13 101 12 [1,9,4,0,6,11,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step276199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276200⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276201⟩, step276202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276203 : Forces 13 101 13 [1,9,4,0,6,0,7,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276204 : Forces 13 101 13 [1,9,4,12,6,0,7,8,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step276205 : Forces 13 101 13 [1,9,4,0,6,12,7,8,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276206 : Forces 13 101 13 [1,9,4,0,6,0,7,8,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188584 : Forces 13 101 12 [1,9,4,0,6,0,7,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step276203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276204⟩, True.intro⟩, step276205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188585 : Forces 13 101 12 [1,9,4,0,6,0,7,8,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118339 : Forces 13 101 11 [1,9,4,0,6,0,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step188581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188582⟩, True.intro⟩, step188583⟩, True.intro⟩, True.intro⟩, step188584⟩, step188585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64160 : Forces 13 101 10 [1,9,4,0,6,0,7,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118339
  decide +kernel

theorem step64161 : Forces 13 101 10 [1,0,4,9,6,0,7,8,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step64162 : Forces 13 101 10 [1,0,4,0,6,9,7,8,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step118340 : Forces 13 101 11 [1,0,4,0,6,0,7,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118341 : Forces 13 101 11 [1,10,4,0,6,0,7,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118342 : Forces 13 101 11 [1,0,4,10,6,0,7,8,9,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a90448314318818c3162882)] ?_
  decide +kernel

theorem step118343 : Forces 13 101 11 [1,0,4,0,6,10,7,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step118344 : Forces 13 101 11 [1,0,4,0,6,0,7,8,9,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64163 : Forces 13 101 10 [1,0,4,0,6,0,7,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step118340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118341⟩, True.intro⟩, step118342⟩, True.intro⟩, step118343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118345 : Forces 13 101 11 [1,0,4,0,6,0,7,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step118346 : Forces 13 101 11 [1,10,4,0,6,0,7,8,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118347 : Forces 13 101 11 [1,0,4,10,6,0,7,8,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step118348 : Forces 13 101 11 [1,0,4,0,6,10,7,8,0,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step118349 : Forces 13 101 11 [1,0,4,0,6,0,7,8,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64164 : Forces 13 101 10 [1,0,4,0,6,0,7,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step118345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118346⟩, True.intro⟩, step118347⟩, True.intro⟩, step118348⟩, True.intro⟩, True.intro⟩, step118349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30312 : Forces 13 101 9 [1,0,4,0,6,0,7,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64160⟩, True.intro⟩, step64161⟩, True.intro⟩, step64162⟩, True.intro⟩, True.intro⟩, step64163⟩, step64164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64165 : Forces 13 101 10 [1,0,4,0,6,0,7,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188586 : Forces 13 101 12 [1,9,4,0,6,0,7,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188587 : Forces 13 101 12 [1,9,4,11,6,0,7,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step276207 : Forces 13 101 13 [1,9,4,0,6,11,7,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276208 : Forces 13 101 13 [1,9,4,12,6,11,7,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step434870 : Forces 13 101 16 [1,9,4,0,6,11,7,12,8,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434871 : Forces 13 101 16 [1,9,4,15,6,11,7,12,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step434872 : Forces 13 101 16 [1,9,4,0,6,11,7,12,8,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410203 : Forces 13 101 15 [1,9,4,0,6,11,7,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step434870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361547 : Forces 13 101 14 [1,9,4,0,6,11,7,12,8,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410203
  decide +kernel

theorem step276209 : Forces 13 101 13 [1,9,4,0,6,11,7,12,8,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361547
  decide +kernel

theorem step276210 : Forces 13 101 13 [1,9,4,0,6,11,7,0,8,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188588 : Forces 13 101 12 [1,9,4,0,6,11,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step276207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276209⟩, True.intro⟩, step276210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276211 : Forces 13 101 13 [1,9,4,0,6,0,7,11,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276212 : Forces 13 101 13 [1,9,4,12,6,0,7,11,8,0,2,3] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step276213 : Forces 13 101 13 [1,9,4,0,6,12,7,11,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276214 : Forces 13 101 13 [1,9,4,0,6,0,7,11,8,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188589 : Forces 13 101 12 [1,9,4,0,6,0,7,11,8,0,2,3] [] Required := by
  refine splitGap ?_ step276211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276212⟩, True.intro⟩, step276213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188590 : Forces 13 101 12 [1,9,4,0,6,0,7,0,8,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118350 : Forces 13 101 11 [1,9,4,0,6,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step188586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188587⟩, True.intro⟩, step188588⟩, True.intro⟩, step188589⟩, True.intro⟩, step188590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64166 : Forces 13 101 10 [1,9,4,0,6,0,7,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118350
  decide +kernel

theorem step64167 : Forces 13 101 10 [1,0,4,9,6,0,7,0,8,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step118351 : Forces 13 101 11 [1,0,4,0,6,9,7,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118352 : Forces 13 101 11 [1,10,4,0,6,9,7,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118353 : Forces 13 101 11 [1,0,4,10,6,9,7,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step188591 : Forces 13 101 12 [1,0,4,0,6,9,7,10,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step188592 : Forces 13 101 12 [1,11,4,0,6,9,7,10,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step188593 : Forces 13 101 12 [1,0,4,11,6,9,7,10,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step188594 : Forces 13 101 12 [1,0,4,0,6,9,7,10,8,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step118354 : Forces 13 101 11 [1,0,4,0,6,9,7,10,8,0,2,3] [] Required := by
  refine splitGap ?_ step188591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188592⟩, True.intro⟩, step188593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step188594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118355 : Forces 13 101 11 [1,0,4,0,6,9,7,0,8,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step64168 : Forces 13 101 10 [1,0,4,0,6,9,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step118351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118352⟩, True.intro⟩, step118353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118354⟩, True.intro⟩, step118355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118356 : Forces 13 101 11 [1,0,4,0,6,0,7,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step276215 : Forces 13 101 13 [1,10,4,0,6,0,7,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step276216 : Forces 13 101 13 [1,10,4,12,6,0,7,9,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step361548 : Forces 13 101 14 [1,10,4,0,6,12,7,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361549 : Forces 13 101 14 [1,10,4,13,6,12,7,9,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step361550 : Forces 13 101 14 [1,10,4,0,6,12,7,9,8,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step276217 : Forces 13 101 13 [1,10,4,0,6,12,7,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step361548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276218 : Forces 13 101 13 [1,10,4,0,6,0,7,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188595 : Forces 13 101 12 [1,10,4,0,6,0,7,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step276215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276216⟩, True.intro⟩, step276217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118357 : Forces 13 101 11 [1,10,4,0,6,0,7,9,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188595
  decide +kernel

theorem step118358 : Forces 13 101 11 [1,0,4,10,6,0,7,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step118359 : Forces 13 101 11 [1,0,4,0,6,10,7,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step118360 : Forces 13 101 11 [1,0,4,0,6,0,7,9,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64169 : Forces 13 101 10 [1,0,4,0,6,0,7,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step118356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118357⟩, True.intro⟩, step118358⟩, True.intro⟩, step118359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64170 : Forces 13 101 10 [1,0,4,0,6,0,7,0,8,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30313 : Forces 13 101 9 [1,0,4,0,6,0,7,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64166⟩, True.intro⟩, step64167⟩, True.intro⟩, step64168⟩, True.intro⟩, step64169⟩, True.intro⟩, step64170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64171 : Forces 13 101 10 [1,0,4,0,6,0,7,0,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step64172 : Forces 13 101 10 [1,9,4,0,6,0,7,0,0,8,2,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step64173 : Forces 13 101 10 [1,0,4,9,6,0,7,0,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step64174 : Forces 13 101 10 [1,0,4,0,6,9,7,0,0,8,2,3] [] Required := by
  refine priced 10001 [(937,p 0x653210710830d14830e1882),(313,p 0x5d3210710830d14830e1882),(938,p 0x5d3210710830b10830e1882),(312,p 0x4d1210710830b10830e1882)] ?_
  decide +kernel

theorem step188596 : Forces 13 101 12 [1,0,4,0,6,0,7,9,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step188597 : Forces 13 101 12 [1,11,4,0,6,0,7,9,0,8,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step188598 : Forces 13 101 12 [1,0,4,11,6,0,7,9,0,8,2,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step188599 : Forces 13 101 12 [1,0,4,0,6,11,7,9,0,8,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92940b14830e1882)] ?_
  decide +kernel

theorem step188600 : Forces 13 101 12 [1,0,4,0,6,0,7,9,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step118361 : Forces 13 101 11 [1,0,4,0,6,0,7,9,0,8,2,3] [] Required := by
  refine splitGap ?_ step188596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step188597⟩, True.intro⟩, step188598⟩, True.intro⟩, step188599⟩, True.intro⟩, True.intro⟩, step188600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64175 : Forces 13 101 10 [1,0,4,0,6,0,7,9,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step118361
  decide +kernel

theorem step64176 : Forces 13 101 10 [1,0,4,0,6,0,7,0,9,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30314 : Forces 13 101 9 [1,0,4,0,6,0,7,0,0,8,2,3] [] Required := by
  refine splitGap ?_ step64171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64172⟩, True.intro⟩, step64173⟩, True.intro⟩, step64174⟩, True.intro⟩, step64175⟩, step64176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13953 : Forces 13 101 8 [1,0,4,0,6,0,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30309⟩, True.intro⟩, step30310⟩, True.intro⟩, step30311⟩, True.intro⟩, step30312⟩, step30313⟩, step30314⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
