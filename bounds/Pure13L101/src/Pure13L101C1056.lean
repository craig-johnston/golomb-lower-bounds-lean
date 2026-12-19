import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34522 : Forces 13 101 9 [1,0,3,0,7,5,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step34523 : Forces 13 101 9 [1,8,3,0,7,5,0,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step34524 : Forces 13 101 9 [1,0,3,8,7,5,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step73673 : Forces 13 101 10 [1,0,3,0,7,5,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73674 : Forces 13 101 10 [1,9,3,0,7,5,8,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step73675 : Forces 13 101 10 [1,0,3,9,7,5,8,0,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step73676 : Forces 13 101 10 [1,0,3,0,7,5,8,9,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1964c4a0524e252612928f1c83162882),(2,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133158 : Forces 13 101 11 [1,0,3,0,7,5,8,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133159 : Forces 13 101 11 [1,10,3,0,7,5,8,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133160 : Forces 13 101 11 [1,0,3,10,7,5,8,0,9,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step209386 : Forces 13 101 12 [1,0,3,0,7,5,8,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209387 : Forces 13 101 12 [1,11,3,0,7,5,8,10,9,0,4,2] [] Required := by
  refine collision 0 2 4 6 12 ?_
  decide +kernel

theorem step209388 : Forces 13 101 12 [1,0,3,11,7,5,8,10,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step209389 : Forces 13 101 12 [1,0,3,0,7,5,8,10,9,11,4,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step133161 : Forces 13 101 11 [1,0,3,0,7,5,8,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step209386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209387⟩, True.intro⟩, step209388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133162 : Forces 13 101 11 [1,0,3,0,7,5,8,0,9,10,4,2] [] Required := by
  refine priced 10001 [(366,p 0x324a0e250610828d1883122082),(732,p 0xa90838d14830e1882),(243,p 0x990838d14830e1882),(732,p 0x990838b10830e1882),(244,p 0x25080e1882)] ?_
  decide +kernel

theorem step73677 : Forces 13 101 10 [1,0,3,0,7,5,8,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step133158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133159⟩, True.intro⟩, step133160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133161⟩, True.intro⟩, step133162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73678 : Forces 13 101 10 [1,0,3,0,7,5,8,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step34525 : Forces 13 101 9 [1,0,3,0,7,5,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73674⟩, True.intro⟩, step73675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73676⟩, step73677⟩, step73678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73679 : Forces 13 101 10 [1,0,3,0,7,5,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step73680 : Forces 13 101 10 [1,9,3,0,7,5,0,8,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73681 : Forces 13 101 10 [1,0,3,9,7,5,0,8,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step73682 : Forces 13 101 10 [1,0,3,0,7,5,9,8,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133163 : Forces 13 101 11 [1,0,3,0,7,5,0,8,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step438304 : Forces 13 101 16 [1,10,3,0,7,5,0,8,9,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438305 : Forces 13 101 16 [1,10,3,15,7,5,0,8,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446516 : Forces 13 101 17 [1,10,3,0,7,5,15,8,9,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446517 : Forces 13 101 17 [1,10,3,16,7,5,15,8,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step446518 : Forces 13 101 17 [1,10,3,0,7,5,15,8,9,16,4,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step438306 : Forces 13 101 16 [1,10,3,0,7,5,15,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step446516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446519 : Forces 13 101 17 [1,10,3,0,7,5,0,8,9,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446520 : Forces 13 101 17 [1,10,3,16,7,5,0,8,9,15,4,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step446521 : Forces 13 101 17 [1,10,3,0,7,5,16,8,9,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step438307 : Forces 13 101 16 [1,10,3,0,7,5,0,8,9,15,4,2] [] Required := by
  refine splitGap ?_ step446519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446520⟩, True.intro⟩, True.intro⟩, step446521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417670 : Forces 13 101 15 [1,10,3,0,7,5,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step438304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438305⟩, True.intro⟩, True.intro⟩, step438306⟩, True.intro⟩, True.intro⟩, step438307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376277 : Forces 13 101 14 [1,10,3,0,7,5,0,8,9,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417670
  decide +kernel

theorem step301616 : Forces 13 101 13 [1,10,3,0,7,5,0,8,9,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376277
  decide +kernel

theorem step209390 : Forces 13 101 12 [1,10,3,0,7,5,0,8,9,0,4,2] [] Required := by
  refine advance 4 6 ?_ step301616
  decide +kernel

theorem step133164 : Forces 13 101 11 [1,10,3,0,7,5,0,8,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209390
  decide +kernel

theorem step133165 : Forces 13 101 11 [1,0,3,10,7,5,0,8,9,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step209391 : Forces 13 101 12 [1,0,3,0,7,5,10,8,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209392 : Forces 13 101 12 [1,11,3,0,7,5,10,8,9,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209393 : Forces 13 101 12 [1,0,3,11,7,5,10,8,9,0,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step209394 : Forces 13 101 12 [1,0,3,0,7,5,10,8,9,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step133166 : Forces 13 101 11 [1,0,3,0,7,5,10,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step209391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209392⟩, True.intro⟩, step209393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133167 : Forces 13 101 11 [1,0,3,0,7,5,0,8,9,10,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73683 : Forces 13 101 10 [1,0,3,0,7,5,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step133163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133164⟩, True.intro⟩, step133165⟩, True.intro⟩, True.intro⟩, step133166⟩, True.intro⟩, True.intro⟩, step133167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133168 : Forces 13 101 11 [1,0,3,0,7,5,0,8,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133169 : Forces 13 101 11 [1,10,3,0,7,5,0,8,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step133170 : Forces 13 101 11 [1,0,3,10,7,5,0,8,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step133171 : Forces 13 101 11 [1,0,3,0,7,5,10,8,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step133172 : Forces 13 101 11 [1,0,3,0,7,5,0,8,10,9,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73684 : Forces 13 101 10 [1,0,3,0,7,5,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step133168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133169⟩, True.intro⟩, step133170⟩, True.intro⟩, True.intro⟩, step133171⟩, True.intro⟩, step133172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34526 : Forces 13 101 9 [1,0,3,0,7,5,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step73679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73680⟩, True.intro⟩, step73681⟩, True.intro⟩, True.intro⟩, step73682⟩, True.intro⟩, step73683⟩, step73684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73685 : Forces 13 101 10 [1,0,3,0,7,5,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73686 : Forces 13 101 10 [1,9,3,0,7,5,0,0,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73687 : Forces 13 101 10 [1,0,3,9,7,5,0,0,8,0,4,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step133173 : Forces 13 101 11 [1,0,3,0,7,5,9,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133174 : Forces 13 101 11 [1,10,3,0,7,5,9,0,8,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133175 : Forces 13 101 11 [1,0,3,10,7,5,9,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step209395 : Forces 13 101 12 [1,0,3,0,7,5,9,10,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209396 : Forces 13 101 12 [1,11,3,0,7,5,9,10,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step209397 : Forces 13 101 12 [1,0,3,11,7,5,9,10,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step209398 : Forces 13 101 12 [1,0,3,0,7,5,9,10,8,11,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step133176 : Forces 13 101 11 [1,0,3,0,7,5,9,10,8,0,4,2] [] Required := by
  refine splitGap ?_ step209395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209396⟩, True.intro⟩, step209397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133177 : Forces 13 101 11 [1,0,3,0,7,5,9,0,8,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step73688 : Forces 13 101 10 [1,0,3,0,7,5,9,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step133173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133174⟩, True.intro⟩, step133175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133176⟩, True.intro⟩, step133177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133178 : Forces 13 101 11 [1,0,3,0,7,5,0,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step438308 : Forces 13 101 16 [1,10,3,0,7,5,0,9,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step438309 : Forces 13 101 16 [1,10,3,15,7,5,0,9,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446522 : Forces 13 101 17 [1,10,3,0,7,5,15,9,8,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446523 : Forces 13 101 17 [1,10,3,16,7,5,15,9,8,0,4,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step446524 : Forces 13 101 17 [1,10,3,0,7,5,15,9,8,16,4,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step438310 : Forces 13 101 16 [1,10,3,0,7,5,15,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step446522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446525 : Forces 13 101 17 [1,10,3,0,7,5,0,9,8,15,4,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446526 : Forces 13 101 17 [1,10,3,16,7,5,0,9,8,15,4,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step446527 : Forces 13 101 17 [1,10,3,0,7,5,16,9,8,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step438311 : Forces 13 101 16 [1,10,3,0,7,5,0,9,8,15,4,2] [] Required := by
  refine splitGap ?_ step446525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446526⟩, True.intro⟩, True.intro⟩, step446527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417671 : Forces 13 101 15 [1,10,3,0,7,5,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step438308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438309⟩, True.intro⟩, True.intro⟩, step438310⟩, True.intro⟩, True.intro⟩, step438311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376278 : Forces 13 101 14 [1,10,3,0,7,5,0,9,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417671
  decide +kernel

theorem step301617 : Forces 13 101 13 [1,10,3,0,7,5,0,9,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376278
  decide +kernel

theorem step209399 : Forces 13 101 12 [1,10,3,0,7,5,0,9,8,0,4,2] [] Required := by
  refine advance 4 6 ?_ step301617
  decide +kernel

theorem step133179 : Forces 13 101 11 [1,10,3,0,7,5,0,9,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209399
  decide +kernel

theorem step133180 : Forces 13 101 11 [1,0,3,10,7,5,0,9,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step209400 : Forces 13 101 12 [1,0,3,0,7,5,10,9,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209401 : Forces 13 101 12 [1,11,3,0,7,5,10,9,8,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209402 : Forces 13 101 12 [1,0,3,11,7,5,10,9,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step209403 : Forces 13 101 12 [1,0,3,0,7,5,10,9,8,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step133181 : Forces 13 101 11 [1,0,3,0,7,5,10,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step209400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209401⟩, True.intro⟩, step209402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133182 : Forces 13 101 11 [1,0,3,0,7,5,0,9,8,10,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73689 : Forces 13 101 10 [1,0,3,0,7,5,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step133178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133179⟩, True.intro⟩, step133180⟩, True.intro⟩, True.intro⟩, step133181⟩, True.intro⟩, True.intro⟩, step133182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73690 : Forces 13 101 10 [1,0,3,0,7,5,0,0,8,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step34527 : Forces 13 101 9 [1,0,3,0,7,5,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step73685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73686⟩, True.intro⟩, step73687⟩, True.intro⟩, True.intro⟩, step73688⟩, step73689⟩, True.intro⟩, step73690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34528 : Forces 13 101 9 [1,0,3,0,7,5,0,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step15431 : Forces 13 101 8 [1,0,3,0,7,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34523⟩, True.intro⟩, step34524⟩, True.intro⟩, True.intro⟩, step34525⟩, step34526⟩, step34527⟩, step34528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34529 : Forces 13 101 9 [1,0,3,0,0,5,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step34530 : Forces 13 101 9 [1,8,3,0,0,5,7,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step73691 : Forces 13 101 10 [1,0,3,8,0,5,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step73692 : Forces 13 101 10 [1,9,3,8,0,5,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73693 : Forces 13 101 10 [1,0,3,8,9,5,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step133183 : Forces 13 101 11 [1,0,3,8,0,5,7,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step133184 : Forces 13 101 11 [1,10,3,8,0,5,7,9,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step133185 : Forces 13 101 11 [1,0,3,8,10,5,7,9,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step133186 : Forces 13 101 11 [1,0,3,8,0,5,7,9,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x1931491e314818a3122082),(834,p 0xc98a48f18a4122082)] ?_
  decide +kernel

theorem step133187 : Forces 13 101 11 [1,0,3,8,0,5,7,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73694 : Forces 13 101 10 [1,0,3,8,0,5,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step133183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133184⟩, True.intro⟩, True.intro⟩, step133185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133186⟩, step133187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73695 : Forces 13 101 10 [1,0,3,8,0,5,7,0,9,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step73696 : Forces 13 101 10 [1,0,3,8,0,5,7,0,0,9,4,2] [] Required := by
  refine priced 5001 [(682,p 0xcaa4a0e21061e314818a3122082),(227,p 0x9a2420e14a50e1882)] ?_
  decide +kernel

theorem step34531 : Forces 13 101 9 [1,0,3,8,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73692⟩, True.intro⟩, True.intro⟩, step73693⟩, True.intro⟩, True.intro⟩, step73694⟩, step73695⟩, step73696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73697 : Forces 13 101 10 [1,0,3,0,8,5,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step73698 : Forces 13 101 10 [1,9,3,0,8,5,7,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73699 : Forces 13 101 10 [1,0,3,9,8,5,7,0,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step73700 : Forces 13 101 10 [1,0,3,0,8,5,7,9,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133188 : Forces 13 101 11 [1,0,3,0,8,5,7,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133189 : Forces 13 101 11 [1,10,3,0,8,5,7,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133190 : Forces 13 101 11 [1,0,3,10,8,5,7,0,9,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step133191 : Forces 13 101 11 [1,0,3,0,8,5,7,10,9,0,4,2] [] Required := by
  refine priced 100 [(4,p 0xc98a48c520628e314614a29320831e3882),(12,p 0x18a50910830e1882),(1,p 0xe1882)] ?_
  decide +kernel

theorem step133192 : Forces 13 101 11 [1,0,3,0,8,5,7,0,9,10,4,2] [] Required := by
  refine priced 16 [(1,p 0x13250710830d18830e1882),(1,p 0x13250710830b14830e1882),(1,p 0x990838b14830e1882),(1,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step73701 : Forces 13 101 10 [1,0,3,0,8,5,7,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step133188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133189⟩, True.intro⟩, step133190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133191⟩, True.intro⟩, step133192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73702 : Forces 13 101 10 [1,0,3,0,8,5,7,0,0,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step34532 : Forces 13 101 9 [1,0,3,0,8,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73698⟩, True.intro⟩, step73699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73700⟩, step73701⟩, step73702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73703 : Forces 13 101 10 [1,0,3,0,0,5,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step73704 : Forces 13 101 10 [1,9,3,0,0,5,7,8,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73705 : Forces 13 101 10 [1,0,3,9,0,5,7,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step73706 : Forces 13 101 10 [1,0,3,0,9,5,7,8,0,0,4,2] [] Required := by
  refine priced 10006 [(455,p 0x1964c4a0624e292612929120831a3082),(1363,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step133193 : Forces 13 101 11 [1,0,3,0,0,5,7,8,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133194 : Forces 13 101 11 [1,10,3,0,0,5,7,8,9,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step133195 : Forces 13 101 11 [1,0,3,10,0,5,7,8,9,0,4,2] [] Required := by
  refine priced 40 [(3,p 0x326292294822314818a3122082),(3,p 0xc98a48f18a4122082),(1,p 0x529414a50e1882)] ?_
  decide +kernel

theorem step133196 : Forces 13 101 11 [1,0,3,0,10,5,7,8,9,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step133197 : Forces 13 101 11 [1,0,3,0,0,5,7,8,9,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step73707 : Forces 13 101 10 [1,0,3,0,0,5,7,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step133193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133194⟩, True.intro⟩, step133195⟩, step133196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73708 : Forces 13 101 10 [1,0,3,0,0,5,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step34533 : Forces 13 101 9 [1,0,3,0,0,5,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step73703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73704⟩, True.intro⟩, step73705⟩, step73706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73707⟩, step73708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73709 : Forces 13 101 10 [1,0,3,0,0,5,7,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73710 : Forces 13 101 10 [1,9,3,0,0,5,7,0,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step73711 : Forces 13 101 10 [1,0,3,9,0,5,7,0,8,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step133198 : Forces 13 101 11 [1,0,3,0,9,5,7,0,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133199 : Forces 13 101 11 [1,10,3,0,9,5,7,0,8,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133200 : Forces 13 101 11 [1,0,3,10,9,5,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133201 : Forces 13 101 11 [1,0,3,0,9,5,7,10,8,0,4,2] [] Required := by
  refine priced 100 [(4,p 0xc98a48c520628e314614a29320831e3882),(12,p 0x18a50910830e1882),(1,p 0xe1882)] ?_
  decide +kernel

theorem step133202 : Forces 13 101 11 [1,0,3,0,9,5,7,0,8,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73712 : Forces 13 101 10 [1,0,3,0,9,5,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step133198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133199⟩, True.intro⟩, step133200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133201⟩, True.intro⟩, step133202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133203 : Forces 13 101 11 [1,0,3,0,0,5,7,9,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133204 : Forces 13 101 11 [1,10,3,0,0,5,7,9,8,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step133205 : Forces 13 101 11 [1,0,3,10,0,5,7,9,8,0,4,2] [] Required := by
  refine priced 40 [(3,p 0x326292294822314818a3122082),(3,p 0xc98a48f18a4122082),(1,p 0x529414a50e1882)] ?_
  decide +kernel

theorem step133206 : Forces 13 101 11 [1,0,3,0,10,5,7,9,8,0,4,2] [] Required := by
  refine priced 100 [(4,p 0xc98a48c520628e314614a29320831e3882),(12,p 0x18a50910830e1882),(1,p 0xe1882)] ?_
  decide +kernel

theorem step133207 : Forces 13 101 11 [1,0,3,0,0,5,7,9,8,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step73713 : Forces 13 101 10 [1,0,3,0,0,5,7,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step133203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133204⟩, True.intro⟩, step133205⟩, step133206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73714 : Forces 13 101 10 [1,0,3,0,0,5,7,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step34534 : Forces 13 101 9 [1,0,3,0,0,5,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step73709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73710⟩, True.intro⟩, step73711⟩, step73712⟩, True.intro⟩, True.intro⟩, step73713⟩, True.intro⟩, step73714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34535 : Forces 13 101 9 [1,0,3,0,0,5,7,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step15432 : Forces 13 101 8 [1,0,3,0,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34530⟩, True.intro⟩, step34531⟩, step34532⟩, True.intro⟩, True.intro⟩, step34533⟩, step34534⟩, step34535⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
