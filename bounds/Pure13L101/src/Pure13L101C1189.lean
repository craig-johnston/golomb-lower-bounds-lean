import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36556 : Forces 13 101 9 [1,0,0,0,3,0,0,5,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step137465 : Forces 13 101 11 [1,8,0,0,3,0,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step137466 : Forces 13 101 11 [1,8,10,0,3,0,0,5,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step137467 : Forces 13 101 11 [1,8,0,10,3,0,0,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137468 : Forces 13 101 11 [1,8,0,0,3,10,0,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step306718 : Forces 13 101 13 [1,8,0,0,3,0,10,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step419632 : Forces 13 101 15 [1,8,12,0,3,0,10,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step447028 : Forces 13 101 17 [1,8,12,14,3,0,10,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447029 : Forces 13 101 17 [1,8,12,14,3,16,10,5,0,7,4,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step447030 : Forces 13 101 17 [1,8,12,14,3,0,10,5,16,7,4,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step439116 : Forces 13 101 16 [1,8,12,14,3,0,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447029⟩, True.intro⟩, True.intro⟩, step447030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419633 : Forces 13 101 15 [1,8,12,14,3,0,10,5,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step439116
  decide +kernel

theorem step447031 : Forces 13 101 17 [1,8,12,0,3,14,10,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step450694 : Forces 13 101 19 [1,8,12,16,3,14,10,5,0,7,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450695 : Forces 13 101 19 [1,8,12,16,3,14,10,5,18,7,4,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step449965 : Forces 13 101 18 [1,8,12,16,3,14,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step450694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447032 : Forces 13 101 17 [1,8,12,16,3,14,10,5,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step449965
  decide +kernel

theorem step447033 : Forces 13 101 17 [1,8,12,0,3,14,10,5,16,7,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step439117 : Forces 13 101 16 [1,8,12,0,3,14,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419634 : Forces 13 101 15 [1,8,12,0,3,14,10,5,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step439117
  decide +kernel

theorem step419635 : Forces 13 101 15 [1,8,12,0,3,0,10,5,14,7,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step379343 : Forces 13 101 14 [1,8,12,0,3,0,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step419632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419633⟩, True.intro⟩, step419634⟩, True.intro⟩, True.intro⟩, step419635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306719 : Forces 13 101 13 [1,8,12,0,3,0,10,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step379343
  decide +kernel

theorem step306720 : Forces 13 101 13 [1,8,0,12,3,0,10,5,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step306721 : Forces 13 101 13 [1,8,0,0,3,12,10,5,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step306722 : Forces 13 101 13 [1,8,0,0,3,0,10,5,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step214202 : Forces 13 101 12 [1,8,0,0,3,0,10,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step306718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306719⟩, step306720⟩, True.intro⟩, step306721⟩, True.intro⟩, True.intro⟩, step306722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137469 : Forces 13 101 11 [1,8,0,0,3,0,10,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step214202
  decide +kernel

theorem step137470 : Forces 13 101 11 [1,8,0,0,3,0,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step77291 : Forces 13 101 10 [1,8,0,0,3,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step137465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137466⟩, step137467⟩, True.intro⟩, step137468⟩, step137469⟩, True.intro⟩, step137470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36557 : Forces 13 101 9 [1,8,0,0,3,0,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step77291
  decide +kernel

theorem step77292 : Forces 13 101 10 [1,0,8,0,3,0,0,5,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step77293 : Forces 13 101 10 [1,9,8,0,3,0,0,5,0,7,4,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step77294 : Forces 13 101 10 [1,0,8,9,3,0,0,5,0,7,4,2] [] Required := by
  refine priced 10001 [(625,p 0xc989413448314418818c3162882),(469,p 0xc9894113c7314318818c3162882),(312,p 0x264a5044f18c50e1882)] ?_
  decide +kernel

theorem step137471 : Forces 13 101 11 [1,0,8,0,3,9,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step137472 : Forces 13 101 11 [1,10,8,0,3,9,0,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step137473 : Forces 13 101 11 [1,0,8,10,3,9,0,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137474 : Forces 13 101 11 [1,0,8,0,3,9,10,5,0,7,4,2] [] Required := by
  refine priced 10 [(2,p 0xc92940d14830e1882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step137475 : Forces 13 101 11 [1,0,8,0,3,9,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step77295 : Forces 13 101 10 [1,0,8,0,3,9,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step137471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137472⟩, True.intro⟩, step137473⟩, True.intro⟩, True.intro⟩, step137474⟩, True.intro⟩, step137475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137476 : Forces 13 101 11 [1,0,8,0,3,0,9,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step137477 : Forces 13 101 11 [1,10,8,0,3,0,9,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step137478 : Forces 13 101 11 [1,0,8,10,3,0,9,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step137479 : Forces 13 101 11 [1,0,8,0,3,10,9,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step137480 : Forces 13 101 11 [1,0,8,0,3,0,9,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step77296 : Forces 13 101 10 [1,0,8,0,3,0,9,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step137476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step137477⟩, True.intro⟩, step137478⟩, True.intro⟩, step137479⟩, True.intro⟩, True.intro⟩, step137480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77297 : Forces 13 101 10 [1,0,8,0,3,0,0,5,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step36558 : Forces 13 101 9 [1,0,8,0,3,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step77292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77293⟩, True.intro⟩, step77294⟩, True.intro⟩, step77295⟩, step77296⟩, True.intro⟩, step77297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36559 : Forces 13 101 9 [1,0,0,8,3,0,0,5,0,7,4,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step36560 : Forces 13 101 9 [1,0,0,0,3,8,0,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step36561 : Forces 13 101 9 [1,0,0,0,3,0,8,5,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step36562 : Forces 13 101 9 [1,0,0,0,3,0,0,5,8,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step16395 : Forces 13 101 8 [1,0,0,0,3,0,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step36556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36557⟩, step36558⟩, step36559⟩, True.intro⟩, step36560⟩, step36561⟩, True.intro⟩, step36562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16396 : Forces 13 101 8 [1,0,0,0,3,0,0,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step77298 : Forces 13 101 10 [1,7,0,0,3,0,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step137481 : Forces 13 101 11 [1,7,9,0,3,0,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step137482 : Forces 13 101 11 [1,7,9,10,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step214203 : Forces 13 101 12 [1,7,9,0,3,10,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step214204 : Forces 13 101 12 [1,7,9,11,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306723 : Forces 13 101 13 [1,7,9,0,3,10,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306724 : Forces 13 101 13 [1,7,9,12,3,10,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step306725 : Forces 13 101 13 [1,7,9,0,3,10,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306726 : Forces 13 101 13 [1,7,9,0,3,10,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214205 : Forces 13 101 12 [1,7,9,0,3,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306725⟩, True.intro⟩, step306726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214206 : Forces 13 101 12 [1,7,9,0,3,10,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step214207 : Forces 13 101 12 [1,7,9,0,3,10,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137483 : Forces 13 101 11 [1,7,9,0,3,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214204⟩, True.intro⟩, True.intro⟩, step214205⟩, step214206⟩, True.intro⟩, step214207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214208 : Forces 13 101 12 [1,7,9,0,3,0,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step214209 : Forces 13 101 12 [1,7,9,11,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step306727 : Forces 13 101 13 [1,7,9,0,3,11,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306728 : Forces 13 101 13 [1,7,9,12,3,11,10,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step306729 : Forces 13 101 13 [1,7,9,0,3,11,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step306730 : Forces 13 101 13 [1,7,9,0,3,11,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214210 : Forces 13 101 12 [1,7,9,0,3,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step306727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306729⟩, True.intro⟩, step306730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214211 : Forces 13 101 12 [1,7,9,0,3,0,10,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step214212 : Forces 13 101 12 [1,7,9,0,3,0,10,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137484 : Forces 13 101 11 [1,7,9,0,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214209⟩, True.intro⟩, step214210⟩, True.intro⟩, step214211⟩, True.intro⟩, step214212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214213 : Forces 13 101 12 [1,7,9,0,3,0,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step214214 : Forces 13 101 12 [1,7,9,11,3,0,0,10,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482699062873103186),(555,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step306731 : Forces 13 101 13 [1,7,9,0,3,11,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step306732 : Forces 13 101 13 [1,7,9,12,3,11,0,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step379344 : Forces 13 101 14 [1,7,9,0,3,11,12,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step379345 : Forces 13 101 14 [1,7,9,13,3,11,12,10,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step379346 : Forces 13 101 14 [1,7,9,0,3,11,12,10,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step306733 : Forces 13 101 13 [1,7,9,0,3,11,12,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step379344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306734 : Forces 13 101 13 [1,7,9,0,3,11,0,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214215 : Forces 13 101 12 [1,7,9,0,3,11,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step306731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306732⟩, True.intro⟩, True.intro⟩, step306733⟩, True.intro⟩, True.intro⟩, step306734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306735 : Forces 13 101 13 [1,7,9,0,3,0,11,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step306736 : Forces 13 101 13 [1,7,9,12,3,0,11,10,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step306737 : Forces 13 101 13 [1,7,9,0,3,12,11,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step306738 : Forces 13 101 13 [1,7,9,0,3,0,11,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step214216 : Forces 13 101 12 [1,7,9,0,3,0,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step306735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306736⟩, True.intro⟩, step306737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214217 : Forces 13 101 12 [1,7,9,0,3,0,0,10,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step137485 : Forces 13 101 11 [1,7,9,0,3,0,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step214213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214214⟩, True.intro⟩, step214215⟩, step214216⟩, True.intro⟩, True.intro⟩, step214217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137486 : Forces 13 101 11 [1,7,9,0,3,0,0,0,5,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step77299 : Forces 13 101 10 [1,7,9,0,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137482⟩, True.intro⟩, step137483⟩, step137484⟩, step137485⟩, True.intro⟩, step137486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137487 : Forces 13 101 11 [1,7,0,9,3,0,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step137488 : Forces 13 101 11 [1,7,10,9,3,0,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step214218 : Forces 13 101 12 [1,7,0,9,3,10,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214219 : Forces 13 101 12 [1,7,11,9,3,10,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step419636 : Forces 13 101 15 [1,7,0,9,3,10,11,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419637 : Forces 13 101 15 [1,7,14,9,3,10,11,0,5,0,4,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step439118 : Forces 13 101 16 [1,7,0,9,3,10,11,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439119 : Forces 13 101 16 [1,7,15,9,3,10,11,14,5,0,4,2] [] Required := by
  refine collision 0 5 5 8 35 ?_
  decide +kernel

theorem step439120 : Forces 13 101 16 [1,7,0,9,3,10,11,14,5,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step419638 : Forces 13 101 15 [1,7,0,9,3,10,11,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step439118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439121 : Forces 13 101 16 [1,7,0,9,3,10,11,0,5,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step439122 : Forces 13 101 16 [1,7,15,9,3,10,11,0,5,14,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step439123 : Forces 13 101 16 [1,7,0,9,3,10,11,15,5,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step419639 : Forces 13 101 15 [1,7,0,9,3,10,11,0,5,14,4,2] [] Required := by
  refine splitGap ?_ step439121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379347 : Forces 13 101 14 [1,7,0,9,3,10,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step419636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419638⟩, True.intro⟩, step419639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306739 : Forces 13 101 13 [1,7,0,9,3,10,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379347
  decide +kernel

theorem step214220 : Forces 13 101 12 [1,7,0,9,3,10,11,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306739
  decide +kernel

theorem step419640 : Forces 13 101 15 [1,7,0,9,3,10,0,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step419641 : Forces 13 101 15 [1,7,14,9,3,10,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step419642 : Forces 13 101 15 [1,7,0,9,3,10,14,11,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step439124 : Forces 13 101 16 [1,7,0,9,3,10,0,11,5,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step439125 : Forces 13 101 16 [1,7,15,9,3,10,0,11,5,14,4,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step439126 : Forces 13 101 16 [1,7,0,9,3,10,15,11,5,14,4,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step419643 : Forces 13 101 15 [1,7,0,9,3,10,0,11,5,14,4,2] [] Required := by
  refine splitGap ?_ step439124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379348 : Forces 13 101 14 [1,7,0,9,3,10,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step419640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419642⟩, True.intro⟩, True.intro⟩, step419643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306740 : Forces 13 101 13 [1,7,0,9,3,10,0,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step379348
  decide +kernel

theorem step214221 : Forces 13 101 12 [1,7,0,9,3,10,0,11,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306740
  decide +kernel

theorem step214222 : Forces 13 101 12 [1,7,0,9,3,10,0,0,5,11,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step137489 : Forces 13 101 11 [1,7,0,9,3,10,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214220⟩, step214221⟩, True.intro⟩, step214222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214223 : Forces 13 101 12 [1,7,0,9,3,0,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step214224 : Forces 13 101 12 [1,7,11,9,3,0,10,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c99262873103186),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step379349 : Forces 13 101 14 [1,7,0,9,3,11,10,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379350 : Forces 13 101 14 [1,7,13,9,3,11,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step379351 : Forces 13 101 14 [1,7,0,9,3,11,10,13,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step379352 : Forces 13 101 14 [1,7,0,9,3,11,10,0,5,13,4,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step306741 : Forces 13 101 13 [1,7,0,9,3,11,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379351⟩, True.intro⟩, step379352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214225 : Forces 13 101 12 [1,7,0,9,3,11,10,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306741
  decide +kernel

theorem step379353 : Forces 13 101 14 [1,7,0,9,3,0,10,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step379354 : Forces 13 101 14 [1,7,13,9,3,0,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step379355 : Forces 13 101 14 [1,7,0,9,3,13,10,11,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step379356 : Forces 13 101 14 [1,7,0,9,3,0,10,11,5,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step306742 : Forces 13 101 13 [1,7,0,9,3,0,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step379353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379354⟩, True.intro⟩, True.intro⟩, step379355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214226 : Forces 13 101 12 [1,7,0,9,3,0,10,11,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306742
  decide +kernel

theorem step379357 : Forces 13 101 14 [1,7,0,9,3,0,10,0,5,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step379358 : Forces 13 101 14 [1,7,13,9,3,0,10,0,5,11,4,2] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step379359 : Forces 13 101 14 [1,7,0,9,3,13,10,0,5,11,4,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step379360 : Forces 13 101 14 [1,7,0,9,3,0,10,13,5,11,4,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step306743 : Forces 13 101 13 [1,7,0,9,3,0,10,0,5,11,4,2] [] Required := by
  refine splitGap ?_ step379357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379358⟩, True.intro⟩, True.intro⟩, step379359⟩, True.intro⟩, step379360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214227 : Forces 13 101 12 [1,7,0,9,3,0,10,0,5,11,4,2] [] Required := by
  refine advance 3 5 ?_ step306743
  decide +kernel

theorem step137490 : Forces 13 101 11 [1,7,0,9,3,0,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214224⟩, True.intro⟩, True.intro⟩, step214225⟩, True.intro⟩, step214226⟩, True.intro⟩, step214227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214228 : Forces 13 101 12 [1,7,0,9,3,0,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step214229 : Forces 13 101 12 [1,7,11,9,3,0,0,10,5,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482699062873103186),(555,p 0x32629231482689062863103186)] ?_
  decide +kernel

theorem step214230 : Forces 13 101 12 [1,7,0,9,3,11,0,10,5,0,4,2] [] Required := by
  refine priced 61 [(3,p 0xc98a48c520a92730939439c834518828c2),(3,p 0xc98a48c520992730839439c834518828c2),(1,p 0xc94a48739c18c6)] ?_
  decide +kernel

theorem step379361 : Forces 13 101 14 [1,7,0,9,3,0,11,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step379362 : Forces 13 101 14 [1,7,13,9,3,0,11,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step379363 : Forces 13 101 14 [1,7,0,9,3,13,11,10,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step379364 : Forces 13 101 14 [1,7,0,9,3,0,11,10,5,13,4,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step306744 : Forces 13 101 13 [1,7,0,9,3,0,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step379361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379362⟩, True.intro⟩, True.intro⟩, step379363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214231 : Forces 13 101 12 [1,7,0,9,3,0,11,10,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step306744
  decide +kernel

theorem step214232 : Forces 13 101 12 [1,7,0,9,3,0,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step137491 : Forces 13 101 11 [1,7,0,9,3,0,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step214228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214229⟩, True.intro⟩, True.intro⟩, step214230⟩, step214231⟩, True.intro⟩, True.intro⟩, step214232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137492 : Forces 13 101 11 [1,7,0,9,3,0,0,0,5,10,4,2] [] Required := by
  refine priced 10003 [(732,p 0x6533c731439882c518828c2),(244,p 0x4cf3c731431882c318818c2),(2195,p 0x4cf34631418c6)] ?_
  decide +kernel

theorem step77300 : Forces 13 101 10 [1,7,0,9,3,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137488⟩, True.intro⟩, True.intro⟩, step137489⟩, step137490⟩, step137491⟩, True.intro⟩, step137492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137493 : Forces 13 101 11 [1,7,0,0,3,9,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step214233 : Forces 13 101 12 [1,7,10,0,3,9,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step214234 : Forces 13 101 12 [1,7,10,11,3,9,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step379365 : Forces 13 101 14 [1,7,10,0,3,9,11,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379366 : Forces 13 101 14 [1,7,10,13,3,9,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step379367 : Forces 13 101 14 [1,7,10,0,3,9,11,13,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step379368 : Forces 13 101 14 [1,7,10,0,3,9,11,0,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306745 : Forces 13 101 13 [1,7,10,0,3,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379367⟩, True.intro⟩, step379368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214235 : Forces 13 101 12 [1,7,10,0,3,9,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306745
  decide +kernel

theorem step379369 : Forces 13 101 14 [1,7,10,0,3,9,0,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379370 : Forces 13 101 14 [1,7,10,13,3,9,0,11,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step419644 : Forces 13 101 15 [1,7,10,0,3,9,13,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419645 : Forces 13 101 15 [1,7,10,14,3,9,13,11,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step419646 : Forces 13 101 15 [1,7,10,0,3,9,13,11,5,14,4,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step379371 : Forces 13 101 14 [1,7,10,0,3,9,13,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step419644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379372 : Forces 13 101 14 [1,7,10,0,3,9,0,11,5,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306746 : Forces 13 101 13 [1,7,10,0,3,9,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step379369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379370⟩, True.intro⟩, True.intro⟩, step379371⟩, True.intro⟩, True.intro⟩, step379372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214236 : Forces 13 101 12 [1,7,10,0,3,9,0,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306746
  decide +kernel

theorem step214237 : Forces 13 101 12 [1,7,10,0,3,9,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step137494 : Forces 13 101 11 [1,7,10,0,3,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214234⟩, True.intro⟩, True.intro⟩, step214235⟩, step214236⟩, True.intro⟩, step214237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214238 : Forces 13 101 12 [1,7,0,10,3,9,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step214239 : Forces 13 101 12 [1,7,11,10,3,9,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step419647 : Forces 13 101 15 [1,7,0,10,3,9,11,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419648 : Forces 13 101 15 [1,7,14,10,3,9,11,0,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step439127 : Forces 13 101 16 [1,7,0,10,3,9,11,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step439128 : Forces 13 101 16 [1,7,15,10,3,9,11,14,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step439129 : Forces 13 101 16 [1,7,0,10,3,9,11,14,5,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step419649 : Forces 13 101 15 [1,7,0,10,3,9,11,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step439127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419650 : Forces 13 101 15 [1,7,0,10,3,9,11,0,5,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step379373 : Forces 13 101 14 [1,7,0,10,3,9,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step419647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419649⟩, True.intro⟩, step419650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306747 : Forces 13 101 13 [1,7,0,10,3,9,11,0,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step379373
  decide +kernel

theorem step214240 : Forces 13 101 12 [1,7,0,10,3,9,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306747
  decide +kernel

theorem step419651 : Forces 13 101 15 [1,7,0,10,3,9,0,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step419652 : Forces 13 101 15 [1,7,14,10,3,9,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step419653 : Forces 13 101 15 [1,7,0,10,3,9,14,11,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step439130 : Forces 13 101 16 [1,7,0,10,3,9,0,11,5,14,4,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step439131 : Forces 13 101 16 [1,7,15,10,3,9,0,11,5,14,4,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step449966 : Forces 13 101 18 [1,7,0,10,3,9,15,11,5,14,4,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449967 : Forces 13 101 18 [1,7,17,10,3,9,15,11,5,14,4,2] [] Required := by
  refine collision 0 3 8 12 25 ?_
  decide +kernel

theorem step447034 : Forces 13 101 17 [1,7,0,10,3,9,15,11,5,14,4,2] [] Required := by
  refine splitGap ?_ step449966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439132 : Forces 13 101 16 [1,7,0,10,3,9,15,11,5,14,4,2] [] Required := by
  refine advance 7 9 ?_ step447034
  decide +kernel

theorem step419654 : Forces 13 101 15 [1,7,0,10,3,9,0,11,5,14,4,2] [] Required := by
  refine splitGap ?_ step439130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379374 : Forces 13 101 14 [1,7,0,10,3,9,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step419651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419653⟩, True.intro⟩, True.intro⟩, step419654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306748 : Forces 13 101 13 [1,7,0,10,3,9,0,11,5,0,4,2] [] Required := by
  refine advance 3 5 ?_ step379374
  decide +kernel

theorem step214241 : Forces 13 101 12 [1,7,0,10,3,9,0,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306748
  decide +kernel

theorem step214242 : Forces 13 101 12 [1,7,0,10,3,9,0,0,5,11,4,2] [] Required := by
  refine collision 3 6 8 12 22 ?_
  decide +kernel

theorem step137495 : Forces 13 101 11 [1,7,0,10,3,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214240⟩, step214241⟩, True.intro⟩, step214242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214243 : Forces 13 101 12 [1,7,0,0,3,9,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step214244 : Forces 13 101 12 [1,7,11,0,3,9,10,0,5,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step379375 : Forces 13 101 14 [1,7,0,11,3,9,10,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379376 : Forces 13 101 14 [1,7,13,11,3,9,10,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step379377 : Forces 13 101 14 [1,7,0,11,3,9,10,13,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step379378 : Forces 13 101 14 [1,7,0,11,3,9,10,0,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306749 : Forces 13 101 13 [1,7,0,11,3,9,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step379375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379377⟩, True.intro⟩, step379378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214245 : Forces 13 101 12 [1,7,0,11,3,9,10,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306749
  decide +kernel

theorem step379379 : Forces 13 101 14 [1,7,0,0,3,9,10,11,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379380 : Forces 13 101 14 [1,7,13,0,3,9,10,11,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step379381 : Forces 13 101 14 [1,7,0,13,3,9,10,11,5,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step379382 : Forces 13 101 14 [1,7,0,0,3,9,10,11,5,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step306750 : Forces 13 101 13 [1,7,0,0,3,9,10,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step379379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379380⟩, step379381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214246 : Forces 13 101 12 [1,7,0,0,3,9,10,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306750
  decide +kernel

theorem step214247 : Forces 13 101 12 [1,7,0,0,3,9,10,0,5,11,4,2] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step137496 : Forces 13 101 11 [1,7,0,0,3,9,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step214243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214244⟩, step214245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214246⟩, True.intro⟩, step214247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214248 : Forces 13 101 12 [1,7,0,0,3,9,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step379383 : Forces 13 101 14 [1,7,11,0,3,9,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step379384 : Forces 13 101 14 [1,7,11,13,3,9,0,10,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step419655 : Forces 13 101 15 [1,7,11,0,3,9,13,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419656 : Forces 13 101 15 [1,7,11,14,3,9,13,10,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step419657 : Forces 13 101 15 [1,7,11,0,3,9,13,10,5,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step379385 : Forces 13 101 14 [1,7,11,0,3,9,13,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step419655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379386 : Forces 13 101 14 [1,7,11,0,3,9,0,10,5,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step306751 : Forces 13 101 13 [1,7,11,0,3,9,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step379383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379384⟩, True.intro⟩, True.intro⟩, step379385⟩, True.intro⟩, True.intro⟩, step379386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214249 : Forces 13 101 12 [1,7,11,0,3,9,0,10,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306751
  decide +kernel

theorem step379387 : Forces 13 101 14 [1,7,0,11,3,9,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step379388 : Forces 13 101 14 [1,7,13,11,3,9,0,10,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step379389 : Forces 13 101 14 [1,7,0,11,3,9,13,10,5,0,4,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step379390 : Forces 13 101 14 [1,7,0,11,3,9,0,10,5,13,4,2] [] Required := by
  refine priced 1 [(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step306752 : Forces 13 101 13 [1,7,0,11,3,9,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step379387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379389⟩, True.intro⟩, True.intro⟩, step379390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214250 : Forces 13 101 12 [1,7,0,11,3,9,0,10,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306752
  decide +kernel

theorem step379391 : Forces 13 101 14 [1,7,0,0,3,9,11,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step379392 : Forces 13 101 14 [1,7,13,0,3,9,11,10,5,0,4,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step379393 : Forces 13 101 14 [1,7,0,13,3,9,11,10,5,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step379394 : Forces 13 101 14 [1,7,0,0,3,9,11,10,5,13,4,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step306753 : Forces 13 101 13 [1,7,0,0,3,9,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step379391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379392⟩, step379393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214251 : Forces 13 101 12 [1,7,0,0,3,9,11,10,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step306753
  decide +kernel

theorem step214252 : Forces 13 101 12 [1,7,0,0,3,9,0,10,5,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step137497 : Forces 13 101 11 [1,7,0,0,3,9,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step214248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214249⟩, step214250⟩, True.intro⟩, True.intro⟩, step214251⟩, True.intro⟩, True.intro⟩, step214252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137498 : Forces 13 101 11 [1,7,0,0,3,9,0,0,5,10,4,2] [] Required := by
  refine priced 10000 [(2000,p 0x4d11ce60e728d1c318818c2),(1333,p 0x98e738b1c318818c2),(667,p 0x4c739c2908)] ?_
  decide +kernel

theorem step77301 : Forces 13 101 10 [1,7,0,0,3,9,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step137493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137494⟩, step137495⟩, True.intro⟩, True.intro⟩, step137496⟩, step137497⟩, True.intro⟩, step137498⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
